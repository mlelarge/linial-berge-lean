module

public import LinialBergeBranches.Assignment.Step0002
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.Assignment

universe u

open scoped BigOperators

/-- Columns whose entry in row `i` is tight for the cover `(a,b)`. -/
def tightNeighbors {V : Type u} [Fintype V]
    (w : V → V → ℤ) (a b : V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter fun j => w i j = a i + b j

@[simp] theorem mem_tightNeighbors {V : Type u} [Fintype V]
    (w : V → V → ℤ) (a b : V → ℤ) (i j : V) :
    j ∈ tightNeighbors w a b i ↔ w i j = a i + b j := by
  simp [tightNeighbors]

/-- All tight neighbors of a set of rows. -/
def tightNeighborhood {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℤ) (a b : V → ℤ) (X : Finset V) : Finset V :=
  X.biUnion (tightNeighbors w a b)

/-- A minimum-total integral cover satisfies Hall's condition for its tight
entries. Otherwise, decreasing the row labels on a deficient set and increasing
the column labels on its tight neighborhood preserves coverage and strictly
decreases the total. -/
theorem tightNeighborhood_hall
    {V : Type u} [Fintype V] [DecidableEq V]
    (w : V → V → ℤ) (a b : V → ℤ)
    (hcover : ∀ i j, w i j ≤ a i + b j)
    (hmin : ∀ a' b' : V → ℤ,
      (∀ i j, w i j ≤ a' i + b' j) →
      (∑ i, a i) + (∑ j, b j) ≤
        (∑ i, a' i) + (∑ j, b' j))
    (X : Finset V) :
    X.card ≤ (tightNeighborhood w a b X).card := by
  classical
  let N : Finset V := tightNeighborhood w a b X
  change X.card ≤ N.card
  by_contra hcard
  have hlt : N.card < X.card := by omega
  have hmem {i j : V} (hi : i ∈ X)
      (htight : w i j = a i + b j) : j ∈ N := by
    change j ∈ X.biUnion (tightNeighbors w a b)
    exact Finset.mem_biUnion.mpr
      ⟨i, hi, (mem_tightNeighbors w a b i j).2 htight⟩
  let a' : V → ℤ := fun i => a i - if i ∈ X then 1 else 0
  let b' : V → ℤ := fun j => b j + if j ∈ N then 1 else 0
  have hcover' : ∀ i j, w i j ≤ a' i + b' j := by
    intro i j
    by_cases hi : i ∈ X
    · by_cases hj : j ∈ N
      · change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_pos hi, if_pos hj]
        linarith [hcover i j]
      · have hne : w i j ≠ a i + b j := by
          intro heq
          exact hj (hmem hi heq)
        have hslack : w i j + 1 ≤ a i + b j := by
          have hcov := hcover i j
          omega
        change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_pos hi, if_neg hj]
        linarith
    · by_cases hj : j ∈ N
      · change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_neg hi, if_pos hj]
        linarith [hcover i j]
      · change w i j ≤
          (a i - if i ∈ X then (1 : ℤ) else 0) +
            (b j + if j ∈ N then (1 : ℤ) else 0)
        rw [if_neg hi, if_neg hj]
        simpa using hcover i j
  have hsum_one (s : Finset V) :
      (∑ i, if i ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
    simp [Finset.sum_ite]
  have hsum_a : (∑ i, a' i) = (∑ i, a i) - (X.card : ℤ) := by
    change (∑ i, (a i - if i ∈ X then (1 : ℤ) else 0)) = _
    rw [Finset.sum_sub_distrib, hsum_one]
  have hsum_b : (∑ j, b' j) = (∑ j, b j) + (N.card : ℤ) := by
    change (∑ j, (b j + if j ∈ N then (1 : ℤ) else 0)) = _
    rw [Finset.sum_add_distrib, hsum_one]
  have hle := hmin a' b' hcover'
  rw [hsum_a, hsum_b] at hle
  have hltZ : (N.card : ℤ) < (X.card : ℤ) := by
    exact_mod_cast hlt
  linarith

end LinialBerge.Assignment
