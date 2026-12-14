module

public import LinialBergeSteps.Step0009
public import LinialBerge.BranchTargets
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The assignment-duality branch specializes to the splitting weights. -/
theorem exists_tight_split_assignment (H : Digraph V) {k : ℕ} (hk : 0 < k) :
    ∃ (σ : Equiv.Perm V) (a b : V → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ (k : ℤ)) ∧
      (∀ i j, splitWeight H k i j ≤ a i + b j) ∧
      (∀ i, a i + b (σ i) = splitWeight H k i (σ i)) := by
  exact integralAssignmentDuality k (splitWeight H k)
    (splitWeight_bounds H hk)

/-- Covering an arc entry gives the level inequality `k - bᵥ ≤ aᵤ`. -/
lemma arc_level_inequality_of_splitWeight_cover
    (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    {u v : V} (huv : H.arc u v) :
    (k : ℤ) - b v ≤ a u := by
  classical
  have h := hcover u v
  have hw : splitWeight H k u v = (k : ℤ) := by
    simp [splitWeight, huv]
  rw [hw] at h
  omega

/-- Covering a diagonal entry gives the other level inequality used to define
and compare the positive and negative classes. -/
lemma diagonal_level_inequality_of_splitWeight_cover
    (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    (v : V) :
    (k : ℤ) - b v ≤ a v + 1 := by
  classical
  have h := hcover v v
  have hw : splitWeight H k v v = (k : ℤ) - 1 := by
    simp [splitWeight, H.loopless v]
  rw [hw] at h
  omega

/-- Tightness turns the budget issuing from `v` into the difference between
the level value at `σ v` and the label at `v`. -/
lemma splitBudget_eq_levelDifference_of_tight
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} {a b : V → ℤ}
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v))
    (v : V) :
    splitBudget H k σ v = ((k : ℤ) - b (σ v)) - a v := by
  unfold splitBudget
  rw [← htight v]
  ring

/-- Reindexing the successor terms removes the permutation from the total
assignment budget. -/
theorem sum_splitBudget_eq_sum_levelDifferences
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} {a b : V → ℤ}
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v)) :
    (∑ v, splitBudget H k σ v) =
      ∑ v, (((k : ℤ) - b v) - a v) := by
  calc
    (∑ v, splitBudget H k σ v) =
        ∑ v, (((k : ℤ) - b (σ v)) - a v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact splitBudget_eq_levelDifference_of_tight H σ htight v
    _ = (∑ v, ((k : ℤ) - b (σ v))) - ∑ v, a v := by
      simp only [Finset.sum_sub_distrib]
    _ = (∑ v, ((k : ℤ) - b v)) - ∑ v, a v := by
      rw [Equiv.sum_comp σ (fun v => (k : ℤ) - b v)]
    _ = ∑ v, (((k : ℤ) - b v) - a v) := by
      simp only [Finset.sum_sub_distrib]

namespace PathPartition

/-- With jump-charged paths, tight assignment labels bound the partition norm
by exactly the signed level sum that will be counted by the certificate's
stable and cut classes. -/
theorem norm_le_sum_levelDifferences_of_jumpCharges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H) (a b : V → ℤ)
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v))
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)) :
    (P.norm k : ℤ) ≤ ∑ v, (((k : ℤ) - b v) - a v) := by
  calc
    (P.norm k : ℤ) ≤ ∑ v, splitBudget H k σ v :=
      norm_le_sum_splitBudget_of_jumpCharges H σ hk P hcharge
    _ = ∑ v, (((k : ℤ) - b v) - a v) :=
      sum_splitBudget_eq_sum_levelDifferences H σ htight

end PathPartition

end FiniteVertices

end LinialBerge
