module

public import LinialBergeSteps.Step0010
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

/-- The indicator that the level `i + 1` lies at or below an integer height. -/
def levelIndicator (p : ℤ) (i : ℕ) : ℤ :=
  if (i : ℤ) + 1 ≤ p then 1 else 0

/-- The signed contribution of one level to the interval between `q` and `p`. -/
def signedLevelWeight (p q : ℤ) (i : ℕ) : ℤ :=
  (if q < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ p then 1 else 0) -
    (if p < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ q then 1 else 0)

/-- The signed interval count telescopes into two one-sided level counts. -/
lemma signedLevelWeight_eq (p q : ℤ) (i : ℕ) :
    signedLevelWeight p q i = levelIndicator p i - levelIndicator q i := by
  classical
  unfold signedLevelWeight levelIndicator
  split_ifs <;> omega

/-- For a nonnegative height, the number of the first `k` positive levels at
or below it is the height truncated at `k`. -/
lemma sum_range_levelIndicator (k : ℕ) (p : ℤ) (hp : 0 ≤ p) :
    (∑ i ∈ Finset.range k, levelIndicator p i) = min (k : ℤ) p := by
  induction k with
  | zero =>
      simp [min_eq_left hp]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by
        simp
      rw [hcast]
      by_cases hlast : (k : ℤ) + 1 ≤ p
      · have hpk : (k : ℤ) ≤ p := by omega
        simp only [levelIndicator, if_pos hlast, min_eq_left hpk,
          min_eq_left hlast]
      · have hpk : p ≤ (k : ℤ) := by omega
        have hpnext : p ≤ (k : ℤ) + 1 := by omega
        simp only [levelIndicator, if_neg hlast, min_eq_right hpk,
          min_eq_right hpnext, add_zero]

/-- Signed level counting over `k` levels recovers `p - q` whenever both
heights lie between zero and `k`. -/
lemma sum_range_signedLevelWeight (k : ℕ) (p q : ℤ)
    (hp0 : 0 ≤ p) (hpk : p ≤ (k : ℤ))
    (hq0 : 0 ≤ q) (hqk : q ≤ (k : ℤ)) :
    (∑ i ∈ Finset.range k, signedLevelWeight p q i) = p - q := by
  calc
    (∑ i ∈ Finset.range k, signedLevelWeight p q i) =
        (∑ i ∈ Finset.range k, levelIndicator p i) -
          (∑ i ∈ Finset.range k, levelIndicator q i) := by
      simp only [signedLevelWeight_eq, Finset.sum_sub_distrib]
    _ = min (k : ℤ) p - min (k : ℤ) q := by
      rw [sum_range_levelIndicator k p hp0,
        sum_range_levelIndicator k q hq0]
    _ = p - q := by
      rw [min_eq_right hpk, min_eq_right hqk]

/-- The positive class at level `i + 1`, using the heights
`qᵥ = aᵥ` and `pᵥ = k - bᵥ`. -/
noncomputable def positiveLevelClass {k : ℕ} (a b : V → ℤ) (i : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    a v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (k : ℤ) - b v

/-- The negative class at level `i + 1`. -/
noncomputable def negativeLevelClass {k : ℕ} (a b : V → ℤ) (i : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    (k : ℤ) - b v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ a v

@[simp] lemma mem_positiveLevelClass {k : ℕ} (a b : V → ℤ)
    (i : ℕ) {v : V} :
    v ∈ positiveLevelClass (k := k) a b i ↔
      a v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ (k : ℤ) - b v := by
  classical
  simp [positiveLevelClass]

@[simp] lemma mem_negativeLevelClass {k : ℕ} (a b : V → ℤ)
    (i : ℕ) {v : V} :
    v ∈ negativeLevelClass (k := k) a b i ↔
      (k : ℤ) - b v < (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ a v := by
  classical
  simp [negativeLevelClass]

/-- A finite set's cardinality is the sum of its membership indicators over
the entire vertex type. -/
lemma sum_univ_ite_mem (s : Finset V) :
    (∑ v : V, if v ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
  classical
  calc
    (∑ v : V, if v ∈ s then (1 : ℤ) else 0) =
        ∑ v ∈ s, (if v ∈ s then (1 : ℤ) else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro x _ hxs
      simp [hxs]
    _ = ∑ v ∈ s, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx]
    _ = (s.card : ℤ) := by simp

/-- Per vertex, the excess of positive over negative level memberships is
exactly the signed level difference appearing in the assignment estimate. -/
theorem sum_range_levelClass_indicators
    {k : ℕ} (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ)) (v : V) :
    (∑ i ∈ Finset.range k,
      ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
        (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0))) =
      ((k : ℤ) - b v) - a v := by
  classical
  have hp0 : 0 ≤ (k : ℤ) - b v := by
    have h := (hb v).2
    omega
  have hpk : (k : ℤ) - b v ≤ (k : ℤ) := by
    have h := (hb v).1
    omega
  calc
    (∑ i ∈ Finset.range k,
      ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
        (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0))) =
        ∑ i ∈ Finset.range k,
          signedLevelWeight ((k : ℤ) - b v) (a v) i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [signedLevelWeight]
    _ = ((k : ℤ) - b v) - a v :=
      sum_range_signedLevelWeight k ((k : ℤ) - b v) (a v)
        hp0 hpk (ha v).1 (ha v).2

/-- Summing signed cardinalities of the positive and negative level classes
gives precisely the total signed level difference. -/
theorem sum_range_levelClass_cards_eq_sum_levelDifferences
    {k : ℕ} (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ)) :
    (∑ i ∈ Finset.range k,
      (((positiveLevelClass (k := k) a b i).card : ℤ) -
        ((negativeLevelClass (k := k) a b i).card : ℤ))) =
      ∑ v, (((k : ℤ) - b v) - a v) := by
  classical
  calc
    (∑ i ∈ Finset.range k,
      (((positiveLevelClass (k := k) a b i).card : ℤ) -
        ((negativeLevelClass (k := k) a b i).card : ℤ))) =
        ∑ i ∈ Finset.range k,
          ((∑ v : V,
            if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
            (∑ v : V,
              if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_univ_ite_mem, sum_univ_ite_mem]
    _ = ∑ i ∈ Finset.range k, ∑ v : V,
        ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
          (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib]
    _ = ∑ v : V, ∑ i ∈ Finset.range k,
        ((if v ∈ positiveLevelClass (k := k) a b i then (1 : ℤ) else 0) -
          (if v ∈ negativeLevelClass (k := k) a b i then (1 : ℤ) else 0)) := by
      rw [Finset.sum_comm]
    _ = ∑ v, (((k : ℤ) - b v) - a v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact sum_range_levelClass_indicators a b ha hb v

end FiniteVertices

end LinialBerge
