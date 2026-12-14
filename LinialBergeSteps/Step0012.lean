module

public import LinialBergeSteps.Step0011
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

/-- The positive level classes reindexed by `Fin k`. -/
noncomputable def positiveFinLevelClass {k : ℕ} (a b : V → ℤ) (i : Fin k) :
    Finset V :=
  positiveLevelClass (k := k) a b i.val

/-- The negative level classes reindexed by `Fin k`. -/
noncomputable def negativeFinLevelClass {k : ℕ} (a b : V → ℤ) (i : Fin k) :
    Finset V :=
  negativeLevelClass (k := k) a b i.val

@[simp] lemma mem_positiveFinLevelClass {k : ℕ} (a b : V → ℤ)
    (i : Fin k) {v : V} :
    v ∈ positiveFinLevelClass a b i ↔
      a v < (i.val : ℤ) + 1 ∧
        (i.val : ℤ) + 1 ≤ (k : ℤ) - b v := by
  simp [positiveFinLevelClass]

@[simp] lemma mem_negativeFinLevelClass {k : ℕ} (a b : V → ℤ)
    (i : Fin k) {v : V} :
    v ∈ negativeFinLevelClass a b i ↔
      (k : ℤ) - b v < (i.val : ℤ) + 1 ∧
        (i.val : ℤ) + 1 ≤ a v := by
  simp [negativeFinLevelClass]

/-- Arc covering makes each positive level class stable. -/
theorem stable_positiveFinLevelClass (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v) (i : Fin k) :
    Stable H (positiveFinLevelClass a b i) := by
  intro u hu v hv huv
  have hu' := (mem_positiveFinLevelClass a b i).mp hu
  have hv' := (mem_positiveFinLevelClass a b i).mp hv
  have harc := arc_level_inequality_of_splitWeight_cover H hcover huv
  omega

/-- The positive level classes are pairwise disjoint. -/
theorem disjoint_positiveFinLevelClass (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (positiveFinLevelClass a b i) (positiveFinLevelClass a b j) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro v hvi hvj
  have hi := (mem_positiveFinLevelClass a b i).mp hvi
  have hj := (mem_positiveFinLevelClass a b j).mp hvj
  have hdiag := diagonal_level_inequality_of_splitWeight_cover H hcover v
  apply hij
  apply Fin.ext
  omega

/-- At a fixed level, the prospective stable set and cut set are disjoint. -/
theorem disjoint_positiveFinLevelClass_negativeFinLevelClass
    {k : ℕ} (a b : V → ℤ) (i : Fin k) :
    Disjoint (positiveFinLevelClass (k := k) a b i)
      (negativeFinLevelClass (k := k) a b i) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro v hp hn
  have hp' := (mem_positiveFinLevelClass a b i).mp hp
  have hn' := (mem_negativeFinLevelClass a b i).mp hn
  omega

/-- Reindexing the signed level-class cardinality identity from a range to
`Fin k` preserves the total assignment level difference. -/
theorem sum_fin_levelClass_cards_eq_sum_levelDifferences
    {k : ℕ} (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ)) :
    (∑ i : Fin k,
      (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
        ((negativeFinLevelClass (k := k) a b i).card : ℤ))) =
      ∑ v, (((k : ℤ) - b v) - a v) := by
  classical
  calc
    (∑ i : Fin k,
      (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
        ((negativeFinLevelClass (k := k) a b i).card : ℤ))) =
        ∑ i ∈ Finset.range k,
          (((positiveLevelClass (k := k) a b i).card : ℤ) -
            ((negativeLevelClass (k := k) a b i).card : ℤ)) := by
      simpa only [positiveFinLevelClass, negativeFinLevelClass] using
        (Fin.sum_univ_eq_sum_range
          (fun i : ℕ =>
            (((positiveLevelClass (k := k) a b i).card : ℤ) -
              ((negativeLevelClass (k := k) a b i).card : ℤ))) k)
    _ = ∑ v, (((k : ℤ) - b v) - a v) :=
      sum_range_levelClass_cards_eq_sum_levelDifferences a b ha hb

/-- The structural part of the level-certificate construction: its positive
classes are stable and pairwise disjoint, each positive class is disjoint
from the corresponding negative class, and their signed cardinalities carry
exactly the assignment bound. -/
theorem finLevelClasses_spec (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ))
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v) :
    (∀ i, Stable H (positiveFinLevelClass (k := k) a b i)) ∧
    (∀ i j, i ≠ j →
      Disjoint (positiveFinLevelClass (k := k) a b i)
        (positiveFinLevelClass (k := k) a b j)) ∧
    (∀ i, Disjoint (positiveFinLevelClass (k := k) a b i)
      (negativeFinLevelClass (k := k) a b i)) ∧
    ((∑ i : Fin k,
      (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
        ((negativeFinLevelClass (k := k) a b i).card : ℤ))) =
      ∑ v, (((k : ℤ) - b v) - a v)) := by
  refine ⟨fun i => stable_positiveFinLevelClass H hcover i, ?_,
    fun i => disjoint_positiveFinLevelClass_negativeFinLevelClass
      (k := k) a b i,
    sum_fin_levelClass_cards_eq_sum_levelDifferences a b ha hb⟩
  intro i j hij
  exact disjoint_positiveFinLevelClass H hcover hij

end FiniteVertices

end LinialBerge
