module

public import LinialBergeSteps.Step0007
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

/-- Retained arcs have weight `k`, diagonal entries have weight `k − 1`,
and all remaining entries have weight zero. -/
noncomputable def splitWeight (H : Digraph V) (k : ℕ) (u v : V) : ℤ := by
  classical
  exact if H.arc u v then (k : ℤ) else if u = v then (k : ℤ) - 1 else 0

/-- The path-partition cost left available by a successor entry. -/
noncomputable def splitBudget (H : Digraph V) (k : ℕ)
    (σ : Equiv.Perm V) (v : V) : ℤ :=
  (k : ℤ) - splitWeight H k v (σ v)

/-- The splitting weights are admissible for integral assignment duality. -/
lemma splitWeight_bounds (H : Digraph V) {k : ℕ} (hk : 0 < k) (u v : V) :
    0 ≤ splitWeight H k u v ∧ splitWeight H k u v ≤ (k : ℤ) := by
  classical
  unfold splitWeight
  split_ifs with huv h
  · exact ⟨by positivity, le_rfl⟩
  · constructor <;> omega
  · exact ⟨le_rfl, by positivity⟩

lemma splitBudget_nonneg (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ}
    (hk : 0 < k) (v : V) :
    0 ≤ splitBudget H k σ v := by
  exact sub_nonneg.mpr (splitWeight_bounds H hk v (σ v)).2

/-- A non-arc jump pays one at a fixed point and `k` otherwise. -/
lemma splitBudget_of_not_arc (H : Digraph V) (k : ℕ)
    (σ : Equiv.Perm V) (v : V) (harc : ¬ H.arc v (σ v)) :
    splitBudget H k σ v = if v = σ v then 1 else (k : ℤ) := by
  classical
  by_cases hfixed : v = σ v
  · have hweight : splitWeight H k v (σ v) = (k : ℤ) - 1 := by
      unfold splitWeight
      rw [if_neg harc, if_pos hfixed]
    unfold splitBudget
    rw [hweight, if_pos hfixed]
    ring
  · have hweight : splitWeight H k v (σ v) = 0 := by
      unfold splitWeight
      rw [if_neg harc, if_neg hfixed]
    unfold splitBudget
    rw [hweight, if_neg hfixed]
    ring

namespace PathPartition

/-- Summing over the vertex finsets of a path partition is summing over all
vertices. Coverage and uniqueness give both disjointness and totality. -/
lemma sum_toFinset {D : Digraph V} (P : PathPartition D) (f : V → ℤ) :
    (∑ p ∈ P.paths, ∑ v ∈ p.toFinset, f v) = ∑ v, f v := by
  have hdisjoint : ∀ p ∈ P.paths, ∀ q ∈ P.paths, p ≠ q →
      Disjoint p.toFinset q.toFinset := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr ?_
    intro v hvp hvq
    rcases P.cover v with ⟨r, hr, hunique⟩
    have hpr : p = r := hunique p ⟨hp, by simpa using hvp⟩
    have hqr : q = r := hunique q ⟨hq, by simpa using hvq⟩
    exact hpq (hpr.trans hqr.symm)
  have hcover : P.paths.biUnion (fun p => p.toFinset) = Finset.univ := by
    ext v
    constructor
    · intro _
      exact Finset.mem_univ v
    · intro _
      rcases P.cover v with ⟨p, hp, _⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp.1, by simpa using hp.2⟩
  calc
    (∑ p ∈ P.paths, ∑ v ∈ p.toFinset, f v) =
        ∑ v ∈ P.paths.biUnion (fun p => p.toFinset), f v := by
      symm
      exact Finset.sum_biUnion hdisjoint
    _ = ∑ v ∈ (Finset.univ : Finset V), f v := by rw [hcover]
    _ = ∑ v, f v := rfl

/-- If every path has a vertex whose budget pays its norm, the total successor
budget pays the norm of the entire partition. -/
theorem norm_le_sum_splitBudget_of_charges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H)
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ((min k p.length : ℕ) : ℤ) ≤ splitBudget H k σ z) :
    (P.norm k : ℤ) ≤ ∑ v, splitBudget H k σ v := by
  calc
    (P.norm k : ℤ) =
        ∑ p ∈ P.paths, ((min k p.length : ℕ) : ℤ) := by
      simp [PathPartition.norm]
    _ ≤ ∑ p ∈ P.paths, ∑ v ∈ p.toFinset, splitBudget H k σ v := by
      apply Finset.sum_le_sum
      intro p hp
      rcases hcharge p hp with ⟨z, hzp, hz⟩
      calc
        ((min k p.length : ℕ) : ℤ) ≤ splitBudget H k σ z := hz
        _ ≤ ∑ v ∈ p.toFinset, splitBudget H k σ v := by
          apply Finset.single_le_sum
          · intro v _
            exact splitBudget_nonneg H σ hk v
          · exact List.mem_toFinset.mpr hzp
    _ = ∑ v, splitBudget H k σ v := P.sum_toFinset _

/-- Suitable non-arc jump charges bound a path-partition norm by the total
permutation budget. A singleton costs one; a longer path costs at most `k`
and is charged to a nonfixed, zero-weight jump. -/
theorem norm_le_sum_splitBudget_of_jumpCharges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H)
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)) :
    (P.norm k : ℤ) ≤ ∑ v, splitBudget H k σ v := by
  apply norm_le_sum_splitBudget_of_charges H σ hk P
  intro p hp
  rcases hcharge p hp with ⟨z, hzp, hzarc, hzne⟩
  refine ⟨z, hzp, ?_⟩
  have hbudget := splitBudget_of_not_arc H k σ z hzarc
  have hpos : 0 < p.length := by
    cases p with
    | nil => simp at hzp
    | cons a l => simp
  have hk1 : 1 ≤ k := hk
  by_cases hlen : p.length = 1
  · have hmin : ((min k p.length : ℕ) : ℤ) = 1 := by
      simp [hlen, min_eq_right hk1]
    rw [hmin, hbudget]
    split_ifs with hfixed
    · norm_num
    · exact_mod_cast hk1
  · have hgt : 1 < p.length := by omega
    rw [hbudget, if_neg (hzne hgt)]
    exact_mod_cast Nat.min_le_left k p.length

end PathPartition

end FiniteVertices

end LinialBerge
