module

public import LinialBergeSteps.Step0008
public import LinialBerge.BranchTargets
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- A finite nonempty set closed under a permutation successor contains a
successor jump which is not an arc, whenever arcs strictly decrease rank.
Indeed, such an arc issuing from a minimum-rank vertex would contradict
minimality. -/
lemma exists_not_arc_of_invariant
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v}, H.arc u v → rank v < rank u)
    (σ : Equiv.Perm V) (s : Finset V) (hs : s.Nonempty)
    (hclosed : ∀ z ∈ s, σ z ∈ s) :
    ∃ z ∈ s, ¬ H.arc z (σ z) := by
  classical
  have hranks : (s.image rank).Nonempty := by
    rcases hs with ⟨x, hx⟩
    exact ⟨rank x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  rcases Finset.mem_image.mp
      (Finset.min'_mem (s.image rank) hranks) with ⟨z, hzs, hzrank⟩
  refine ⟨z, hzs, ?_⟩
  intro harc
  have hle : (s.image rank).min' hranks ≤ rank (σ z) := by
    exact Finset.min'_le (s.image rank) (rank (σ z))
      (Finset.mem_image.mpr ⟨σ z, hclosed z hzs, rfl⟩)
  have hlt : rank (σ z) < rank z := hdecreases harc
  omega

/-- Every nonempty permutation-invariant set on which the permutation has no
fixed points contains a nonfixed jump outside the retained forest.  Applied
to a nontrivial permutation cycle, this supplies the compulsory non-arc at
which the cycle must be split. -/
theorem NormalForest.exists_nonfixed_not_arc_of_invariant
    {D : Digraph V} (F : NormalForest D) (σ : Equiv.Perm V)
    (s : Finset V) (hs : s.Nonempty)
    (hclosed : ∀ z ∈ s, σ z ∈ s)
    (hmoved : ∀ z ∈ s, z ≠ σ z) :
    ∃ z ∈ s, z ≠ σ z ∧ ¬ F.kept.arc z (σ z) := by
  rcases exists_not_arc_of_invariant (H := F.kept) (rank := F.rank)
      F.arc_decreases σ s hs hclosed with ⟨z, hzs, hzarc⟩
  exact ⟨z, hzs, hmoved z hzs, hzarc⟩

end FiniteVertices

end LinialBerge
