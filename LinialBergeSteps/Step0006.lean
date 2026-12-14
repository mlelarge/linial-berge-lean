module

public import LinialBergeSteps.Step0005
public import LinialBerge.BranchTargets
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

section DecidableVertices

variable [DecidableEq V]

set_option linter.unusedSectionVars false

/-- Among the strict `S`-descendants of `u`, one of greatest forest rank has
no intermediate strict `S`-descendant. -/
lemma NormalForest.exists_closest_descendant {D : Digraph V}
    (F : NormalForest D) {S : Finset V} {u : V}
    (h : ∃ v ∈ S, F.above u v) :
    ∃ v ∈ S, F.above u v ∧
      ∀ w ∈ S, F.above u w → ¬ F.above w v := by
  classical
  rcases h with ⟨v₀, hv₀S, huv₀⟩
  let desc : Finset V := S.filter fun v => F.above u v
  have hdesc : desc.Nonempty := by
    refine ⟨v₀, ?_⟩
    change v₀ ∈ S.filter (fun v => F.above u v)
    exact Finset.mem_filter.mpr ⟨hv₀S, huv₀⟩
  have hranks : (desc.image F.rank).Nonempty := by
    rcases hdesc with ⟨v, hv⟩
    exact ⟨F.rank v, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  rcases Finset.mem_image.mp
      (Finset.max'_mem (desc.image F.rank) hranks) with ⟨v, hv, hrank⟩
  have hv' : v ∈ S ∧ F.above u v := by
    change v ∈ S.filter (fun v => F.above u v) at hv
    exact Finset.mem_filter.mp hv
  refine ⟨v, hv'.1, hv'.2, ?_⟩
  intro w hwS huw hwv
  have hwd : w ∈ desc := by
    change w ∈ S.filter (fun v => F.above u v)
    exact Finset.mem_filter.mpr ⟨hwS, huw⟩
  have hwr : F.rank w ∈ desc.image F.rank :=
    Finset.mem_image.mpr ⟨w, hwd, rfl⟩
  have hle : F.rank w ≤ (desc.image F.rank).max' hranks :=
    Finset.le_max' _ _ hwr
  have hlt : F.rank v < F.rank w := F.above_decreases hwv
  rw [hrank] at hlt
  exact (Nat.not_lt_of_ge hle) hlt

/-- Cutting the directed tree segment to a closest strict `S`-descendant
produces a cut vertex of which `u` is the nearest strict `S`-ancestor. -/
lemma NormalForest.exists_nearest_cut {D : Digraph V}
    (F : NormalForest D) (C : StableCutPair F.kept) {u v : V}
    (huS : u ∈ C.S) (hvS : v ∈ C.S) (huv : F.above u v)
    (hclosest : ∀ w ∈ C.S, F.above u w → ¬ F.above w v) :
    ∃ t ∈ C.T, IsNearestAncestor F.above C.S u t := by
  classical
  rcases F.segment huv with ⟨inner, hpath, hinner⟩
  have hne : u ≠ v := by
    intro h
    subst v
    exact Nat.lt_irrefl _ (F.above_decreases huv)
  have hhead : (u :: (inner ++ [v])).head? = some u := by
    rfl
  have hlast_aux : ∀ (l : List V) (x y : V),
      (x :: (l ++ [y])).getLast? = some y := by
    intro l
    induction l with
    | nil =>
        intro x y
        rfl
    | cons a l ih =>
        intro x y
        change (a :: (l ++ [y])).getLast? = some y
        exact ih a y
  have hlast : (u :: (inner ++ [v])).getLast? = some v :=
    hlast_aux inner u v
  rcases C.cut huS hvS hne (u :: (inner ++ [v])) hpath hhead hlast with
    ⟨t, htT, ht⟩
  have htinner : t ∈ inner := by
    simpa using ht
  have htabove := hinner t htinner
  refine ⟨t, htT, huS, htabove.1, ?_⟩
  intro w hwS huw hwt
  exact hclosest w hwS huw (F.above_trans hwt htabove.2)

/-- The single-pair forest estimate, assuming only the normal-forest
interface. The nearest-ancestor assignment is constructed from directed tree
segments and the cut property. -/
theorem StableCutPair.exists_stable_subset_card_bound_of_normalForest
    {D : Digraph V} (F : NormalForest D) (C : StableCutPair F.kept) :
    ∃ M : Finset V, M ⊆ C.S ∧ Stable D M ∧
      C.S.card ≤ M.card + C.T.card := by
  classical
  have homitted : OmittedArcsToAncestors D F.kept F.above := by
    intro u v huv hnot
    exact F.omitted huv hnot
  have hcomp : AncestorsComparable F.above := by
    intro u v t hut hvt
    rcases F.ancestors_comparable hut hvt with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hex : ∀ u : V, ∃ t : V,
      u ∈ C.S \ minimalElements F.above C.S →
        t ∈ C.T ∧ IsNearestAncestor F.above C.S u t := by
    intro u
    by_cases hu : u ∈ C.S \ minimalElements F.above C.S
    · have huS : u ∈ C.S := (Finset.mem_sdiff.mp hu).1
      have hdesc : ∃ v ∈ C.S, F.above u v := by
        by_contra h
        push_neg at h
        exact (Finset.mem_sdiff.mp hu).2
          ((mem_minimalElements F.above C.S).mpr ⟨huS, h⟩)
      rcases F.exists_closest_descendant hdesc with
        ⟨v, hvS, huv, hclosest⟩
      rcases F.exists_nearest_cut C huS hvS huv hclosest with
        ⟨t, htT, htnear⟩
      exact ⟨t, fun _ => ⟨htT, htnear⟩⟩
    · exact ⟨u, fun h => (hu h).elim⟩
  choose f hf using hex
  refine C.exists_stable_subset_card_bound_of_nearest
    (D := D) (A := F.above) homitted hcomp f ?_ ?_
  · intro u hu
    exact (hf u hu).1
  · intro u hu
    exact (hf u hu).2

end DecidableVertices

end LinialBerge
