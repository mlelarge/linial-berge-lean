module

public import LinialBergeBranches.DFS.Step0003
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- Pull a digraph back along a function on vertices. No injectivity is needed. -/
def digraphComap (f : W → V) (D : Digraph V) : Digraph W where
  arc a b := D.arc (f a) (f b)
  loopless a haa := D.loopless (f a) haa

/-- Chains transport along a map preserving the arc relation. -/
theorem isChain_map {H : Digraph W} {D : Digraph V} (f : W → V)
    (harcs : ∀ {a b}, H.arc a b → D.arc (f a) (f b))
    {p : List W} (hp : List.IsChain H.arc p) :
    List.IsChain D.arc (p.map f) := by
  induction p with
  | nil => simp
  | cons a t ih =>
      cases t with
      | nil => simp
      | cons b t =>
          simp only [List.map_cons]
          rw [List.isChain_cons_cons] at hp ⊢
          exact ⟨harcs hp.1, ih hp.2⟩

/-- An injective arc-preserving map transports directed simple paths. -/
theorem isPath_map {H : Digraph W} {D : Digraph V} (f : W → V)
    (hf : Function.Injective f)
    (harcs : ∀ {a b}, H.arc a b → D.arc (f a) (f b))
    {p : List W} (hp : IsPath H p) : IsPath D (p.map f) := by
  rcases hp with ⟨hne, hnodup, hchain⟩
  refine ⟨?_, hnodup.map hf, isChain_map f harcs hchain⟩
  simpa using hne

/-- In particular, a path in an induced digraph projects to a path in the
original digraph. -/
theorem isPath_induced {D : Digraph V} {s : Set V} {p : List s}
    (hp : IsPath (induced D s) p) :
    IsPath D (p.map Subtype.val) :=
  isPath_map Subtype.val Subtype.val_injective (fun h => h) hp

/-- Transport a normal forest along an equivalence of vertex types. The
segment paths are mapped back by the inverse equivalence, so their simplicity
and all their internal-vertex conditions are preserved. -/
def normalForestComap {D : Digraph V} (F : NormalForest D) (e : W ≃ V) :
    NormalForest (digraphComap e D) where
  kept := digraphComap e F.kept
  included := by
    intro a b hab
    exact F.included (e a) (e b) hab
  rank := fun a => F.rank (e a)
  arc_decreases := by
    intro a b hab
    exact F.arc_decreases hab
  above := fun a b => F.above (e a) (e b)
  above_decreases := by
    intro a b hab
    exact F.above_decreases hab
  above_trans := by
    intro a b c hab hbc
    exact F.above_trans hab hbc
  ancestors_comparable := by
    intro a b c hac hbc
    rcases F.ancestors_comparable hac hbc with hab | hab | hba
    · exact Or.inl (e.injective hab)
    · exact Or.inr (Or.inl hab)
    · exact Or.inr (Or.inr hba)
  omitted := by
    intro a b hab hnot
    exact F.omitted hab hnot
  segment := by
    intro a b hab
    rcases F.segment hab with ⟨inner, hpath, hinner⟩
    refine ⟨inner.map e.symm, ?_, ?_⟩
    · have hpath' := isPath_map (H := F.kept)
        (D := digraphComap (e : W → V) F.kept)
        e.symm e.symm.injective (by
          intro x y hxy
          change F.kept.arc (e (e.symm x)) (e (e.symm y))
          simpa only [Equiv.apply_symm_apply] using hxy) hpath
      simpa only [List.map_cons, List.map_append, List.map_nil,
        Equiv.symm_apply_apply] using hpath'
    · intro t ht
      rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
      simpa only [Equiv.apply_symm_apply] using hinner v hv

/-- Existence of a normal forest is invariant under relabelling the vertices
and pulling back the digraph. This will transport recursive forests on induced
subtypes back to any equivalent decomposition of the original vertex type. -/
theorem normalForest_comap {D : Digraph V} (F : NormalForest D) (e : W ≃ V) :
    Nonempty (NormalForest (digraphComap e D)) :=
  ⟨normalForestComap F e⟩

/-- Extend the ambient digraph without changing a normal forest. Every newly
added arc must already point from a descendant to an ancestor whenever it is
not one of the retained arcs. -/
def normalForestExtend {H D : Digraph V} (F : NormalForest H)
    (hHD : ArcIncluded H D)
    (hnew : ∀ {a b}, D.arc a b → ¬ H.arc a b → F.above b a) :
    NormalForest D where
  kept := F.kept
  included := by
    intro a b hab
    exact hHD a b (F.included a b hab)
  rank := F.rank
  arc_decreases := F.arc_decreases
  above := F.above
  above_decreases := F.above_decreases
  above_trans := F.above_trans
  ancestors_comparable := F.ancestors_comparable
  omitted := by
    intro a b hab hnot
    by_cases hH : H.arc a b
    · exact F.omitted hH hnot
    · exact hnew hab hH
  segment := F.segment

/-- Packaged existence form of `normalForestExtend`. -/
theorem normalForest_extend {H D : Digraph V} (F : NormalForest H)
    (hHD : ArcIncluded H D)
    (hnew : ∀ {a b}, D.arc a b → ¬ H.arc a b → F.above b a) :
    Nonempty (NormalForest D) :=
  ⟨normalForestExtend F hHD hnew⟩

end LinialBerge.DFS
