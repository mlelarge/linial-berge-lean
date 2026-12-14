module

public import LinialBergeBranches.DFS.Step0005
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- The equivalence between a vertex type and the sum of a set of vertices and
its complement. -/
noncomputable def setSumEquiv (s : Set V) :
    (s ⊕ {x : V // x ∉ s}) ≃ V := by
  classical
  refine
    { toFun := fun
        | Sum.inl a => a.1
        | Sum.inr a => a.1
      invFun := fun y =>
        if hy : y ∈ s then Sum.inl ⟨y, hy⟩ else Sum.inr ⟨y, hy⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    cases x with
    | inl a => simp [a.2]
    | inr a => simp [a.2]
  · intro y
    by_cases hy : y ∈ s
    · simp [hy]
    · simp [hy]

/-- Transport a normal forest back from a digraph pulled back along an
equivalence. The two pullbacks around the round trip have exactly the same
arcs as the original digraph, so extension along their inclusion adds no new
arcs. -/
def normalForestOfComap {D : Digraph V} (e : W ≃ V)
    (F : NormalForest (digraphComap e D)) : NormalForest D :=
  normalForestExtend (normalForestComap F e.symm)
    (by
      intro a b hab
      change D.arc (e (e.symm a)) (e (e.symm b)) at hab
      simpa only [Equiv.apply_symm_apply] using hab)
    (by
      intro a b hab hnot
      exfalso
      apply hnot
      change D.arc (e (e.symm a)) (e (e.symm b))
      simpa only [Equiv.apply_symm_apply] using hab)

/-- Existence form of transport back along an equivalence. -/
theorem normalForest_of_comap {D : Digraph V} (e : W ≃ V)
    (h : Nonempty (NormalForest (digraphComap e D))) :
    Nonempty (NormalForest D) := by
  rcases h with ⟨F⟩
  exact ⟨normalForestOfComap e F⟩

/-- Reduce the forest construction to the reachable block of a prescribed
vertex and its complement. The reachable block is closed under outgoing arcs,
so the component join applies: every cross-component arc goes from the
complement into the reachable block and is retained after the rank offset. -/
theorem normalForest_reachableBlock [Fintype V] [DecidableEq V]
    (D : Digraph V) (r : V)
    (hBlock : Nonempty (NormalForest
      (induced D (reachableBlock D r))))
    (hCompl : Nonempty (NormalForest
      (induced D {y | y ∉ reachableBlock D r}))) :
    Nonempty (NormalForest D) := by
  classical
  let s : Set V := reachableBlock D r
  let e : (s ⊕ {x : V // x ∉ s}) ≃ V := setSumEquiv s
  let E : Digraph (s ⊕ {x : V // x ∉ s}) := digraphComap e D
  have hsep : ∀ (a : s) (b : {x : V // x ∉ s}),
      ¬ E.arc (Sum.inl a) (Sum.inr b) := by
    intro a b hab
    have ha : Reachable D r a.1 := a.2
    change D.arc a.1 b.1 at hab
    have hb : Reachable D r b.1 := ha.tail hab
    exact b.2 hb
  have hL : Nonempty (NormalForest (sumLeft E)) := by
    change Nonempty (NormalForest (induced D s))
    exact hBlock
  have hR : Nonempty (NormalForest (sumRight E)) := by
    change Nonempty (NormalForest (induced D {y | y ∉ s}))
    exact hCompl
  have hE : Nonempty (NormalForest E) :=
    normalForest_sum E hsep hL hR
  exact normalForest_of_comap e hE

end LinialBerge.DFS
