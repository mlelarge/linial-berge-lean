module

public import LinialBergeBranches.DFS.Step0008
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- If no arc leaves `r`, then `r` is the only vertex reachable from `r`. -/
theorem eq_root_of_reachable_of_no_outgoing {D : Digraph V} {r y : V}
    (hry : Reachable D r y) (hno : ∀ z, ¬ D.arc r z) : y = r := by
  induction hry with
  | refl => rfl
  | @tail a b hra hab ih =>
      have ha : a = r := ih
      subst a
      exact (hno b hab).elim

/-- Base case of the rooted recursion: if every vertex is reachable from `r`
and no arc leaves `r`, the vertex type is a subsingleton. -/
theorem rootedNormalForest_of_no_outgoing (D : Digraph V) (r : V)
    (hreach : ∀ y, Reachable D r y) (hno : ∀ z, ¬ D.arc r z) :
    Nonempty (RootedNormalForest D r) := by
  letI : Subsingleton V :=
    ⟨fun a b =>
      (eq_root_of_reachable_of_no_outgoing (D := D) (hreach a) hno).trans
        (eq_root_of_reachable_of_no_outgoing (D := D) (hreach b) hno).symm⟩
  exact ⟨rootedNormalForestOfSubsingleton D r⟩

/-- Specialized excursion/complement grafting step. The left forest is rooted
at the first discovered vertex `x`, and the right forest is rooted at `r` after
deleting the entire excursion. Every arc leaving the excursion returns to `r`,
so the general graft supplies a rooted normal forest on the original digraph. -/
theorem rootedNormalForest_excursion [Fintype V] [DecidableEq V]
    (D : Digraph V) {r x : V} (hrx : D.arc r x)
    (hL : Nonempty (RootedNormalForest
      (induced D (excursionBlock D r x)) ⟨x, AvoidReachable.refl⟩))
    (hR : Nonempty (RootedNormalForest
      (induced D {z : V | z ∉ excursionBlock D r x})
      ⟨r, root_not_mem_excursionBlock D hrx⟩)) :
    Nonempty (RootedNormalForest D r) := by
  classical
  let s : Set V := excursionBlock D r x
  let e : (s ⊕ {z : V // z ∉ s}) ≃ V := setSumEquiv s
  let E : Digraph (s ⊕ {z : V // z ∉ s}) := digraphComap e D
  let x' : s := ⟨x, AvoidReachable.refl⟩
  let r' : {z : V // z ∉ s} :=
    ⟨r, root_not_mem_excursionBlock D hrx⟩
  have hback : ∀ {a : s} {b : {z : V // z ∉ s}},
      E.arc (Sum.inl a) (Sum.inr b) → b = r' := by
    intro a b hab
    change D.arc a.1 b.1 at hab
    rcases (excursionBlock_spec D hrx).2.2.2 a.2 hab with hbr | hbE
    · apply Subtype.ext
      exact hbr
    · exact (b.2 hbE).elim
  have hrx' : E.arc (Sum.inr r') (Sum.inl x') := by
    change D.arc r x
    exact hrx
  have hL' : Nonempty (RootedNormalForest (sumLeft E) x') := by
    change Nonempty (RootedNormalForest (induced D s) x')
    exact hL
  have hR' : Nonempty (RootedNormalForest (sumRight E) r') := by
    change Nonempty (RootedNormalForest
      (induced D {z : V | z ∉ excursionBlock D r x}) r')
    exact hR
  rcases rootedNormalForest_graft (D := E) hback hrx' hL' hR' with ⟨F⟩
  have hF := rootedNormalForestOfComap e F
  have her : e (Sum.inr r') = r := rfl
  rw [her] at hF
  exact ⟨hF⟩

end LinialBerge.DFS
