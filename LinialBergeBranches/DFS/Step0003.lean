module

public import LinialBergeBranches.DFS.Step0002
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- The digraph induced on a set of vertices. -/
def induced (D : Digraph V) (s : Set V) : Digraph s where
  arc a b := D.arc a.1 b.1
  loopless a haa := D.loopless a.1 haa

/-- Reachability in an induced digraph projects to reachability in the original
digraph. -/
theorem reachable_of_induced {D : Digraph V} {s : Set V} {a b : s}
    (h : Reachable (induced D s) a b) : Reachable D a.1 b.1 := by
  induction h with
  | refl => exact Reachable.refl D a.1
  | tail _ hstep ih => exact ih.tail hstep

/-- After choosing the excursion rooted at `x`, the residual vertices are
those other than `r` which have not already been included in its block. -/
def residual (D : Digraph V) (r x : V) : Set V :=
  {y | y ≠ r ∧ y ∉ excursionBlock D r x}

/-- The root, the excursion block, and the residual vertex set exhaust the
vertex type. -/
theorem root_or_excursion_or_residual (D : Digraph V) (r x y : V) :
    y = r ∨ y ∈ excursionBlock D r x ∨ y ∈ residual D r x := by
  by_cases hyr : y = r
  · exact Or.inl hyr
  by_cases hy : y ∈ excursionBlock D r x
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr ⟨hyr, hy⟩)

theorem residual_finite [Finite V] (D : Digraph V) (r x : V) :
    (residual D r x).Finite :=
  Set.toFinite _

/-- A vertex reachable from `r` in the residual complement can be reached by
first taking an arc from `r` directly into that complement and then remaining
in its induced digraph. Thus, after deleting repeated visits to `r`, a reachability
witness cannot pass through the completed excursion block: such a block has no
exit other than an arc back to `r`. -/
theorem reachable_root_to_residual (D : Digraph V) {r x b : V}
    (hrx : D.arc r x) (h : Reachable D r b) :
    ∀ hb : b ∈ residual D r x,
      ∃ a : residual D r x,
        D.arc r a.1 ∧
          Reachable (induced D (residual D r x)) a ⟨b, hb⟩ := by
  induction h with
  | refl =>
      intro hb
      exact (hb.1 rfl).elim
  | @tail y z hry hyz ih =>
      intro hz
      by_cases hy : y = r
      · subst y
        exact ⟨⟨z, hz⟩, hyz, Reachable.refl _ _⟩
      · have hyE : y ∉ excursionBlock D r x := by
          intro hyE
          rcases (excursionBlock_spec D hrx).2.2.2 hyE hyz with hzr | hzE
          · exact hz.1 hzr
          · exact hz.2 hzE
        have hyr : y ∈ residual D r x := ⟨hy, hyE⟩
        rcases ih hyr with ⟨a, hra, hay⟩
        exact ⟨a, hra, hay.tail hyz⟩

end LinialBerge.DFS
