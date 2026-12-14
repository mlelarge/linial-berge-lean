module

public import LinialBergeBranches.DFS.Step0004
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- The two vertex-induced digraphs associated with a digraph on a sum type. -/
def sumLeft (D : Digraph (V ⊕ W)) : Digraph V :=
  digraphComap (Sum.inl : V → V ⊕ W) D

def sumRight (D : Digraph (V ⊕ W)) : Digraph W :=
  digraphComap (Sum.inr : W → V ⊕ W) D

/-- Join the retained digraphs of two component forests. All arcs from the
right component to the left component are retained, while arcs in the opposite
direction will be excluded by hypothesis. -/
def componentKept {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D)) :
    Digraph (V ⊕ W) where
  arc
    | Sum.inl a, Sum.inl b => L.kept.arc a b
    | Sum.inr a, Sum.inr b => R.kept.arc a b
    | Sum.inr a, Sum.inl b => D.arc (Sum.inr a) (Sum.inl b)
    | Sum.inl _, Sum.inr _ => False
  loopless := by
    intro a haa
    cases a with
    | inl a => exact L.kept.loopless a haa
    | inr a => exact R.kept.loopless a haa

/-- The ancestor relations on the two components are left unchanged. In
particular, the join introduces no cross-component ancestor pairs. -/
def componentAbove {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D)) :
    V ⊕ W → V ⊕ W → Prop
  | Sum.inl a, Sum.inl b => L.above a b
  | Sum.inr a, Sum.inr b => R.above a b
  | _, _ => False

/-- A strict upper bound for all ranks in the left component. -/
def rankOffset [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) : ℕ :=
  (∑ a, L.rank a) + 1

theorem rank_lt_rankOffset [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (a : V) :
    L.rank a < rankOffset L := by
  have hle : L.rank a ≤ ∑ i : V, L.rank i := by
    exact Finset.single_le_sum
      (fun i _ => Nat.zero_le (L.rank i)) (Finset.mem_univ a)
  unfold rankOffset
  omega

/-- Shift the right-hand ranks above every left-hand rank. Consequently every
retained arc from the right component to the left component decreases rank. -/
def componentRank [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D)) :
    V ⊕ W → ℕ
  | Sum.inl a => L.rank a
  | Sum.inr a => rankOffset L + R.rank a

/-- Combine normal forests on the two sides of a sum type. There must be no
arc from the left side to the right side. Arcs in the reverse direction can
all be retained after offsetting the right-hand ranks. This is the component
join needed when a reachable block is separated from the remaining graph. -/
def componentNormalForest [Fintype V] {D : Digraph (V ⊕ W)}
    (L : NormalForest (sumLeft D)) (R : NormalForest (sumRight D))
    (hsep : ∀ (a : V) (b : W), ¬ D.arc (Sum.inl a) (Sum.inr b)) :
    NormalForest D where
  kept := componentKept L R
  included := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.included a b hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact hab
        | inr b => exact R.included a b hab
  rank := componentRank L R
  arc_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.arc_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change L.rank b < rankOffset L + R.rank a
            have hb := rank_lt_rankOffset L b
            omega
        | inr b =>
            change rankOffset L + R.rank b < rankOffset L + R.rank a
            have h := R.arc_decreases hab
            omega
  above := componentAbove L R
  above_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.above_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact False.elim hab
        | inr b =>
            change rankOffset L + R.rank b < rankOffset L + R.rank a
            have h := R.above_decreases hab
            omega
  above_trans := by
    intro a b c hab hbc
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            cases c with
            | inl c => exact L.above_trans hab hbc
            | inr c => exact False.elim hbc
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact False.elim hab
        | inr b =>
            cases c with
            | inl c => exact False.elim hbc
            | inr c => exact R.above_trans hab hbc
  ancestors_comparable := by
    intro a b c hac hbc
    cases c with
    | inl c =>
        cases a with
        | inl a =>
            cases b with
            | inl b =>
                rcases L.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inl : V → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
            | inr b => exact False.elim hbc
        | inr a => exact False.elim hac
    | inr c =>
        cases a with
        | inl a => exact False.elim hac
        | inr a =>
            cases b with
            | inl b => exact False.elim hbc
            | inr b =>
                rcases R.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inr : W → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
  omitted := by
    intro a b hab hnot
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            apply L.omitted hab
            intro hkept
            exact hnot hkept
        | inr b => exact (hsep a b hab).elim
    | inr a =>
        cases b with
        | inl b => exact (hnot hab).elim
        | inr b =>
            apply R.omitted hab
            intro hkept
            exact hnot hkept
  segment := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            rcases L.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inl : V → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := L.kept) (D := componentKept L R)
                (Sum.inl : V → V ⊕ W) (by
                  intro x y hxy
                  simpa using hxy) (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact False.elim hab
        | inr b =>
            rcases R.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inr : W → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := R.kept) (D := componentKept L R)
                (Sum.inr : W → V ⊕ W) (by
                  intro x y hxy
                  simpa using hxy) (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv

/-- Existence form of the rank-offset component join. -/
theorem normalForest_sum [Fintype V] (D : Digraph (V ⊕ W))
    (hsep : ∀ (a : V) (b : W), ¬ D.arc (Sum.inl a) (Sum.inr b))
    (hL : Nonempty (NormalForest (sumLeft D)))
    (hR : Nonempty (NormalForest (sumRight D))) :
    Nonempty (NormalForest D) := by
  rcases hL with ⟨L⟩
  rcases hR with ⟨R⟩
  exact ⟨componentNormalForest L R hsep⟩

end LinialBerge.DFS
