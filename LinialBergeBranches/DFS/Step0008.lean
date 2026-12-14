module

public import LinialBergeBranches.DFS.Step0007
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- Prefix a directed simple path by a new vertex and an arc to its first
vertex, provided the new vertex does not already occur on the path. -/
theorem isPath_cons_new {D : Digraph V} {a b : V} {p : List V}
    (hab : D.arc a b) (hp : IsPath D (b :: p)) (ha : a ∉ b :: p) :
    IsPath D (a :: b :: p) := by
  rcases hp with ⟨hne, hnodup, hchain⟩
  refine ⟨by simp, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨ha, hnodup⟩
  · cases p with
    | nil =>
        rw [List.isChain_cons_cons]
        exact ⟨hab, by simp⟩
    | cons c p =>
        rw [List.isChain_cons_cons]
        exact ⟨hab, hchain⟩

/-- Retained arcs for grafting a rooted left forest below the root of a rooted
right forest. Every arc from the right side to the left side is retained;
arcs from the left side to the right side are omitted. -/
def graftKept {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r) : Digraph (V ⊕ W) where
  arc
    | Sum.inl a, Sum.inl b => L.forest.kept.arc a b
    | Sum.inr a, Sum.inr b => R.forest.kept.arc a b
    | Sum.inr a, Sum.inl b => D.arc (Sum.inr a) (Sum.inl b)
    | Sum.inl _, Sum.inr _ => False
  loopless := by
    intro a haa
    cases a with
    | inl a => exact L.forest.kept.loopless a haa
    | inr a => exact R.forest.kept.loopless a haa

/-- The ancestor relation after grafting. The only new strict ancestor pairs
are those from the right-hand root to a vertex of the left excursion. -/
def graftAbove {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r) :
    V ⊕ W → V ⊕ W → Prop
  | Sum.inl a, Sum.inl b => L.forest.above a b
  | Sum.inr a, Sum.inr b => R.forest.above a b
  | Sum.inr a, Sum.inl _ => a = r
  | Sum.inl _, Sum.inr _ => False

/-- Rank the entire left excursion below the right-hand forest. -/
def graftRank [Fintype V] {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r) : V ⊕ W → ℕ
  | Sum.inl a => L.forest.rank a
  | Sum.inr a => rankOffset (D := D) L.forest + R.forest.rank a

/-- Graft a rooted normal forest onto the root of another rooted normal forest.
The arc `r → x` attaches the left root. Every arc leaving the left component
must return to `r`; all arcs in the opposite direction can safely be retained.
The new segment paths are obtained by prefixing the left root-to-vertex paths
with the attaching arc. -/
def graftNormalForest [Fintype V] {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r)
    (hback : ∀ {a : V} {b : W},
      D.arc (Sum.inl a) (Sum.inr b) → b = r)
    (hrx : D.arc (Sum.inr r) (Sum.inl x)) : NormalForest D where
  kept := graftKept L R
  included := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.forest.included a b hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b => exact hab
        | inr b => exact R.forest.included a b hab
  rank := graftRank L R
  arc_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.forest.arc_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change L.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have hb := rank_lt_rankOffset (D := D) L.forest b
            omega
        | inr b =>
            change rankOffset (D := D) L.forest + R.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have h := R.forest.arc_decreases hab
            omega
  above := graftAbove L R
  above_decreases := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact L.forest.above_decreases hab
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change L.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have hb := rank_lt_rankOffset (D := D) L.forest b
            omega
        | inr b =>
            change rankOffset (D := D) L.forest + R.forest.rank b <
              rankOffset (D := D) L.forest + R.forest.rank a
            have h := R.forest.above_decreases hab
            omega
  above_trans := by
    intro a b c hab hbc
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            cases c with
            | inl c => exact L.forest.above_trans hab hbc
            | inr c => exact False.elim hbc
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            cases c with
            | inl c => exact hab
            | inr c => exact False.elim hbc
        | inr b =>
            cases c with
            | inl c =>
                change b = r at hbc
                subst b
                exact (R.not_above_root a hab).elim
            | inr c => exact R.forest.above_trans hab hbc
  ancestors_comparable := by
    intro a b c hac hbc
    cases c with
    | inl c =>
        cases a with
        | inl a =>
            cases b with
            | inl b =>
                rcases L.forest.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inl : V → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
            | inr b =>
                change b = r at hbc
                exact Or.inr (Or.inr hbc)
        | inr a =>
            cases b with
            | inl b =>
                change a = r at hac
                exact Or.inr (Or.inl hac)
            | inr b =>
                change a = r at hac
                change b = r at hbc
                have hab : a = b := hac.trans hbc.symm
                exact Or.inl (congrArg (Sum.inr : W → V ⊕ W) hab)
    | inr c =>
        cases a with
        | inl a => exact False.elim hac
        | inr a =>
            cases b with
            | inl b => exact False.elim hbc
            | inr b =>
                rcases R.forest.ancestors_comparable hac hbc with h | h | h
                · exact Or.inl (congrArg (Sum.inr : W → V ⊕ W) h)
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)
  omitted := by
    intro a b hab hnot
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            apply L.forest.omitted hab
            intro hkept
            exact hnot hkept
        | inr b =>
            change b = r
            exact hback hab
    | inr a =>
        cases b with
        | inl b => exact (hnot hab).elim
        | inr b =>
            apply R.forest.omitted hab
            intro hkept
            exact hnot hkept
  segment := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b =>
            rcases L.forest.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inl : V → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := L.forest.kept)
                (D := graftKept L R) (Sum.inl : V → V ⊕ W)
                (by
                  intro x y hxy
                  simpa using hxy)
                (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv
        | inr b => exact False.elim hab
    | inr a =>
        cases b with
        | inl b =>
            change a = r at hab
            subst a
            by_cases hbx : b = x
            · subst b
              refine ⟨[], ?_, by simp⟩
              have hp : IsPath (graftKept L R)
                  [Sum.inr r, Sum.inl x] :=
                isPath_cons_new (D := graftKept L R) hrx
                  (isPath_singleton (graftKept L R) (Sum.inl x)) (by simp)
              simpa using hp
            · rcases L.root_segment hbx with ⟨inner, hpath, hinner⟩
              refine ⟨Sum.inl x :: inner.map (Sum.inl : V → V ⊕ W), ?_, ?_⟩
              · have hp := isPath_map (H := L.forest.kept)
                  (D := graftKept L R) (Sum.inl : V → V ⊕ W)
                  (by
                    intro x y hxy
                    simpa using hxy)
                  (by
                    intro x y hxy
                    exact hxy) hpath
                have hp' : IsPath (graftKept L R)
                    (Sum.inl x ::
                      (inner.map (Sum.inl : V → V ⊕ W) ++ [Sum.inl b])) := by
                  simpa only [List.map_cons, List.map_append, List.map_nil] using hp
                have hnot : Sum.inr r ∉
                    Sum.inl x ::
                      (inner.map (Sum.inl : V → V ⊕ W) ++ [Sum.inl b]) := by
                  simp
                exact isPath_cons_new (D := graftKept L R) hrx hp' hnot
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht
                · exact ⟨rfl, L.root_above hbx⟩
                · rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
                  exact ⟨rfl, (hinner v hv).2⟩
        | inr b =>
            rcases R.forest.segment hab with ⟨inner, hpath, hinner⟩
            refine ⟨inner.map (Sum.inr : W → V ⊕ W), ?_, ?_⟩
            · have hp := isPath_map (H := R.forest.kept)
                (D := graftKept L R) (Sum.inr : W → V ⊕ W)
                (by
                  intro x y hxy
                  simpa using hxy)
                (by
                  intro x y hxy
                  exact hxy) hpath
              simpa only [List.map_cons, List.map_append, List.map_nil] using hp
            · intro t ht
              rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
              exact hinner v hv

/-- The grafted forest is rooted at the original right-hand root. -/
def rootedNormalForestGraft [Fintype V] {D : Digraph (V ⊕ W)} {x : V} {r : W}
    (L : RootedNormalForest (sumLeft D) x)
    (R : RootedNormalForest (sumRight D) r)
    (hback : ∀ {a : V} {b : W},
      D.arc (Sum.inl a) (Sum.inr b) → b = r)
    (hrx : D.arc (Sum.inr r) (Sum.inl x)) :
    RootedNormalForest D (Sum.inr r) where
  forest := graftNormalForest L R hback hrx
  root_above := by
    intro b hb
    cases b with
    | inl b =>
        change r = r
        rfl
    | inr b =>
        change R.forest.above r b
        apply R.root_above
        intro hbr
        apply hb
        exact congrArg (Sum.inr : W → V ⊕ W) hbr

/-- Existence form of rooted excursion grafting. -/
theorem rootedNormalForest_graft [Fintype V] {D : Digraph (V ⊕ W)}
    {x : V} {r : W}
    (hback : ∀ {a : V} {b : W},
      D.arc (Sum.inl a) (Sum.inr b) → b = r)
    (hrx : D.arc (Sum.inr r) (Sum.inl x))
    (hL : Nonempty (RootedNormalForest (sumLeft D) x))
    (hR : Nonempty (RootedNormalForest (sumRight D) r)) :
    Nonempty (RootedNormalForest D (Sum.inr r)) := by
  rcases hL with ⟨L⟩
  rcases hR with ⟨R⟩
  exact ⟨rootedNormalForestGraft L R hback hrx⟩

end LinialBerge.DFS
