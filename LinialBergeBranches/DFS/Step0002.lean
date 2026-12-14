module

public import LinialBergeBranches.DFS.Step0001
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- Reachability by a finite directed walk, including the empty walk. -/
def Reachable (D : Digraph V) (a b : V) : Prop :=
  Relation.ReflTransGen D.arc a b

namespace Reachable

theorem refl (D : Digraph V) (a : V) : Reachable D a a :=
  Relation.ReflTransGen.refl

theorem tail {D : Digraph V} {a b c : V}
    (h : Reachable D a b) (hbc : D.arc b c) : Reachable D a c :=
  Relation.ReflTransGen.tail h hbc

theorem single {D : Digraph V} {a b : V} (hab : D.arc a b) :
    Reachable D a b :=
  (Reachable.refl D a).tail hab

theorem trans {D : Digraph V} {a b c : V}
    (hab : Reachable D a b) (hbc : Reachable D b c) : Reachable D a c :=
  Relation.ReflTransGen.trans hab hbc

end Reachable

/-- Reachability in which every vertex after the starting vertex avoids `r`.
This describes one DFS excursion after deleting its root `r`. -/
def AvoidReachable (D : Digraph V) (r a b : V) : Prop :=
  Relation.ReflTransGen (fun x y => D.arc x y ∧ y ≠ r) a b

namespace AvoidReachable

theorem refl {D : Digraph V} {r a : V} : AvoidReachable D r a a :=
  Relation.ReflTransGen.refl

theorem tail {D : Digraph V} {r a b c : V}
    (h : AvoidReachable D r a b) (hbc : D.arc b c) (hc : c ≠ r) :
    AvoidReachable D r a c :=
  Relation.ReflTransGen.tail h ⟨hbc, hc⟩

theorem target_ne {D : Digraph V} {r a b : V}
    (h : AvoidReachable D r a b) (ha : a ≠ r) : b ≠ r := by
  cases h with
  | refl => exact ha
  | tail _ hstep => exact hstep.2

theorem toReachable {D : Digraph V} {r a b : V}
    (h : AvoidReachable D r a b) : Reachable D a b := by
  induction h with
  | refl => exact Reachable.refl D a
  | tail _ hstep ih => exact ih.tail hstep.1

end AvoidReachable

/-- The block reached from `x` without returning to the prescribed root `r`.
If `r → x` is an arc, arcs can leave this block only by returning to `r`. -/
def excursionBlock (D : Digraph V) (r x : V) : Set V :=
  {y | AvoidReachable D r x y}

/-- The full reachable block of a vertex, used for the outer forest
decomposition on disconnected graphs. -/
def reachableBlock (D : Digraph V) (r : V) : Set V :=
  {y | Reachable D r y}

theorem reachableBlock_spec (D : Digraph V) (r : V) :
    r ∈ reachableBlock D r ∧
      ∀ {a b : V}, a ∈ reachableBlock D r → D.arc a b →
        b ∈ reachableBlock D r := by
  refine ⟨Reachable.refl D r, ?_⟩
  intro a b ha hab
  exact Reachable.tail ha hab

/-- Basic specification of the residual reachable block used in recursive DFS.
Its vertices avoid `r`, are reachable from `r` in the original digraph, and no
arc leaves the block except an arc back to `r`. -/
theorem excursionBlock_spec (D : Digraph V) {r x : V} (hrx : D.arc r x) :
    x ≠ r ∧
    x ∈ excursionBlock D r x ∧
    (∀ y ∈ excursionBlock D r x, y ≠ r ∧ Reachable D r y) ∧
    (∀ {a b : V}, a ∈ excursionBlock D r x → D.arc a b →
      b = r ∨ b ∈ excursionBlock D r x) := by
  have hx : x ≠ r := by
    intro h
    subst x
    exact D.loopless r hrx
  refine ⟨hx, AvoidReachable.refl, ?_, ?_⟩
  · intro y hy
    have hy' : AvoidReachable D r x y := hy
    refine ⟨hy'.target_ne hx, ?_⟩
    exact (Reachable.single hrx).trans hy'.toReachable
  · intro a b ha hab
    by_cases hb : b = r
    · exact Or.inl hb
    · exact Or.inr (AvoidReachable.tail ha hab hb)

theorem excursionBlock_finite [Finite V] (D : Digraph V) (r x : V) :
    (excursionBlock D r x).Finite :=
  Set.toFinite _

end LinialBerge.DFS
