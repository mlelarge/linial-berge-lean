module

public import LinialBergeBranches.DFS.Step0006
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u v

variable {V : Type u} {W : Type v}

/-- A normal forest with a prescribed root which is a strict ancestor of every
other vertex. The `segment` field then supplies a directed simple path from the
root to every other vertex. -/
structure RootedNormalForest {V : Type u} (D : Digraph V) (r : V) where
  forest : NormalForest D
  root_above : ∀ {b : V}, b ≠ r → forest.above r b

namespace RootedNormalForest

variable {D : Digraph V} {r : V}

theorem rank_lt_root (F : RootedNormalForest D r) {b : V} (hb : b ≠ r) :
    F.forest.rank b < F.forest.rank r :=
  F.forest.above_decreases (F.root_above hb)

/-- Nothing is a strict ancestor of the root of a rooted normal forest. -/
theorem not_above_root (F : RootedNormalForest D r) (a : V) :
    ¬ F.forest.above a r := by
  intro har
  by_cases ha : a = r
  · subst a
    exact Nat.lt_irrefl _ (F.forest.above_decreases har)
  · have hra : F.forest.above r a := F.root_above ha
    have h₁ := F.forest.above_decreases har
    have h₂ := F.forest.above_decreases hra
    omega

/-- The root-to-vertex paths required by the recursive grafting construction. -/
theorem root_segment (F : RootedNormalForest D r) {b : V} (hb : b ≠ r) :
    ∃ inner : List V,
      IsPath F.forest.kept (r :: (inner ++ [b])) ∧
        ∀ t ∈ inner, F.forest.above r t ∧ F.forest.above t b :=
  F.forest.segment (F.root_above hb)

end RootedNormalForest

/-- A one-vertex reachable component, and more generally any subsingleton vertex
type, has a rooted normal forest. -/
def rootedNormalForestOfSubsingleton [Subsingleton V] (D : Digraph V) (r : V) :
    RootedNormalForest D r where
  forest := arcFreeNormalForest D (by
    intro a b hab
    have h : a = b := Subsingleton.elim a b
    subst b
    exact D.loopless a hab)
  root_above := by
    intro b hb
    exact (hb (Subsingleton.elim b r)).elim

/-- Transport a rooted normal forest along an equivalence of vertex types. -/
def rootedNormalForestComap {D : Digraph V} {r : V}
    (F : RootedNormalForest D r) (e : W ≃ V) :
    RootedNormalForest (digraphComap e D) (e.symm r) where
  forest := normalForestComap F.forest e
  root_above := by
    intro b hb
    change F.forest.above (e (e.symm r)) (e b)
    rw [Equiv.apply_symm_apply]
    apply F.root_above
    intro hbr
    apply hb
    calc
      b = e.symm (e b) := (e.symm_apply_apply b).symm
      _ = e.symm r := congrArg e.symm hbr

/-- Transport a rooted normal forest back along an equivalence. -/
def rootedNormalForestOfComap {D : Digraph V} (e : W ≃ V) {r : W}
    (F : RootedNormalForest (digraphComap e D) r) :
    RootedNormalForest D (e r) where
  forest := normalForestOfComap e F.forest
  root_above := by
    intro b hb
    change F.forest.above (e.symm (e r)) (e.symm b)
    rw [Equiv.symm_apply_apply]
    apply F.root_above
    intro hbr
    apply hb
    calc
      b = e (e.symm b) := (e.apply_symm_apply b).symm
      _ = e r := congrArg e hbr

/-- Reachability transports along an arc-preserving map. -/
theorem Reachable.map {H : Digraph W} {D : Digraph V} (f : W → V)
    (harcs : ∀ {a b}, H.arc a b → D.arc (f a) (f b))
    {a b : W} (h : Reachable H a b) :
    Reachable D (f a) (f b) := by
  induction h with
  | refl => exact Reachable.refl _ _
  | @tail y z hyz hstep ih =>
      exact Reachable.tail ih (harcs hstep)

/-- Reachability in an induced subdigraph restricts to reachability in any
larger induced subdigraph, without changing the visited vertices. -/
theorem reachable_induced_mono {D : Digraph V} {s t : Set V}
    (hst : ∀ a, a ∈ s → a ∈ t) {a b : s}
    (h : Reachable (induced D s) a b) :
    Reachable (induced D t) ⟨a.1, hst a.1 a.2⟩ ⟨b.1, hst b.1 b.2⟩ := by
  let f : s → t := fun z => ⟨z.1, hst z.1 z.2⟩
  change Reachable (induced D t) (f a) (f b)
  exact Reachable.map f (fun hxy => hxy) h

/-- Every vertex of the excursion block is reached from `x` inside the induced
subdigraph on that block. Thus the first recursive call has the required rooted
reachability hypothesis. -/
theorem reachable_excursionBlock (D : Digraph V) (r x : V) :
    ∀ {y : V} (hy : AvoidReachable D r x y),
      Reachable (induced D (excursionBlock D r x))
        ⟨x, AvoidReachable.refl⟩ ⟨y, hy⟩ := by
  intro y hy
  induction hy with
  | refl =>
      exact Reachable.refl _ _
  | @tail a b hya hab ih =>
      exact Reachable.tail ih hab.1

/-- Subtype-valued form of reachability within an excursion block. -/
theorem reachable_on_excursionBlock (D : Digraph V) (r x : V) :
    ∀ y : excursionBlock D r x,
      Reachable (induced D (excursionBlock D r x))
        ⟨x, AvoidReachable.refl⟩ y := by
  intro y
  simpa using reachable_excursionBlock D r x y.2

/-- The deleted root never belongs to its excursion block. -/
theorem root_not_mem_excursionBlock (D : Digraph V) {r x : V}
    (hrx : D.arc r x) : r ∉ excursionBlock D r x := by
  intro hr
  have hx : x ≠ r := (excursionBlock_spec D hrx).1
  exact (AvoidReachable.target_ne hr hx) rfl

/-- After removing an excursion block, every vertex of the complement that was
reachable from `r` remains reachable from `r` in the induced complement. The
path either is trivial or enters the residual set directly from `r` and then
stays outside the completed excursion. -/
theorem reachable_root_to_excursionComplement (D : Digraph V) {r x y : V}
    (hrx : D.arc r x) (hry : Reachable D r y)
    (hy : y ∉ excursionBlock D r x) :
    Reachable (induced D {z : V | z ∉ excursionBlock D r x})
      ⟨r, root_not_mem_excursionBlock D hrx⟩ ⟨y, hy⟩ := by
  by_cases hyr : y = r
  · subst y
    exact Reachable.refl _ _
  · have hyres : y ∈ residual D r x := ⟨hyr, hy⟩
    rcases reachable_root_to_residual D hrx hry hyres with ⟨a, hra, hay⟩
    have hsub : ∀ z, z ∈ residual D r x →
        z ∈ {z : V | z ∉ excursionBlock D r x} := by
      intro z hz
      exact hz.2
    have hstart :
        Reachable (induced D {z : V | z ∉ excursionBlock D r x})
          ⟨r, root_not_mem_excursionBlock D hrx⟩ ⟨a.1, a.2.2⟩ :=
      Reachable.single hra
    have hrest := reachable_induced_mono hsub hay
    exact hstart.trans hrest

/-- If all vertices are reachable from `r`, the complement of an excursion block
satisfies the rooted reachability hypothesis for the second recursive call. -/
theorem reachable_on_excursionComplement (D : Digraph V) {r x : V}
    (hrx : D.arc r x) (hreach : ∀ y, Reachable D r y) :
    ∀ y : {z : V | z ∉ excursionBlock D r x},
      Reachable (induced D {z : V | z ∉ excursionBlock D r x})
        ⟨r, root_not_mem_excursionBlock D hrx⟩ y := by
  intro y
  simpa using
    reachable_root_to_excursionComplement D hrx (hreach y.1) y.2

end LinialBerge.DFS
