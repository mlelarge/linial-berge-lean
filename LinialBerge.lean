module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace LinialBerge

universe u

/-- A loopless digraph on `V`. Opposite arcs are allowed. Finiteness is supplied
by a `Fintype V` instance where finite enumerations are needed. -/
structure Digraph (V : Type u) where
  arc : V → V → Prop
  loopless : ∀ v, ¬ arc v v

variable {V : Type u}

/-- Spanning inclusion of digraphs on the same vertex type. -/
def ArcIncluded (H D : Digraph V) : Prop :=
  ∀ u v, H.arc u v → D.arc u v

/-- A directed path is a nonempty, repetition-free list whose consecutive
vertices are joined by arcs. -/
def IsPath (D : Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ List.IsChain D.arc p

/-- A finite path partition. The unique-path condition, together with nodupness
of each path, says that every vertex occurs exactly once. -/
structure PathPartition (D : Digraph V) where
  paths : Finset (List V)
  path_spec : ∀ p ∈ paths, IsPath D p
  cover : ∀ v, ∃! p, p ∈ paths ∧ v ∈ p

/-- The `k`-norm of a path partition. In particular, a singleton path
contributes `min k 1`, hence one when `k` is positive. -/
def PathPartition.norm {D : Digraph V} (P : PathPartition D) (k : ℕ) : ℕ :=
  P.paths.sum fun p => min k p.length

lemma isPath_singleton (D : Digraph V) (v : V) : IsPath D [v] := by
  simp [IsPath]

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- The partition into singleton paths, also valid when `V` is empty. -/
def singletonPartition (D : Digraph V) : PathPartition D where
  paths := Finset.univ.image fun v => [v]
  path_spec := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact isPath_singleton D v
  cover := by
    intro v
    refine ⟨[v], ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, by simp⟩
    · intro q hq
      rcases Finset.mem_image.mp hq.1 with ⟨w, _, rfl⟩
      have hvw : v = w := by simpa using hq.2
      cases hvw
      rfl

end FiniteVertices

/-- Stability in a digraph: no arc has both endpoints in the set. Since the
endpoint quantifiers range over all ordered pairs, arcs in either direction
are excluded. -/
def Stable (D : Digraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ¬ D.arc u v

/-- A partial coloring by `k` pairwise disjoint stable classes. -/
structure PartialColoring (D : Digraph V) (k : ℕ) where
  classes : Fin k → Finset V
  stable_classes : ∀ i, Stable D (classes i)
  disjoint_classes : ∀ i j, i ≠ j → Disjoint (classes i) (classes j)

/-- The number of colored vertices, counted by class. -/
def PartialColoring.size {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) : ℕ :=
  ∑ i, (C.classes i).card

/-- The all-empty partial coloring. -/
def emptyPartialColoring (D : Digraph V) (k : ℕ) : PartialColoring D k where
  classes := fun _ => ∅
  stable_classes := by
    intro i
    simp [Stable]
  disjoint_classes := by
    intro i j _
    simp

/-- Transport a path partition along spanning arc inclusion. The underlying
finite set of vertex lists is unchanged. -/
def PathPartition.lift {H D : Digraph V} (P : PathPartition H)
    (h : ArcIncluded H D) : PathPartition D where
  paths := P.paths
  path_spec := by
    intro p hp
    rcases P.path_spec p hp with ⟨hne, hnodup, hchain⟩
    refine ⟨hne, hnodup, ?_⟩
    refine List.IsChain.imp ?_ hchain
    intro u v huv
    exact h u v huv
  cover := P.cover

@[simp] theorem lift_norm_eq {H D : Digraph V} (P : PathPartition H)
    (h : ArcIncluded H D) (k : ℕ) :
    (P.lift h).norm k = P.norm k := by
  rfl

end LinialBerge
