module

public import LinialBerge.Target

@[expose] public section

namespace LinialBerge

universe u

/-- Properties of a directed DFS forest used in the stable-cut argument.
`above a b` means that `a` is a strict ancestor of `b`. The rank can be the
finish number. The interior list may be empty when `b` is a child of `a`. -/
structure NormalForest {V : Type u} (D : Digraph V) where
  kept : Digraph V
  included : ArcIncluded kept D
  rank : V → ℕ
  arc_decreases : ∀ {a b}, kept.arc a b → rank b < rank a
  above : V → V → Prop
  above_decreases : ∀ {a b}, above a b → rank b < rank a
  above_trans : ∀ {a b c}, above a b → above b c → above a c
  ancestors_comparable : ∀ {a b c}, above a c → above b c →
    a = b ∨ above a b ∨ above b a
  omitted : ∀ {a b}, D.arc a b → ¬ kept.arc a b → above b a
  segment : ∀ {a b}, above a b → ∃ inner : List V,
    IsPath kept (a :: (inner ++ [b])) ∧
      ∀ t ∈ inner, above a t ∧ above t b

/-- Every finite loopless digraph admits a ranked spanning subdigraph and
forest satisfying the properties needed by the main argument. -/
def DFSConjecture : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V), Nonempty (NormalForest D)

/-- Integral duality for a bounded, nonnegative, square assignment matrix.
The cover bounds every permutation weight. The supplied tight permutation
attains the sum of its labels, hence is optimal. -/
def AssignmentDuality : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ) (w : V → V → ℤ),
    (∀ i j, 0 ≤ w i j ∧ w i j ≤ (k : ℤ)) →
    ∃ (σ : Equiv.Perm V) (a b : V → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ (k : ℤ)) ∧
      (∀ i j, w i j ≤ a i + b j) ∧
      (∀ i, a i + b (σ i) = w i (σ i))

end LinialBerge
