module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Chain

/-!
# The numerical Linial–Berge path partition inequality

A path has at least one vertex, visits each of its vertices once, and follows
the arcs in their given direction. The partition covers every vertex once.
A color class may be empty, and a vertex may be left uncolored. Disjointness
makes the sum of class sizes equal to the number of colored vertices.

Minimizing the left side over path partitions gives πₖ. Maximizing the right
side over partial colorings gives αₖ. Both extrema are attained in a finite
digraph, so the witness statement is equivalent to πₖ ≤ αₖ.
-/

public section

namespace LinialBergeRegistry

universe u

/-- For every positive integer `k`, a finite loopless digraph admits a path
partition and `k` disjoint stable color classes whose combined size is at
least the sum of the path vertex counts truncated at `k`. -/
theorem pathPartitionDuality {V : Type u} [Fintype V]
    (arc : V → V → Prop) (loopless : ∀ v, ¬ arc v v) (k : ℕ) (hk : 0 < k) :
    ∃ (paths : Finset (List V)) (classes : Fin k → Finset V),
      (∀ p ∈ paths, p ≠ [] ∧ p.Nodup ∧ List.IsChain arc p) ∧
      (∀ v, ∃! p, p ∈ paths ∧ v ∈ p) ∧
      (∀ i, ∀ a ∈ classes i, ∀ b ∈ classes i, ¬ arc a b) ∧
      (∀ i j, i ≠ j → Disjoint (classes i) (classes j)) ∧
      (paths.sum fun p => min k p.length) ≤ ∑ i, (classes i).card := by
  sorry

end LinialBergeRegistry
