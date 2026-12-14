module

public import LinialBergeSteps.Step0017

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
  classical
  let D : LinialBerge.Digraph V := ⟨arc, loopless⟩
  obtain ⟨P, C, h⟩ := LinialBerge.linialBerge D k hk
  exact ⟨P.paths, C.classes, P.path_spec, P.cover, C.stable_classes, C.disjoint_classes, h⟩

end LinialBergeRegistry
