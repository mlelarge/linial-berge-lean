import LinialBerge

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- The norm of a path partition is attained at some natural number. -/
lemma exists_pathPartition_norm (D : Digraph V) (k : ℕ) :
    ∃ n : ℕ, ∃ P : PathPartition D, P.norm k = n := by
  exact ⟨(singletonPartition D).norm k, singletonPartition D, rfl⟩

/-- The minimum norm of a path partition of `D`.  The singleton partition
ensures that the defining search is nonempty, including when `V` is empty. -/
noncomputable def minPathNorm (D : Digraph V) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_pathPartition_norm D k)

/-- The minimum path-partition norm is attained. -/
lemma minPathNorm_attained (D : Digraph V) (k : ℕ) :
    ∃ P : PathPartition D, P.norm k = minPathNorm D k := by
  classical
  unfold minPathNorm
  exact Nat.find_spec (exists_pathPartition_norm D k)

/-- A chosen path partition attaining `minPathNorm`. -/
noncomputable def optimalPathPartition (D : Digraph V) (k : ℕ) : PathPartition D :=
  Classical.choose (minPathNorm_attained D k)

@[simp] lemma optimalPathPartition_norm (D : Digraph V) (k : ℕ) :
    (optimalPathPartition D k).norm k = minPathNorm D k := by
  unfold optimalPathPartition
  exact Classical.choose_spec (minPathNorm_attained D k)

/-- Every path-partition norm bounds the minimum from above. -/
lemma minPathNorm_le (D : Digraph V) (k : ℕ) (P : PathPartition D) :
    minPathNorm D k ≤ P.norm k := by
  classical
  unfold minPathNorm
  apply le_of_not_gt
  intro hlt
  exact (Nat.find_min (exists_pathPartition_norm D k) hlt) ⟨P, rfl⟩

/-- Transporting a partition along arc inclusion gives the corresponding
comparison with an arbitrary partition of the spanning subgraph. -/
lemma minPathNorm_le_lift {H D : Digraph V} (hHD : ArcIncluded H D)
    (k : ℕ) (P : PathPartition H) :
    minPathNorm D k ≤ P.norm k := by
  calc
    minPathNorm D k ≤ (P.lift hHD).norm k := minPathNorm_le D k _
    _ = P.norm k := lift_norm_eq P hHD k

/-- Adding arcs cannot increase the minimum path-partition norm. -/
theorem minPathNorm_le_of_arcIncluded {H D : Digraph V}
    (hHD : ArcIncluded H D) (k : ℕ) :
    minPathNorm D k ≤ minPathNorm H k := by
  calc
    minPathNorm D k ≤ (optimalPathPartition H k).norm k :=
      minPathNorm_le_lift hHD k (optimalPathPartition H k)
    _ = minPathNorm H k := optimalPathPartition_norm H k

/-- For positive `k`, the singleton partition has exactly `|V|` as its norm. -/
lemma singletonPartition_norm (D : Digraph V) {k : ℕ} (hk : 0 < k) :
    (singletonPartition D).norm k = Fintype.card V := by
  classical
  have hk1 : 1 ≤ k := hk
  change ((Finset.univ.image fun v : V => [v]).sum fun p => min k p.length) =
    Fintype.card V
  have hinj : ∀ x ∈ (Finset.univ : Finset V), ∀ y ∈ (Finset.univ : Finset V),
      [x] = [y] → x = y := by
    intro x _ y _ hxy
    simpa using hxy
  rw [Finset.sum_image hinj]
  simp [min_eq_right hk1]

/-- Consequently all minimum norms lie in the range `0, …, |V|` for positive
`k`. -/
lemma minPathNorm_le_card (D : Digraph V) {k : ℕ} (hk : 0 < k) :
    minPathNorm D k ≤ Fintype.card V := by
  calc
    minPathNorm D k ≤ (singletonPartition D).norm k := minPathNorm_le D k _
    _ = Fintype.card V := singletonPartition_norm D hk

end FiniteVertices

end LinialBerge

-- Handoff: minimum path norms are attained, bounded by `|V|` for positive `k`,
-- and monotone under adding arcs.  Next: develop the union/cardinality facts
-- for partial colorings and define an attained, finitely bounded maximum
-- coloring size, with its monotonicity under arc inclusion.

#print axioms LinialBerge.minPathNorm_le_of_arcIncluded
