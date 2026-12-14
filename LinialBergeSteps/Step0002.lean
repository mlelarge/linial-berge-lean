module

public import LinialBergeSteps.Step0001

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The set of vertices occurring in some class of a partial coloring. -/
def PartialColoring.vertices {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) : Finset V :=
  Finset.univ.biUnion C.classes

@[simp] lemma PartialColoring.mem_vertices {D : Digraph V} {k : ℕ}
    {C : PartialColoring D k} {v : V} :
    v ∈ C.vertices ↔ ∃ i, v ∈ C.classes i := by
  classical
  simp [PartialColoring.vertices]

/-- Pairwise disjointness makes the coloring size the cardinality of its union. -/
lemma PartialColoring.card_vertices {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    C.vertices.card = C.size := by
  classical
  unfold PartialColoring.vertices PartialColoring.size
  apply Finset.card_biUnion
  intro i _ j _ hij
  exact C.disjoint_classes i j hij

/-- A partial coloring colors at most all the vertices. -/
lemma PartialColoring.size_le_card {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    C.size ≤ Fintype.card V := by
  calc
    C.size = C.vertices.card := C.card_vertices.symm
    _ ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-- Restrict a partial coloring to a spanning subgraph. Stability is preserved
because the subgraph has fewer arcs. -/
def PartialColoring.toSubgraph {H D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (hHD : ArcIncluded H D) :
    PartialColoring H k where
  classes := C.classes
  stable_classes := by
    intro i u hu v hv huv
    exact C.stable_classes i u hu v hv (hHD u v huv)
  disjoint_classes := C.disjoint_classes

@[simp] lemma PartialColoring.size_toSubgraph {H D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (hHD : ArcIncluded H D) :
    (C.toSubgraph hHD).size = C.size := by
  rfl

/-- The finite search space of attainable coloring sizes. -/
noncomputable def attainableColoringSizes (D : Digraph V) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).filter fun n =>
    ∃ C : PartialColoring D k, C.size = n

lemma zero_mem_attainableColoringSizes (D : Digraph V) (k : ℕ) :
    0 ∈ attainableColoringSizes D k := by
  classical
  rw [attainableColoringSizes, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  refine ⟨emptyPartialColoring D k, ?_⟩
  simp [PartialColoring.size, emptyPartialColoring]

lemma attainableColoringSizes_nonempty (D : Digraph V) (k : ℕ) :
    (attainableColoringSizes D k).Nonempty := by
  exact ⟨0, zero_mem_attainableColoringSizes D k⟩

/-- The largest size of a partial coloring by `k` classes. -/
noncomputable def maxColoringSize (D : Digraph V) (k : ℕ) : ℕ :=
  (attainableColoringSizes D k).max' (attainableColoringSizes_nonempty D k)

/-- The maximum coloring size is attained. -/
lemma maxColoringSize_attained (D : Digraph V) (k : ℕ) :
    ∃ C : PartialColoring D k, C.size = maxColoringSize D k := by
  classical
  have hmem : maxColoringSize D k ∈ attainableColoringSizes D k := by
    unfold maxColoringSize
    exact Finset.max'_mem _ _
  rw [attainableColoringSizes, Finset.mem_filter] at hmem
  exact hmem.2

/-- Every partial coloring is bounded by the maximum coloring size. -/
lemma partialColoringSize_le_max (D : Digraph V) (k : ℕ)
    (C : PartialColoring D k) :
    C.size ≤ maxColoringSize D k := by
  classical
  have hmem : C.size ∈ attainableColoringSizes D k := by
    rw [attainableColoringSizes, Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le C.size_le_card), ⟨C, rfl⟩⟩
  unfold maxColoringSize
  exact Finset.le_max' _ _ hmem

lemma maxColoringSize_le_card (D : Digraph V) (k : ℕ) :
    maxColoringSize D k ≤ Fintype.card V := by
  rcases maxColoringSize_attained D k with ⟨C, hC⟩
  calc
    maxColoringSize D k = C.size := hC.symm
    _ ≤ Fintype.card V := C.size_le_card

/-- A chosen partial coloring attaining `maxColoringSize`. -/
noncomputable def optimalPartialColoring (D : Digraph V) (k : ℕ) :
    PartialColoring D k :=
  Classical.choose (maxColoringSize_attained D k)

@[simp] lemma optimalPartialColoring_size (D : Digraph V) (k : ℕ) :
    (optimalPartialColoring D k).size = maxColoringSize D k := by
  unfold optimalPartialColoring
  exact Classical.choose_spec (maxColoringSize_attained D k)

/-- Adding arcs cannot increase the maximum partial-coloring size. -/
theorem maxColoringSize_le_of_arcIncluded {H D : Digraph V}
    (hHD : ArcIncluded H D) (k : ℕ) :
    maxColoringSize D k ≤ maxColoringSize H k := by
  calc
    maxColoringSize D k = (optimalPartialColoring D k).size :=
      (optimalPartialColoring_size D k).symm
    _ = ((optimalPartialColoring D k).toSubgraph hHD).size := by
      rfl
    _ ≤ maxColoringSize H k := partialColoringSize_le_max H k _

end FiniteVertices

end LinialBerge
