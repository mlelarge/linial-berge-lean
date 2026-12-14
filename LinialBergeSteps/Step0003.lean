module

public import LinialBergeSteps.Step0002

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- A colored vertex belongs to exactly one class of a partial coloring. -/
lemma PartialColoring.exists_unique_class {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {v : V} (hv : v ∈ C.vertices) :
    ∃! i : Fin k, v ∈ C.classes i := by
  classical
  rcases PartialColoring.mem_vertices.mp hv with ⟨i, hi⟩
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact (Finset.disjoint_left.mp (C.disjoint_classes j i hji)) hj hi

/-- The canonical class function on the colored-vertex subtype. -/
noncomputable def PartialColoring.classOf {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (v : C.vertices) : Fin k :=
  Classical.choose (C.exists_unique_class v.property)

/-- The canonical class function picks a class containing the vertex. -/
lemma PartialColoring.mem_classes_classOf {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) (v : C.vertices) :
    (v : V) ∈ C.classes (C.classOf v) := by
  classical
  unfold PartialColoring.classOf
  exact (Classical.choose_spec (C.exists_unique_class v.property)).1

/-- The class containing a colored vertex determines its canonical class. -/
lemma PartialColoring.classOf_eq_of_mem {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {v : C.vertices} {i : Fin k}
    (hi : (v : V) ∈ C.classes i) :
    C.classOf v = i := by
  by_contra hne
  exact (Finset.disjoint_left.mp
    (C.disjoint_classes (C.classOf v) i hne))
    (C.mem_classes_classOf v) hi

@[simp] lemma PartialColoring.classOf_eq_iff {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {v : C.vertices} {i : Fin k} :
    C.classOf v = i ↔ (v : V) ∈ C.classes i := by
  constructor
  · intro h
    rw [← h]
    exact C.mem_classes_classOf v
  · intro h
    exact C.classOf_eq_of_mem h

/-- The canonical class function is proper: adjacent colored vertices receive
different classes. -/
lemma PartialColoring.classOf_ne_of_arc {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) {u v : C.vertices}
    (huv : D.arc (u : V) (v : V)) :
    C.classOf u ≠ C.classOf v := by
  intro h
  have hv : (v : V) ∈ C.classes (C.classOf u) := by
    rw [h]
    exact C.mem_classes_classOf v
  exact C.stable_classes (C.classOf u) (u : V) (C.mem_classes_classOf u)
    (v : V) hv huv

/-- The digraph induced on a finite set of vertices. -/
def Digraph.induced (D : Digraph V) (s : Finset V) : Digraph s where
  arc u v := D.arc u v
  loopless v := D.loopless v

/-- Inverse construction: the fibers of a proper `Fin k`-coloring form a
partial coloring. -/
def PartialColoring.ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    PartialColoring D k where
  classes i := Finset.univ.filter fun v => f v = i
  stable_classes := by
    intro i u hu v hv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hf u v huv (hu.trans hv.symm)
  disjoint_classes := by
    intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro v hvi hvj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (hvi.symm.trans hvj)

@[simp] lemma PartialColoring.mem_classes_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v)
    (i : Fin k) (v : V) :
    v ∈ (PartialColoring.ofProper D k f hf).classes i ↔ f v = i := by
  simp [PartialColoring.ofProper]

/-- The fiber classes of a total proper coloring cover every vertex. -/
lemma PartialColoring.vertices_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    (PartialColoring.ofProper D k f hf).vertices = Finset.univ := by
  ext v
  constructor
  · intro _
    exact Finset.mem_univ v
  · intro _
    exact PartialColoring.mem_vertices.mpr ⟨f v, by simp⟩

/-- The partial coloring obtained from a total proper coloring has size
exactly the number of vertices. -/
@[simp] lemma PartialColoring.size_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    (PartialColoring.ofProper D k f hf).size = Fintype.card V := by
  calc
    (PartialColoring.ofProper D k f hf).size =
        (PartialColoring.ofProper D k f hf).vertices.card :=
      (PartialColoring.ofProper D k f hf).card_vertices.symm
    _ = (Finset.univ : Finset V).card := by
      rw [PartialColoring.vertices_ofProper D k f hf]
    _ = Fintype.card V := Finset.card_univ

/-- Rebuild a partial coloring on its colored vertices from the canonical
proper class function. -/
noncomputable def PartialColoring.inducedColoring {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    PartialColoring (D.induced C.vertices) k :=
  PartialColoring.ofProper (D.induced C.vertices) k C.classOf
    (fun _ _ huv => C.classOf_ne_of_arc huv)

/-- Passing to the canonical proper coloring and back preserves coloring size. -/
@[simp] theorem PartialColoring.size_inducedColoring {D : Digraph V} {k : ℕ}
    (C : PartialColoring D k) :
    C.inducedColoring.size = C.size := by
  calc
    C.inducedColoring.size = Fintype.card C.vertices := by
      unfold PartialColoring.inducedColoring
      apply PartialColoring.size_ofProper
    _ = C.vertices.card := Fintype.card_coe C.vertices
    _ = C.size := C.card_vertices

/-- A total proper coloring uses the largest possible number of colored
vertices. -/
theorem maxColoringSize_eq_card_ofProper (D : Digraph V) (k : ℕ)
    (f : V → Fin k) (hf : ∀ u v, D.arc u v → f u ≠ f v) :
    maxColoringSize D k = Fintype.card V := by
  apply le_antisymm (maxColoringSize_le_card D k)
  calc
    Fintype.card V = (PartialColoring.ofProper D k f hf).size :=
      (PartialColoring.size_ofProper D k f hf).symm
    _ ≤ maxColoringSize D k := partialColoringSize_le_max D k _

end FiniteVertices

end LinialBerge
