module

public import LinialBergeSteps.Step0003

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

/-- A partial coloring that colors every vertex extends to a total proper
coloring, compatibly with every original color class. -/
theorem PartialColoring.exists_proper_extension_of_size_eq_card
    {D : Digraph V} {k : ℕ} (C : PartialColoring D k)
    (hC : C.size = Fintype.card V) :
    ∃ f : V → Fin k,
      (∀ u v, D.arc u v → f u ≠ f v) ∧
      (∀ v i, v ∈ C.classes i → f v = i) := by
  have hcard : C.vertices.card = Fintype.card V := by
    calc
      C.vertices.card = C.size := C.card_vertices
      _ = Fintype.card V := hC
  have hvertices : C.vertices = Finset.univ :=
    Finset.eq_univ_of_card C.vertices hcard
  have hmem (v : V) : v ∈ C.vertices := by
    rw [hvertices]
    exact Finset.mem_univ v
  let f : V → Fin k := fun v => C.classOf ⟨v, hmem v⟩
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    change C.classOf ⟨u, hmem u⟩ ≠ C.classOf ⟨v, hmem v⟩
    exact C.classOf_ne_of_arc huv
  · intro v i hvi
    change C.classOf ⟨v, hmem v⟩ = i
    exact C.classOf_eq_of_mem hvi

/-- Total proper `k`-colorability is equivalent to attaining the absolute
upper bound `|V|` for the size of a partial `k`-coloring. -/
theorem maxColoringSize_eq_card_iff (D : Digraph V) (k : ℕ) :
    maxColoringSize D k = Fintype.card V ↔
      ∃ f : V → Fin k, ∀ u v, D.arc u v → f u ≠ f v := by
  constructor
  · intro hmax
    rcases maxColoringSize_attained D k with ⟨C, hC⟩
    have hsize : C.size = Fintype.card V := hC.trans hmax
    rcases C.exists_proper_extension_of_size_eq_card hsize with ⟨f, hf, _⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    exact maxColoringSize_eq_card_ofProper D k f hf

end FiniteVertices

end LinialBerge
