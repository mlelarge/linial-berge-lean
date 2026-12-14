module

public import LinialBergeBranches.DFS.Step0009
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.DFS

universe u

variable {V : Type u}

/-- Cardinality decomposition of a finite vertex type into a set and its
complement. -/
theorem card_subtype_add_card_compl [Fintype V] (s : Set V)
    [Fintype s] [Fintype {x : V // x ∉ s}] :
    Fintype.card s + Fintype.card {x : V // x ∉ s} = Fintype.card V := by
  have h := Fintype.card_congr (setSumEquiv s)
  simpa only [Fintype.card_sum] using h

/-- A subtype is strictly smaller than the ambient finite type when some
ambient vertex lies outside it. -/
theorem card_subtype_lt_card_of_not_mem [Fintype V] (s : Set V)
    [Fintype s] [Fintype {x : V // x ∉ s}] {a : V} (ha : a ∉ s) :
    Fintype.card s < Fintype.card V := by
  have hcard := card_subtype_add_card_compl s
  have hpos : 0 < Fintype.card {x : V // x ∉ s} :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
  omega

/-- The complementary subtype is strictly smaller when the original subtype
has at least one vertex. -/
theorem card_complSubtype_lt_card_of_mem [Fintype V] (s : Set V)
    [Fintype s] [Fintype {x : V // x ∉ s}] {a : V} (ha : a ∈ s) :
    Fintype.card {x : V // x ∉ s} < Fintype.card V := by
  have hcard := card_subtype_add_card_compl s
  have hpos : 0 < Fintype.card s :=
    Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
  omega

/-- An excursion omits its root, so its induced subproblem has strictly smaller
cardinality. -/
theorem card_excursionBlock_lt [Fintype V] (D : Digraph V) {r x : V}
    [Fintype (excursionBlock D r x)]
    [Fintype {z : V // z ∉ excursionBlock D r x}]
    (hrx : D.arc r x) :
    Fintype.card (excursionBlock D r x) < Fintype.card V := by
  apply card_subtype_lt_card_of_not_mem (excursionBlock D r x)
  exact root_not_mem_excursionBlock D hrx

/-- The complement of an excursion omits its first discovered vertex `x`, so
it too is a strictly smaller induced subproblem. -/
theorem card_excursionComplement_lt [Fintype V] (D : Digraph V) {r x : V}
    [Fintype (excursionBlock D r x)]
    [Fintype {z : V // z ∉ excursionBlock D r x}]
    (_hrx : D.arc r x) :
    Fintype.card {z : V // z ∉ excursionBlock D r x} < Fintype.card V := by
  apply card_complSubtype_lt_card_of_mem (excursionBlock D r x) (a := x)
  exact AvoidReachable.refl

/-- One decreasing-cardinality step of the rooted DFS recursion. The recursive
hypothesis applies to every strictly smaller vertex type in the same universe. -/
theorem rootedNormalForest_recStep [Fintype V] [DecidableEq V]
    (D : Digraph V) (r : V) (hreach : ∀ y, Reachable D r y)
    (hrec : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (E : Digraph W) (q : W),
      Fintype.card W < Fintype.card V →
      (∀ y, Reachable E q y) →
      Nonempty (RootedNormalForest E q)) :
    Nonempty (RootedNormalForest D r) := by
  classical
  by_cases hno : ∀ z, ¬ D.arc r z
  · exact rootedNormalForest_of_no_outgoing D r hreach hno
  · have hex : ∃ x, D.arc r x := by
      by_contra h
      exact hno (fun z hz => h ⟨z, hz⟩)
    rcases hex with ⟨x, hrx⟩
    apply rootedNormalForest_excursion D hrx
    · apply hrec (induced D (excursionBlock D r x))
        ⟨x, AvoidReachable.refl⟩
      · exact card_excursionBlock_lt D hrx
      · exact reachable_on_excursionBlock D r x
    · apply hrec (induced D {z : V | z ∉ excursionBlock D r x})
        ⟨r, root_not_mem_excursionBlock D hrx⟩
      · exact card_excursionComplement_lt D hrx
      · exact reachable_on_excursionComplement D hrx hreach

/-- Bounded form of the rooted construction. Induction on the cardinal upper
bound makes both excursion recursive calls available simultaneously. -/
theorem rootedNormalForest_of_reachable_of_card_le (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) (r : V),
      Fintype.card V ≤ n →
      (∀ y, Reachable D r y) →
      Nonempty (RootedNormalForest D r) := by
  induction n with
  | zero =>
      intro V _ _ D r hcard _
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
  | succ n ih =>
      intro V _ _ D r hcard hreach
      apply rootedNormalForest_recStep D r hreach
      intro W _ _ E q hlt hqreach
      exact ih E q (by omega) hqreach

/-- Every finite digraph in which all vertices are reachable from a prescribed
root admits a normal forest rooted at that vertex. -/
theorem rootedNormalForest_of_reachable [Fintype V] [DecidableEq V]
    (D : Digraph V) (r : V) (hreach : ∀ y, Reachable D r y) :
    Nonempty (RootedNormalForest D r) :=
  rootedNormalForest_of_reachable_of_card_le
    (Fintype.card V) D r (Nat.le_refl _) hreach

end LinialBerge.DFS
