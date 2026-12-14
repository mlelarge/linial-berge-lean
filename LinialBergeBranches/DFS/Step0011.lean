module

public import LinialBergeBranches.DFS.Step0010
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge

universe u

namespace DFS

variable {V : Type u}

/-- Reachability from a vertex restricts to the induced digraph on its full
reachable block. -/
theorem reachable_in_reachableBlock (D : Digraph V) (r : V) :
    ∀ {y : V} (hy : Reachable D r y),
      Reachable (induced D (reachableBlock D r))
        ⟨r, Reachable.refl D r⟩ ⟨y, hy⟩ := by
  intro y hy
  induction hy with
  | refl =>
      exact Reachable.refl _ _
  | @tail a b hra hab ih =>
      exact Reachable.tail ih hab

/-- Subtype-valued form of rooted reachability in a full reachable block. -/
theorem reachable_on_reachableBlock (D : Digraph V) (r : V) :
    ∀ y : reachableBlock D r,
      Reachable (induced D (reachableBlock D r))
        ⟨r, Reachable.refl D r⟩ y := by
  intro y
  simpa using reachable_in_reachableBlock D r y.2

/-- Bounded form of the unrooted DFS construction. A reachable block is handled
by the rooted construction, while its strictly smaller complement is handled by
the induction hypothesis. -/
theorem normalForest_of_card_le (n : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V),
      Fintype.card V ≤ n → Nonempty (NormalForest D) := by
  induction n with
  | zero =>
      intro V _ _ D hcard
      by_cases hV : Nonempty V
      · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV
        omega
      · letI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
        exact normalForest_of_isEmpty D
  | succ n ih =>
      intro V _ _ D hcard
      classical
      by_cases hV : Nonempty V
      · let r : V := Classical.choice hV
        have hBlock : Nonempty (NormalForest
            (induced D (reachableBlock D r))) := by
          rcases rootedNormalForest_of_reachable
              (induced D (reachableBlock D r))
              ⟨r, Reachable.refl D r⟩
              (reachable_on_reachableBlock D r) with ⟨F⟩
          exact ⟨F.forest⟩
        have hcardCompl :
            Fintype.card ↥({y : V | y ∉ reachableBlock D r} : Set V) <
              Fintype.card V := by
          apply card_complSubtype_lt_card_of_mem
            (reachableBlock D r) (a := r)
          exact Reachable.refl D r
        have hCompl : Nonempty (NormalForest
            (induced D {y : V | y ∉ reachableBlock D r})) :=
          ih (induced D {y : V | y ∉ reachableBlock D r}) (by omega)
        exact normalForest_reachableBlock D r hBlock hCompl
      · letI : IsEmpty V := ⟨fun v => hV ⟨v⟩⟩
        exact normalForest_of_isEmpty D

end DFS

/-- Every finite loopless digraph admits a normal DFS forest. -/
theorem dfsNormalForest : DFSConjecture.{u} := by
  intro V _ _ D
  exact DFS.normalForest_of_card_le (Fintype.card V) D (Nat.le_refl _)

end LinialBerge
