module

public import LinialBergeSteps.Step0015
public import LinialBerge.BranchTargets
public import LinialBergeBranches.DFS.Step0011
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- Along a directed chain whose arcs strictly decrease rank, the rank at the
last vertex is strictly below the rank at the head whenever these vertices
differ. The distinction hypothesis excludes the singleton-chain case. -/
lemma rank_getLast_lt_rank_head_of_isChain
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v : V}, H.arc u v → rank v < rank u) :
    ∀ (p : List V) {u v : V}, List.IsChain H.arc p →
      p.head? = some u → p.getLast? = some v → u ≠ v →
      rank v < rank u := by
  intro p
  induction p with
  | nil =>
      intro u v _ hhead _ _
      simp at hhead
  | cons a t ih =>
      intro u v hchain hhead hlast huv
      have hau : a = u := by
        simpa using hhead
      subst u
      cases t with
      | nil =>
          have hav : a = v := by
            simpa using hlast
          subst v
          exact (huv rfl).elim
      | cons b t =>
          have hsplit : H.arc a b ∧ List.IsChain H.arc (b :: t) := by
            cases hchain with
            | cons_cons hab htail => exact ⟨hab, htail⟩
          rcases hsplit with ⟨hab, htail⟩
          have hlast' : (b :: t).getLast? = some v := by
            simpa using hlast
          by_cases hbv : b = v
          · subst v
            exact hdecreases hab
          · have hvb : rank v < rank b :=
              ih (u := b) (v := v) htail rfl hlast' hbv
            exact Nat.lt_trans hvb (hdecreases hab)

/-- Geometry for inserting the arc `z → σ z`. The two paths supplied by the
compatible partition are distinct: otherwise, together with the new arc, they
would form a directed cycle and force a strict rank inequality to contradict
itself. Their endpoint descriptions are also expanded into the exact lists
that will be concatenated in the arc-extension construction. -/
theorem SigmaPartitionSpec.exists_arc_join_geometry
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v : V}, H.arc u v → rank v < rank u)
    {σ : Equiv.Perm V} {s : Finset V} {P : PathPartition H}
    (hP : SigmaPartitionSpec H σ s P)
    {z : V} (hz : z ∉ s) (harc : H.arc z (σ z)) :
    ∃ (p q front back : List V),
      p ∈ P.paths ∧ q ∈ P.paths ∧ p ≠ q ∧
      p = front ++ [z] ∧ q = σ z :: back ∧
      p.getLast? = some z ∧ q.head? = some (σ z) := by
  rcases hP.exists_ending_and_starting_paths hz with
    ⟨p, q, hp, hq, _, _, hplast, hqhead⟩
  have hpq : p ≠ q := by
    intro hpq
    subst q
    have hne : σ z ≠ z := by
      intro hfixed
      have hloop : H.arc z z := by
        simpa only [hfixed] using harc
      exact H.loopless z hloop
    have hforward : rank z < rank (σ z) :=
      rank_getLast_lt_rank_head_of_isChain
        (H := H) (rank := rank) hdecreases p
        (P.path_spec p hp).2.2 hqhead hplast hne
    have hbackward : rank (σ z) < rank z := hdecreases harc
    omega
  have hpne : p ≠ [] := (P.path_spec p hp).1
  rcases exists_append_singleton_of_getLast p z hpne hplast with
    ⟨front, hfront⟩
  have hqform : ∃ back : List V, q = σ z :: back := by
    cases q with
    | nil =>
        simp at hqhead
    | cons w back =>
        have hw : w = σ z := by
          simpa using hqhead
        subst w
        exact ⟨back, rfl⟩
  rcases hqform with ⟨back, hback⟩
  exact ⟨p, q, front, back, hp, hq, hpq, hfront, hback, hplast, hqhead⟩

end FiniteVertices

end LinialBerge
