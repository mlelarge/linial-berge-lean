module

public import LinialBergeSteps.Step0016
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

/-- Two paths of a path partition containing a common vertex coincide. -/
lemma PathPartition.eq_of_mem_of_mem {D : Digraph V}
    (P : PathPartition D) {p q : List V}
    (hp : p ∈ P.paths) (hq : q ∈ P.paths) {v : V}
    (hvp : v ∈ p) (hvq : v ∈ q) : p = q := by
  rcases P.cover v with ⟨r, hr, hunique⟩
  exact (hunique p ⟨hp, hvp⟩).trans (hunique q ⟨hq, hvq⟩).symm

/-- Appending a nonempty list on the right does not change the last entry. -/
lemma getLast_append_right :
    ∀ {p q : List V}, q ≠ [] →
      (p ++ q).getLast? = q.getLast? := by
  intro p
  induction p with
  | nil =>
      intro q _
      rfl
  | cons a t ih =>
      intro q hq
      cases q with
      | nil =>
          exact (hq rfl).elim
      | cons b back =>
          cases t with
          | nil =>
              rfl
          | cons c t =>
              simpa using (ih (q := b :: back) (by simp))

/-- Two chains concatenate when the last entry of the first is related to the
head of the second. -/
lemma isChain_append_of_getLast_head {R : V → V → Prop} :
    ∀ (p q : List V) {u v : V},
      List.IsChain R p → List.IsChain R q →
      p.getLast? = some u → q.head? = some v → R u v →
      List.IsChain R (p ++ q) := by
  intro p
  induction p with
  | nil =>
      intro q u v _ _ hlast _ _
      simp at hlast
  | cons a t ih =>
      intro q u v hp hq hlast hhead huv
      cases t with
      | nil =>
          have hau : a = u := by simpa using hlast
          subst u
          cases q with
          | nil =>
              simp at hhead
          | cons b back =>
              have hbv : b = v := by simpa using hhead
              subst v
              simpa using (List.IsChain.cons_cons huv hq)
      | cons c t =>
          cases hp with
          | cons_cons hac htail =>
              have hlast' : (c :: t).getLast? = some u := by
                simpa using hlast
              have htail' : List.IsChain R ((c :: t) ++ q) :=
                ih q htail hq hlast' hhead huv
              simpa using (List.IsChain.cons_cons hac htail')

/-- The paths obtained by replacing two selected paths with their
concatenation. -/
noncomputable def PathPartition.joinPaths {D : Digraph V}
    (P : PathPartition D) (p q : List V) : Finset (List V) :=
  insert (p ++ q) ((P.paths.erase p).erase q)

lemma PathPartition.mem_joinPaths {D : Digraph V}
    (P : PathPartition D) (p q : List V) {r : List V} :
    r ∈ P.joinPaths p q ↔
      r = p ++ q ∨ (r ∈ P.paths ∧ r ≠ p ∧ r ≠ q) := by
  classical
  simp only [joinPaths, Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro h
    rcases h with h | ⟨hrq, hrp, hrP⟩
    · exact Or.inl h
    · exact Or.inr ⟨hrP, hrp, hrq⟩
  · intro h
    rcases h with h | ⟨hrP, hrp, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨hrq, hrp, hrP⟩

/-- Concatenating the paths ending and beginning at the endpoints of an arc
produces another path partition. -/
theorem PathPartition.exists_join {D : Digraph V}
    (P : PathPartition D) {p q : List V}
    (hp : p ∈ P.paths) (hq : q ∈ P.paths) (hpq : p ≠ q)
    {z w : V} (hplast : p.getLast? = some z)
    (hqhead : q.head? = some w) (hzw : D.arc z w) :
    ∃ Q : PathPartition D, Q.paths = P.joinPaths p q := by
  classical
  have hpPath := P.path_spec p hp
  have hqPath := P.path_spec q hq
  have hjoined : IsPath D (p ++ q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      cases p with
      | nil =>
          exact hpPath.1 rfl
      | cons a t =>
          simp at hnil
    · rw [List.nodup_append]
      refine ⟨hpPath.2.1, hqPath.2.1, ?_⟩
      intro v hvp w hwq hvw
      subst w
      exact hpq (P.eq_of_mem_of_mem hp hq hvp hwq)
    · exact isChain_append_of_getLast_head p q
        hpPath.2.2 hqPath.2.2 hplast hqhead hzw
  let Q : PathPartition D :=
    { paths := P.joinPaths p q
      path_spec := by
        intro r hr
        rcases (P.mem_joinPaths p q).mp hr with hrr | ⟨hrP, _, _⟩
        · rw [hrr]
          exact hjoined
        · exact P.path_spec r hrP
      cover := by
        intro v
        rcases P.cover v with ⟨t, ⟨htP, hvt⟩, htuniq⟩
        by_cases hvp : v ∈ p
        · refine ⟨p ++ q, ?_, ?_⟩
          · exact ⟨(P.mem_joinPaths p q).mpr (Or.inl rfl),
              List.mem_append.mpr (Or.inl hvp)⟩
          · intro r hr
            rcases (P.mem_joinPaths p q).mp hr.1 with hrr |
              ⟨hrP, hrp, hrq⟩
            · exact hrr
            · exfalso
              apply hrp
              calc
                r = t := htuniq r ⟨hrP, hr.2⟩
                _ = p := (htuniq p ⟨hp, hvp⟩).symm
        · by_cases hvq : v ∈ q
          · refine ⟨p ++ q, ?_, ?_⟩
            · exact ⟨(P.mem_joinPaths p q).mpr (Or.inl rfl),
                List.mem_append.mpr (Or.inr hvq)⟩
            · intro r hr
              rcases (P.mem_joinPaths p q).mp hr.1 with hrr |
                ⟨hrP, hrp, hrq⟩
              · exact hrr
              · exfalso
                apply hrq
                calc
                  r = t := htuniq r ⟨hrP, hr.2⟩
                  _ = q := (htuniq q ⟨hq, hvq⟩).symm
          · have htp : t ≠ p := by
              intro htp
              apply hvp
              rw [← htp]
              exact hvt
            have htq : t ≠ q := by
              intro htq
              apply hvq
              rw [← htq]
              exact hvt
            refine ⟨t, ?_, ?_⟩
            · exact ⟨(P.mem_joinPaths p q).mpr
                (Or.inr ⟨htP, htp, htq⟩), hvt⟩
            · intro r hr
              rcases (P.mem_joinPaths p q).mp hr.1 with hrr |
                ⟨hrP, _, _⟩
              · exfalso
                have hvr : v ∈ p ++ q := by
                  rw [← hrr]
                  exact hr.2
                rcases List.mem_append.mp hvr with hvp' | hvq'
                · exact hvp hvp'
                · exact hvq hvq'
              · exact htuniq r ⟨hrP, hr.2⟩ }
  exact ⟨Q, rfl⟩

/-- On a digraph whose arcs strictly decrease rank, every new processed arc
step can be inserted by concatenating its two compatible paths. -/
theorem SigmaPartitionSpec.arcExtension_of_rank
    {H : Digraph V} {rank : V → ℕ}
    (hdecreases : ∀ {u v : V}, H.arc u v → rank v < rank u) :
    SigmaPartitionArcExtension H := by
  classical
  intro σ s P hP z hz harc
  rcases SigmaPartitionSpec.exists_arc_join_geometry
      hdecreases hP hz harc with
    ⟨p, q, _front, _back, hp, hq, hpq, _hfront, _hback,
      hplast, hqhead⟩
  rcases P.exists_join hp hq hpq hplast hqhead harc with ⟨Q, hQpaths⟩
  have hQmem : ∀ {r : List V}, r ∈ Q.paths →
      r = p ++ q ∨ (r ∈ P.paths ∧ r ≠ p ∧ r ≠ q) := by
    intro r hr
    rw [hQpaths] at hr
    exact (P.mem_joinPaths p q).mp hr
  have hweak : ∀ {r : List V},
      List.IsChain (sigmaStep H σ s) r →
        List.IsChain (sigmaStep H σ (insert z s)) r := by
    intro r hr
    refine List.IsChain.imp ?_ hr
    intro u v huv
    exact ⟨Finset.mem_insert_of_mem huv.1, huv.2.1, huv.2.2⟩
  refine ⟨Q, ?_⟩
  constructor
  · intro r hrQ
    rcases hQmem hrQ with hrr | ⟨hrP, _, _⟩
    · rw [hrr]
      exact isChain_append_of_getLast_head p q
        (hweak (hP.1 p hp)) (hweak (hP.1 q hq)) hplast hqhead
        ⟨Finset.mem_insert_self z s, rfl, harc⟩
    · exact hweak (hP.1 r hrP)
  · intro r hrQ w hwlast hstep
    rcases hQmem hrQ with hrr | ⟨hrP, hrp, hrq⟩
    · rw [hrr] at hwlast
      have hqne : q ≠ [] := (P.path_spec q hq).1
      rw [getLast_append_right hqne] at hwlast
      rcases Finset.mem_insert.mp hstep.1 with hwz | hws
      · subst w
        have hzq : z ∈ q := mem_of_getLast_eq_some hqne hwlast
        have hzp : z ∈ p :=
          mem_of_getLast_eq_some (P.path_spec p hp).1 hplast
        exact hpq (P.eq_of_mem_of_mem hp hq hzp hzq)
      · exact hP.2 q hq hwlast ⟨hws, hstep.2.1, hstep.2.2⟩
    · rcases Finset.mem_insert.mp hstep.1 with hwz | hws
      · subst w
        have hzr : z ∈ r :=
          mem_of_getLast_eq_some (P.path_spec r hrP).1 hwlast
        have hzp : z ∈ p :=
          mem_of_getLast_eq_some (P.path_spec p hp).1 hplast
        exact hrp (P.eq_of_mem_of_mem hrP hp hzr hzp)
      · exact hP.2 r hrP hwlast ⟨hws, hstep.2.1, hstep.2.2⟩

/-- Every normal forest admits jump-charged path partitions for every
permutation. -/
theorem NormalForest.jumpChargedPartitionExists {D : Digraph V}
    (F : NormalForest D) : JumpChargedPartitionExists F.kept := by
  apply jumpChargedPartitionExists_of_arcExtension
  exact SigmaPartitionSpec.arcExtension_of_rank F.arc_decreases

end FiniteVertices

/-- The Linial–Berge path-partition duality conjecture. -/
theorem linialBerge : FullConjecture.{u} := by
  apply linialBerge_of_jumpChargedPartitions
  intro W _ _ D F
  exact F.jumpChargedPartitionExists

end LinialBerge
