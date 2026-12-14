module

public import LinialBergeSteps.Step0014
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

/-- Every nonempty list has a last entry. -/
lemma exists_getLast_of_ne_nil :
    ∀ {p : List V}, p ≠ [] → ∃ z : V, p.getLast? = some z := by
  intro p
  induction p with
  | nil =>
      intro hp
      exact (hp rfl).elim
  | cons a t ih =>
      intro _
      cases t with
      | nil =>
          exact ⟨a, rfl⟩
      | cons b t =>
          rcases ih (by simp) with ⟨z, hz⟩
          exact ⟨z, hz⟩

/-- A specified last entry of a nonempty list belongs to the list. -/
lemma mem_of_getLast_eq_some {p : List V} {z : V}
    (hp : p ≠ []) (hlast : p.getLast? = some z) : z ∈ p := by
  rcases exists_append_singleton_of_getLast p z hp hlast with ⟨front, hfront⟩
  rw [hfront]
  simp

/-- The last arc of a chain ending in the displayed pair. -/
lemma step_of_isChain_append_pair {R : V → V → Prop} :
    ∀ (l : List V) {w z : V},
      List.IsChain R (l ++ [w, z]) → R w z := by
  intro l
  induction l with
  | nil =>
      intro w z hchain
      change List.IsChain R [w, z] at hchain
      cases hchain with
      | cons_cons hwz _ => exact hwz
  | cons a l ih =>
      intro w z hchain
      cases l with
      | nil =>
          change List.IsChain R [a, w, z] at hchain
          cases hchain with
          | cons_cons _ htail =>
              cases htail with
              | cons_cons hwz _ => exact hwz
      | cons b l =>
          change List.IsChain R (a :: b :: (l ++ [w, z])) at hchain
          cases hchain with
          | cons_cons _ htail =>
              exact ih htail

/-- A processed successor step: its source has been processed, its target is
the permutation successor, and the step is an arc of `H`. -/
def sigmaStep (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V)
    (u v : V) : Prop :=
  u ∈ s ∧ v = σ u ∧ H.arc u v

/-- A path partition compatible with the processed successor steps. Every
path follows those steps, and its last vertex has no processed outgoing
successor arc. -/
def SigmaPartitionSpec (H : Digraph V) (σ : Equiv.Perm V)
    (s : Finset V) (P : PathPartition H) : Prop :=
  (∀ p ∈ P.paths, List.IsChain (sigmaStep H σ s) p) ∧
    (∀ p ∈ P.paths, ∀ {z : V}, p.getLast? = some z →
      ¬ sigmaStep H σ s z (σ z))

/-- The terminal vertex of a nonsingleton successor-arc path is not fixed by
the permutation. Otherwise its predecessor would also be that same vertex,
forcing a loop. -/
lemma getLast_ne_sigma_of_isChain_of_length
    (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V)
    {p : List V} {z : V}
    (hchain : List.IsChain (sigmaStep H σ s) p)
    (hlen : 1 < p.length) (hlast : p.getLast? = some z) :
    z ≠ σ z := by
  intro hz
  have hp : p ≠ [] := by
    intro hp
    subst p
    simp at hlen
  rcases exists_append_singleton_of_getLast p z hp hlast with
    ⟨front, hfront⟩
  have hfne : front ≠ [] := by
    intro hf
    subst front
    have hp' : p = [z] := by simpa using hfront
    simp [hp'] at hlen
  rcases exists_getLast_of_ne_nil hfne with ⟨w, hwlast⟩
  rcases exists_append_singleton_of_getLast front w hfne hwlast with
    ⟨front', hfront'⟩
  rw [hfront, hfront'] at hchain
  have hchain' : List.IsChain (sigmaStep H σ s) (front' ++ [w, z]) := by
    simpa [List.append_assoc] using hchain
  have hstep : sigmaStep H σ s w z :=
    step_of_isChain_append_pair front' hchain'
  have hσ : σ w = σ z := hstep.2.1.symm.trans hz
  have hwz : w = z := σ.injective hσ
  subst w
  exact H.loopless z hstep.2.2

/-- Once all vertices have been processed, the terminal vertex of every path
is precisely the required non-arc jump charge. -/
theorem jumpChargedPartition_of_sigmaPartitionSpec
    (H : Digraph V) (σ : Equiv.Perm V) {P : PathPartition H}
    (hP : SigmaPartitionSpec H σ Finset.univ P) :
    JumpChargedPartition H σ P := by
  intro p hp
  have hpPath := P.path_spec p hp
  rcases exists_getLast_of_ne_nil hpPath.1 with ⟨z, hzlast⟩
  have hzmem : z ∈ p := mem_of_getLast_eq_some hpPath.1 hzlast
  have hzstep : ¬ sigmaStep H σ Finset.univ z (σ z) :=
    hP.2 p hp hzlast
  have hzarc : ¬ H.arc z (σ z) := by
    intro harc
    exact hzstep ⟨Finset.mem_univ z, rfl, harc⟩
  refine ⟨z, hzmem, hzarc, ?_⟩
  intro hlen
  exact getLast_ne_sigma_of_isChain_of_length
    H σ Finset.univ (hP.1 p hp) hlen hzlast

/-- The empty set of processed vertices is realized by singleton paths. -/
lemma sigmaPartitionSpec_empty (H : Digraph V) (σ : Equiv.Perm V) :
    SigmaPartitionSpec H σ ∅ (singletonPartition H) := by
  classical
  constructor
  · intro p hp
    change p ∈ Finset.univ.image (fun v : V => [v]) at hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    simp
  · intro p hp z _ hstep
    have hzmem : z ∈ (∅ : Finset V) := hstep.1
    simp at hzmem

/-- Processing a vertex whose successor is not an arc requires no change to
the compatible path partition. -/
lemma SigmaPartitionSpec.insert_of_not_arc
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {P : PathPartition H} (hP : SigmaPartitionSpec H σ s P)
    {z : V} (hz : ¬ H.arc z (σ z)) :
    SigmaPartitionSpec H σ (insert z s) P := by
  classical
  constructor
  · intro p hp
    refine List.IsChain.imp ?_ (hP.1 p hp)
    intro u v huv
    exact ⟨Finset.mem_insert_of_mem huv.1, huv.2.1, huv.2.2⟩
  · intro p hp w hw hstep
    rcases Finset.mem_insert.mp hstep.1 with hwz | hws
    · subst w
      exact hz hstep.2.2
    · exact hP.2 p hp hw ⟨hws, hstep.2.1, hstep.2.2⟩

/-- The sole remaining incremental obligation: processing a new vertex whose
successor step is an arc must preserve a compatible path partition. -/
def SigmaPartitionArcExtension (H : Digraph V) : Prop :=
  ∀ (σ : Equiv.Perm V) (s : Finset V) (P : PathPartition H),
    SigmaPartitionSpec H σ s P →
      ∀ z : V, z ∉ s → H.arc z (σ z) →
        ∃ Q : PathPartition H, SigmaPartitionSpec H σ (insert z s) Q

/-- Compatible partitions exist for every processed set if arc steps can be
inserted. Non-arc steps leave the partition unchanged. -/
lemma exists_sigmaPartitionSpec_of_arcExtension
    (H : Digraph V) (σ : Equiv.Perm V)
    (hext : SigmaPartitionArcExtension H) :
    ∀ s : Finset V, ∃ P : PathPartition H, SigmaPartitionSpec H σ s P := by
  classical
  intro s
  refine Finset.induction_on s ?_ ?_
  · exact ⟨singletonPartition H, sigmaPartitionSpec_empty H σ⟩
  · intro z s hz ih
    rcases ih with ⟨P, hP⟩
    by_cases harc : H.arc z (σ z)
    · exact hext σ s P hP z hz harc
    · exact ⟨P, hP.insert_of_not_arc harc⟩

/-- Jump-charged partitions reduce to the one-vertex arc-extension operation. -/
theorem jumpChargedPartitionExists_of_arcExtension
    (H : Digraph V) (hext : SigmaPartitionArcExtension H) :
    JumpChargedPartitionExists H := by
  classical
  intro σ
  rcases exists_sigmaPartitionSpec_of_arcExtension H σ hext Finset.univ with
    ⟨P, hP⟩
  exact ⟨P, jumpChargedPartition_of_sigmaPartitionSpec H σ hP⟩

/-- Any nonterminal member of a successor-step chain has its permutation
successor as the next entry of the chain. -/
lemma sigmaStep_of_mem_of_getLast_ne
    (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V) :
    ∀ (p : List V), List.IsChain (sigmaStep H σ s) p →
      ∀ {z : V}, z ∈ p → p.getLast? ≠ some z →
        sigmaStep H σ s z (σ z) := by
  intro p
  induction p with
  | nil =>
      intro _ z hz _
      simp at hz
  | cons a t ih =>
      intro hchain z hz hlast
      cases t with
      | nil =>
          have hza : z = a := by simpa using hz
          subst z
          simp at hlast
      | cons b t =>
          have hsplit : sigmaStep H σ s a b ∧
              List.IsChain (sigmaStep H σ s) (b :: t) := by
            cases hchain with
            | cons_cons hab htail => exact ⟨hab, htail⟩
          rcases hsplit with ⟨hab, htail⟩
          rcases List.mem_cons.mp hz with hza | hzt
          · subst z
            rcases hab with ⟨has, hba, haarc⟩
            refine ⟨has, rfl, ?_⟩
            rw [← hba]
            exact haarc
          · exact ih htail hzt (by simpa using hlast)

/-- Any noninitial member of a successor-step chain has a predecessor in the
chain, together with the corresponding processed step. -/
lemma exists_sigmaStep_of_mem_of_head_ne
    (H : Digraph V) (σ : Equiv.Perm V) (s : Finset V) :
    ∀ (p : List V), List.IsChain (sigmaStep H σ s) p →
      ∀ {z : V}, z ∈ p → p.head? ≠ some z →
        ∃ w : V, sigmaStep H σ s w z := by
  intro p
  induction p with
  | nil =>
      intro _ z hz _
      simp at hz
  | cons a t ih =>
      intro hchain z hz hhead
      cases t with
      | nil =>
          have hza : z = a := by simpa using hz
          subst z
          simp at hhead
      | cons b t =>
          have hsplit : sigmaStep H σ s a b ∧
              List.IsChain (sigmaStep H σ s) (b :: t) := by
            cases hchain with
            | cons_cons hab htail => exact ⟨hab, htail⟩
          rcases hsplit with ⟨hab, htail⟩
          rcases List.mem_cons.mp hz with hza | hzt
          · subst z
            simp at hhead
          · by_cases hzb : z = b
            · subst z
              exact ⟨a, hab⟩
            · apply ih htail hzt
              intro hh
              have hbz : b = z := by simpa using hh
              exact hzb hbz.symm

/-- An unprocessed vertex occurring in a compatible path is its last vertex:
otherwise the chain would contain a processed outgoing step from it. -/
lemma getLast_eq_some_of_mem_of_not_mem
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {p : List V} (hchain : List.IsChain (sigmaStep H σ s) p)
    {z : V} (hzmem : z ∈ p) (hzs : z ∉ s) :
    p.getLast? = some z := by
  by_contra hlast
  exact hzs (sigmaStep_of_mem_of_getLast_ne
    H σ s p hchain hzmem hlast).1

/-- If `z` is unprocessed, the permutation successor of `z` must be the first
vertex of any compatible path containing it. A predecessor would otherwise be
a processed vertex with the same permutation image, forcing it to equal `z`. -/
lemma head_eq_some_sigma_of_mem_of_not_mem
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {p : List V} (hchain : List.IsChain (sigmaStep H σ s) p)
    {z : V} (hzmem : σ z ∈ p) (hzs : z ∉ s) :
    p.head? = some (σ z) := by
  by_contra hhead
  rcases exists_sigmaStep_of_mem_of_head_ne
      H σ s p hchain hzmem hhead with ⟨w, hw⟩
  have hzw : z = w := σ.injective hw.2.1
  apply hzs
  rw [hzw]
  exact hw.1

/-- For an unprocessed vertex `z`, a compatible partition supplies a path
ending at `z` and a path beginning at `σ z`. These are the two paths that an
arc insertion must concatenate. -/
theorem SigmaPartitionSpec.exists_ending_and_starting_paths
    {H : Digraph V} {σ : Equiv.Perm V} {s : Finset V}
    {P : PathPartition H} (hP : SigmaPartitionSpec H σ s P)
    {z : V} (hz : z ∉ s) :
    ∃ p q : List V,
      p ∈ P.paths ∧ q ∈ P.paths ∧ z ∈ p ∧ σ z ∈ q ∧
        p.getLast? = some z ∧ q.head? = some (σ z) := by
  rcases P.cover z with ⟨p, hp, _⟩
  rcases P.cover (σ z) with ⟨q, hq, _⟩
  refine ⟨p, q, hp.1, hq.1, hp.2, hq.2, ?_, ?_⟩
  · exact getLast_eq_some_of_mem_of_not_mem
      (hP.1 p hp.1) hp.2 hz
  · exact head_eq_some_sigma_of_mem_of_not_mem
      (hP.1 q hq.1) hq.2 hz

end FiniteVertices

end LinialBerge
