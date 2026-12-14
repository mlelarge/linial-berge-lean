module

public import LinialBergeSteps.Step0012
public import LinialBerge.BranchTargets
public import LinialBergeBranches.DFS.Step0011
public import LinialBergeBranches.Assignment.Step0004

@[expose] public section

namespace LinialBerge

universe u

open scoped BigOperators

variable {V : Type u}

section FiniteVertices

variable [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- A nonempty list with a specified last entry is obtained by appending that
entry to an initial list. -/
lemma exists_append_singleton_of_getLast :
    ∀ (l : List V) (v : V), l ≠ [] → l.getLast? = some v →
      ∃ front : List V, l = front ++ [v] := by
  intro l
  induction l with
  | nil =>
      intro v hnil _
      exact (hnil rfl).elim
  | cons x xs ih =>
      intro v _ hlast
      by_cases hxs : xs = []
      · subst xs
        have hxv : x = v := by
          simpa using hlast
        subst v
        exact ⟨[], rfl⟩
      · have hlast_tail : xs.getLast? = some v := by
          cases xs with
          | nil => exact (hxs rfl).elim
          | cons y ys => exact hlast
        rcases ih v hxs hlast_tail with ⟨front, hfront⟩
        refine ⟨x :: front, ?_⟩
        change x :: xs = x :: (front ++ [v])
        rw [hfront]

/-- A path between distinct head and last vertices can be written with its
interior displayed explicitly. -/
lemma exists_interior_of_head_getLast {p : List V} {u v : V}
    (huv : u ≠ v) (hhead : p.head? = some u)
    (hlast : p.getLast? = some v) :
    ∃ inner : List V, p = u :: (inner ++ [v]) := by
  cases p with
  | nil => simp at hhead
  | cons x xs =>
      have hxu : x = u := by
        simpa using hhead
      subst x
      have hxs : xs ≠ [] := by
        intro hxs
        subst xs
        apply huv
        simpa using hlast
      have hlast_tail : xs.getLast? = some v := by
        cases xs with
        | nil => exact (hxs rfl).elim
        | cons y ys => exact hlast
      rcases exists_append_singleton_of_getLast xs v hxs hlast_tail with
        ⟨inner, hinner⟩
      refine ⟨inner, ?_⟩
      change u :: xs = u :: (inner ++ [v])
      rw [hinner]

/-- Abstract directed-path cut argument for two height functions. Along an
arc `x → y`, the height `r y` is at most `q x`. If both endpoint `q`-heights
are below a level, while the final `r`-height reaches it, an interior vertex
has `r`-height below the level and `q`-height at or above it.

The proof follows the first interior vertex whose `q`-height reaches the
level. The arc entering that vertex supplies the required `r`-inequality. -/
lemma exists_cut_interior_of_chain
    (H : Digraph V) {q r : V → ℤ} {level : ℤ}
    (harcs : ∀ {u v : V}, H.arc u v → r v ≤ q u) :
    ∀ (u v : V) (inner : List V),
      List.IsChain H.arc (u :: (inner ++ [v])) →
      q u < level → q v < level → level ≤ r v →
      ∃ t ∈ inner, r t < level ∧ level ≤ q t := by
  intro u v inner
  induction inner generalizing u with
  | nil =>
      intro hchain hqu _ hrv
      have huv : H.arc u v := by
        cases hchain with
        | cons_cons huv _ => exact huv
      have hle := harcs huv
      omega
  | cons w ws ih =>
      intro hchain hqu hqv hrv
      have hsplit : H.arc u w ∧
          List.IsChain H.arc (w :: (ws ++ [v])) := by
        cases hchain with
        | cons_cons huw htail => exact ⟨huw, htail⟩
      rcases hsplit with ⟨huw, htail⟩
      by_cases hqw : q w < level
      · rcases ih w htail hqw hqv hrv with ⟨t, ht, htr, htq⟩
        refine ⟨t, ?_, htr, htq⟩
        simp only [List.mem_cons]
        exact Or.inr ht
      · have hqwl : level ≤ q w := le_of_not_gt hqw
        have hrw : r w ≤ q u := harcs huw
        refine ⟨w, by simp, ?_, hqwl⟩
        omega

/-- Every directed path between distinct vertices of a positive level class
has an internal vertex in the corresponding negative level class. In
particular, a single arc between two such vertices is impossible. -/
theorem finLevelClasses_cut (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    {i : Fin k} {u v : V}
    (hu : u ∈ positiveFinLevelClass (k := k) a b i)
    (hv : v ∈ positiveFinLevelClass (k := k) a b i)
    (huv : u ≠ v) (p : List V) (hp : IsPath H p)
    (hhead : p.head? = some u) (hlast : p.getLast? = some v) :
    ∃ t ∈ negativeFinLevelClass (k := k) a b i,
      t ∈ p.tail.dropLast := by
  rcases hp with ⟨_, _, hchain⟩
  rcases exists_interior_of_head_getLast huv hhead hlast with
    ⟨inner, hpath⟩
  rw [hpath] at hchain
  have hu' := (mem_positiveFinLevelClass a b i).mp hu
  have hv' := (mem_positiveFinLevelClass a b i).mp hv
  rcases exists_cut_interior_of_chain H
      (q := a) (r := fun z => (k : ℤ) - b z)
      (level := (i.val : ℤ) + 1)
      (fun {x y} hxy =>
        arc_level_inequality_of_splitWeight_cover H hcover hxy)
      u v inner hchain hu'.1 hv'.1 hv'.2 with
    ⟨t, ht, htr, htq⟩
  refine ⟨t, (mem_negativeFinLevelClass a b i).mpr ⟨htr, htq⟩, ?_⟩
  rw [hpath]
  simpa using ht

/-- The stable-cut pair formed by the positive and negative classes at one
assignment level. -/
noncomputable def levelStableCutPair (H : Digraph V) {k : ℕ} {a b : V → ℤ}
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v) (i : Fin k) :
    StableCutPair H where
  S := positiveFinLevelClass (k := k) a b i
  T := negativeFinLevelClass (k := k) a b i
  disjoint_ST :=
    disjoint_positiveFinLevelClass_negativeFinLevelClass (k := k) a b i
  stable_S := stable_positiveFinLevelClass H hcover i
  cut := by
    intro u v hu hv huv p hp hhead hlast
    exact finLevelClasses_cut (i := i) H hcover hu hv huv p hp hhead hlast

/-- A path partition with suitable non-arc jump charges, together with a
bounded tight assignment cover, yields an acyclic certificate for that same
partition. -/
theorem exists_acyclicCertificate_of_jumpCharges
    (H : Digraph V) (σ : Equiv.Perm V) {k : ℕ} (hk : 0 < k)
    (P : PathPartition H) (a b : V → ℤ)
    (ha : ∀ v, 0 ≤ a v ∧ a v ≤ (k : ℤ))
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ (k : ℤ))
    (hcover : ∀ u v, splitWeight H k u v ≤ a u + b v)
    (htight : ∀ v, a v + b (σ v) = splitWeight H k v (σ v))
    (hcharge : ∀ p ∈ P.paths, ∃ z ∈ p,
      ¬ H.arc z (σ z) ∧ (1 < p.length → z ≠ σ z)) :
    ∃ A : AcyclicCertificate H k, A.partition = P := by
  refine ⟨{
    partition := P
    pairs := fun i => levelStableCutPair H hcover i
    disjoint_S := ?_
    norm_le_sum := ?_
  }, rfl⟩
  · intro i j hij
    change Disjoint (positiveFinLevelClass (k := k) a b i)
      (positiveFinLevelClass (k := k) a b j)
    exact disjoint_positiveFinLevelClass H hcover hij
  · calc
      (P.norm k : ℤ) ≤ ∑ v, (((k : ℤ) - b v) - a v) :=
        PathPartition.norm_le_sum_levelDifferences_of_jumpCharges
          H σ hk P a b htight hcharge
      _ = ∑ i : Fin k,
          (((positiveFinLevelClass (k := k) a b i).card : ℤ) -
            ((negativeFinLevelClass (k := k) a b i).card : ℤ)) :=
        (sum_fin_levelClass_cards_eq_sum_levelDifferences a b ha hb).symm
      _ = ∑ i : Fin k,
          (((levelStableCutPair H hcover i).S.card : ℤ) -
            ((levelStableCutPair H hcover i).T.card : ℤ)) := rfl

end FiniteVertices

end LinialBerge
