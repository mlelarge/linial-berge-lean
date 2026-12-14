module

public import LinialBerge
public import LinialBerge.BranchTargets

@[expose] public section

namespace LinialBerge.Assignment

universe u

/-- Shift all column labels by their minimum and compensate on the row labels.
If the original cover has a tight permutation, the shifted labels lie in
`[0,k]`, while coverage and tightness are preserved. -/
theorem normalize_tight_cover
    {V : Type u} (k : ℕ) (w : V → V → ℤ)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ (k : ℤ))
    (σ : Equiv.Perm V) (a b : V → ℤ)
    (hcover : ∀ i j, w i j ≤ a i + b j)
    (htight : ∀ i, a i + b (σ i) = w i (σ i))
    (j₀ : V) (hj₀ : ∀ j, b j₀ ≤ b j) :
    ∃ a' b' : V → ℤ,
      (∀ i, 0 ≤ a' i ∧ a' i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b' j ∧ b' j ≤ (k : ℤ)) ∧
      (∀ i j, w i j ≤ a' i + b' j) ∧
      (∀ i, a' i + b' (σ i) = w i (σ i)) := by
  have ha_nonneg (i : V) : 0 ≤ a i + b j₀ := by
    have h₀ := (hw i j₀).1
    have h₁ := hcover i j₀
    linarith
  have hb_nonneg (j : V) : 0 ≤ b j - b j₀ :=
    sub_nonneg.mpr (hj₀ j)
  have ha_le (i : V) : a i + b j₀ ≤ (k : ℤ) := by
    have h₀ := hb_nonneg (σ i)
    have h₁ := htight i
    have h₂ := (hw i (σ i)).2
    linarith
  have hb_le (j : V) : b j - b j₀ ≤ (k : ℤ) := by
    obtain ⟨i, rfl⟩ := σ.surjective j
    have h₀ := ha_nonneg i
    have h₁ := htight i
    have h₂ := (hw i (σ i)).2
    linarith
  refine ⟨fun i => a i + b j₀, fun j => b j - b j₀, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨ha_nonneg i, ha_le i⟩
  · intro j
    exact ⟨hb_nonneg j, hb_le j⟩
  · intro i j
    have h := hcover i j
    linarith
  · intro i
    have h := htight i
    linarith

/-- The assignment-duality witnesses on an empty vertex type. -/
theorem duality_of_isEmpty
    {V : Type u} [IsEmpty V] (k : ℕ) (w : V → V → ℤ) :
    ∃ (σ : Equiv.Perm V) (a b : V → ℤ),
      (∀ i, 0 ≤ a i ∧ a i ≤ (k : ℤ)) ∧
      (∀ j, 0 ≤ b j ∧ b j ≤ (k : ℤ)) ∧
      (∀ i j, w i j ≤ a i + b j) ∧
      (∀ i, a i + b (σ i) = w i (σ i)) := by
  refine ⟨Equiv.refl V, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i
    exact isEmptyElim i

end LinialBerge.Assignment
