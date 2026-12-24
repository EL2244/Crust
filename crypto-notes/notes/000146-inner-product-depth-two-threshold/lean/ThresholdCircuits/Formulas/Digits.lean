import ThresholdCircuits.Formulas.Basic
import ThresholdCircuits.Expansions.Functions

/-!
# Formulas with large coefficients

A formula writes its numbers in unary. So a table with large entries is split into its binary digits, and the powers of
2 are handed to the counters of an expansion.
-/

namespace ThresholdCircuits

open Finset Counters

variable {Ω Ω' ι ι' κ α : Type} {s s' m m' n n' : ℕ}

/-- The binary digits of an integer. The leading one carries the sign. -/
theorem exists_digits {H : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ H) :
    ∃ d : Fin (H + 1) → ℤ, (∀ e, |d e| ≤ 1) ∧ ∑ e : Fin (H + 1), 2 ^ e.1 * d e = z := by
  induction H generalizing z with
  | zero => exact ⟨fun _ => z, fun _ => h, by simp⟩
  | succ H ih =>
    rw [abs_le, pow_succ] at h
    obtain ⟨d, small, e⟩ := ih (z := z / 2) (abs_le.2 (by omega))
    refine ⟨Fin.cons (z % 2) d, Fin.cases (abs_le.2 (by simp only [Fin.cons_zero]; omega)) small, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ', mul_assoc, ← mul_sum, e, Fin.val_zero, pow_zero]
    omega

/-- `f` is a sum of at most `n` formulas, each multiplied by a power of 2 whose exponent is below `n`. -/
def Digits (cells : Ω → ι → ℕ) (s m n : ℕ) (f : Ω → ℤ) : Prop :=
  ∃ (O : Type) (_ : Fintype O) (e : O → ℕ) (g : O → Ω → ℤ),
    Fintype.card O ≤ n ∧ (∀ o, e o < n) ∧ (∀ o, Cheap cells s m (g o)) ∧ ∀ ω, f ω = ∑ o, 2 ^ e o * g o ω

namespace Digits

variable {cells : Ω → ι → ℕ} {f g : Ω → ℤ}

theorem congr (h : Digits cells s m n f) (e : ∀ ω, g ω = f ω) : Digits cells s m n g := (funext e : g = f) ▸ h

theorem mono (h : Digits cells s m n f) (hs : s ≤ s') (hm : m ≤ m') (hn : n ≤ n') : Digits cells s' m' n' f :=
  let ⟨O, _, e, g, card, lt, cheap, sum⟩ := h
  ⟨O, _, e, g, card.trans hn, fun o => (lt o).trans_le hn, fun o => (cheap o).mono hs hm, sum⟩

/-- If every sign that depends only on the value of `f` has a small formula, then so have its digits. -/
theorem of_tables {H : ℕ} (small : ∀ ω, |f ω| ≤ 2 ^ H)
    (h : ∀ δ : ℤ → ℤ, (∀ z, |δ z| ≤ 1) → Cheap cells s m fun ω => δ (f ω)) : Digits cells s m (H + 1) f := by
  have (z : ℤ) : ∃ d : Fin (H + 1) → ℤ, (∀ e, |d e| ≤ 1) ∧ (|z| ≤ 2 ^ H → ∑ e : Fin (H + 1), 2 ^ e.1 * d e = z) := by
    by_cases h : |z| ≤ 2 ^ H
    exacts [(exists_digits h).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨0, by simp, fun h' => absurd h' h⟩]
  choose digit le sum using this
  exact ⟨Fin (H + 1), inferInstance, Fin.val, _, by simp, Fin.isLt, fun e => h (digit · e) (le · e),
    fun ω => (sum _ (small ω)).symm⟩

theorem mul (hf : Digits cells s m n f) (hg : Digits cells s' m' n' g) :
    Digits cells (s + s') (m + m') (n * n') fun ω => f ω * g ω := by
  obtain ⟨O, _, e, F, card, lt, cheap, sum⟩ := hf
  obtain ⟨O', _, e', F', card', lt', cheap', sum'⟩ := hg
  refine ⟨O × O', inferInstance, fun o => e o.1 + e' o.2, _, by simpa using Nat.mul_le_mul card card', fun o => ?_,
    fun o => (cheap o.1).mul (cheap' o.2), fun ω => ?_⟩
  · linarith [Nat.mul_le_mul (Nat.add_one_le_of_lt (lt o.1)) (Nat.add_one_le_of_lt (lt' o.2)),
      Nat.zero_le (e o.1 * e' o.2)]
  · simp only [sum, sum', sum_mul_sum, Fintype.sum_prod_type, pow_add, mul_mul_mul_comm]

theorem prod (I : Finset α) {f : α → Ω → ℤ} (h : ∀ a, Digits cells s m n (f a)) :
    Digits cells (#I * s + 1) (#I * m + 1) (n ^ #I) fun ω => ∏ a ∈ I, f a ω := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, 0, _, by simp, by simp, fun _ => .const 1, by simp⟩
  | cons a I _ ih =>
    refine (((h a).mul ih).mono ?_ ?_ ?_).congr fun _ => prod_cons _ <;> exact le_of_eq (by rw [card_cons]; ring)

theorem comp {cells' : Ω' → ι' → ℕ} (h : Digits cells s m n f) (φ : Ω' → Ω)
    (hφ : ∀ i, (∃ j, ∀ ω, cells (φ ω) i = cells' ω j) ∨ ∃ a, ∀ ω, cells (φ ω) i = a) :
    Digits cells' s m n fun ω => f (φ ω) :=
  let ⟨O, _, e, _, card, lt, cheap, sum⟩ := h
  ⟨O, _, e, _, card, lt, fun o => (cheap o).comp φ hφ, fun ω => sum (φ ω)⟩

theorem sum_cell {Y : ℕ} {f : Ω × Fin Y → ℤ} (h : Digits (withCell cells Y) s m n f) :
    Digits cells (s + Y) (m + 1) n fun ω => ∑ a, f (ω, a) := by
  obtain ⟨O, _, x, g, card, lt, cheap, sum⟩ := h
  refine ⟨O, _, x, _, card, lt, fun o => (cheap o).sum_cell, fun ω => ?_⟩
  simp only [mul_sum, sum]
  exact sum_comm

theorem sum_cells {Z : Type} [Fintype Z] [Fintype κ] {Y : ℕ} (e : Z ≃ (κ → Fin Y)) {f : Ω → Z → ℤ}
    (h : Digits (fun p : Ω × Z => Sum.elim (cells p.1) fun k => (e p.2 k : ℕ)) s m n fun p => f p.1 p.2) :
    Digits cells (s + Fintype.card κ * Y) (m + Fintype.card κ) n fun ω => ∑ z, f ω z := by
  obtain ⟨O, _, x, g, card, lt, cheap, sum⟩ := h
  refine ⟨O, _, x, _, card, lt, fun o => Cheap.sum_cells e (f := fun ω z => g o (ω, z)) (cheap o), fun ω => ?_⟩
  simp only [mul_sum]
  exact (sum_congr rfl fun z _ => sum (ω, z)).trans sum_comm

/-- The digits of `2 ^ e * f` are the terms of one round of an expansion of `f`. -/
theorem expandsInto {e H : ℕ} (h : Digits cells s m n fun ω => 2 ^ e * f ω) (small : ∀ ω, |f ω| ≤ 2 ^ H) :
    ExpandsInto 1 f 1 n fun κ G => κ.Bounded (n + e + H) ∧ Cheap cells s m G := by
  obtain ⟨O, _, x, g, card, lt, cheap, sum⟩ := h
  have identity (ω : Ω) : ∑ o, (2 : ℝ) ^ (x o - e : ℤ) * g o ω = f ω := by
    simp only [zpow_sub₀ (two_ne_zero (α := ℝ)), zpow_natCast, div_mul_eq_mul_div, ← sum_div]
    rw [div_eq_iff (by positivity), mul_comm]
    exact_mod_cast (sum ω).symm
  refine .shift H ⟨O, _, _, g, card, fun ω => (Expands.of_eq _ (identity ω)).mono ?_, fun o => ⟨?_, cheap o⟩⟩
  · rw [mul_one]
    exact_mod_cast small ω
  · exact (bounded_only (abs_le.2 (by have := lt o; omega))).add (bounded_only (by rw [abs_neg, Nat.abs_cast]))

end Digits

end ThresholdCircuits
