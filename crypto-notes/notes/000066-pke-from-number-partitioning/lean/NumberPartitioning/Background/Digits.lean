import NumberPartitioning.Definitions.Problems
import NumberPartitioning.Background.Arithmetic
import NumberPartitioning.Background.Calls

/-! # What a circuit learns from the digits of a real number -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum Finset
variable {t N : ℕ} {a : ℝ}

/-- The number with the binary digits `d`, highest first. -/
def numberOf (d : Str (t + 1)) : ℕ := num fun i => d i.rev

/-- The digit before the point and `t` more give `⌊2 ^ t a⌋`. -/
theorem numberOf_digits (ha : a ∈ Set.Icc 0 1) : numberOf (leadingDigits (t + 1) a) = ⌊2 ^ t * a⌋₊ := by
  have small : ⌊2 ^ t * a⌋₊ < 2 ^ (t + 1) := (Nat.floor_lt' (by positivity)).2 <| by
    push_cast
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by linarith [ha.2]) (by positivity)
  refine Eq.trans (congrArg num (funext fun i => ?_)) (num_bin small)
  have scale : a / 2 * (2 : ℕ) ^ (i.rev.val + 1) = 2 ^ t * a / (2 ^ i.val : ℕ) := by
    rw [show (2 : ℝ) ^ t = 2 ^ (i.rev.val + i.val) from congrArg _ (by rw [Fin.val_rev]; omega), eq_div_iff (by positivity)]
    push_cast
    ring
  rw [bin, ← natCast_div_two_pow, ← Nat.floor_div_natCast, ← scale]
  exact ZMod.natCast_mod _ 2

/-- Truncating `N` numbers to `t` digits changes a signed sum by at most `N / 2 ^ t`. -/
theorem abs_combination_le (x : Fin N → Coeff 1) {a : Fin N → ℝ} (nonneg : ∀ i, 0 ≤ a i) {d : ℕ}
    (truncated : (∑ i, (x i).val * ⌊2 ^ t * a i⌋₊).natAbs ≤ d) : |combination x a| ≤ (d + N) / 2 ^ t := by
  have main : |∑ i, ((x i).val : ℝ) * ⌊2 ^ t * a i⌋₊| ≤ d := by
    have : |∑ i, (x i).val * ⌊2 ^ t * a i⌋₊| ≤ (d : ℤ) := abs_le.2 (by omega)
    exact_mod_cast this
  have term (i : Fin N) : |((x i).val : ℝ) * (2 ^ t * a i - ⌊2 ^ t * a i⌋₊)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (by exact_mod_cast (x i).abs_val_le) (abs_nonneg _)
      (Nat.abs_sub_floor_le (mul_nonneg (by positivity) (nonneg i)))
  have rest := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => term i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at rest
  have positive : (0 : ℝ) < 2 ^ t := by positivity
  rw [le_div_iff₀ positive, ← abs_of_pos positive, ← abs_mul]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans (add_le_add main rest))
  rw [combination, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem hasCirc_numberOf {X : Type} [Bits X] {m q s : ℕ} [NeZero q] {f : X → Str (t + 1)} (hq : q ≤ 2 ^ m) (ht : t < m)
    (hf : HasCirc f s) : HasCirc (fun x => (numberOf (f x) : ZMod q)) (s + opCost m) := by
  have reverse : IsProj fun (d : Str (t + 1)) (i : Fin (t + 1)) => d i.rev := by fun_prop
  exact ((hasCirc_num_cast (t := t + 1) hq ht).comp (reverse.comp_circ hf)).mono (add_comm _ _).le

/-- A circuit may ignore further digits. -/
theorem hasQCirc_more_digits {G : Set QGate} {Y : Type} [Bits Y] {A : (Fin N → Str t) → Law Y} {s t' : ℕ}
    (h : HasQCirc G .classical A s) (le : t ≤ t') :
    HasQCirc G .classical (fun d : Fin N → Str t' => A fun i j => d i (j.castLE le)) s :=
  h.restrict _ (fun p => ⟨p.1, p.2.1.castLE le, ()⟩) (by
    rintro ⟨i, j, ⟨⟩⟩ ⟨i', j', ⟨⟩⟩ same
    obtain rfl : i = i' := congrArg (·.1) same
    obtain rfl : j = j' := Fin.ext (congrArg (·.2.1.val) same)
    rfl) fun _ _ => rfl

theorem CanBalance.mono {t' s s' : ℕ} {δ δ' p p' : ℝ} (h : CanBalance N t s δ p) (ht : t ≤ t') (hs : s ≤ s') (hδ : δ ≤ δ')
    (hp : p' ≤ p) : CanBalance N t' s' δ' p' := by
  obtain ⟨A, size, succeeds⟩ := h
  exact ⟨_, hasQCirc_more_digits (size.mono hs) ht, fun a ha =>
    hp.trans ((succeeds a ha).trans (Law.pr_mono _ fun x hx => ⟨hx.1, hx.2.trans hδ⟩))⟩

end NumberPartitioning
