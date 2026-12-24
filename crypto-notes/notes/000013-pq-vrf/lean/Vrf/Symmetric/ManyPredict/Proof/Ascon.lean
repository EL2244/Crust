import Vrf.Symmetric.ManyPredict.Proof.Top
import Vrf.Symmetric.ManyIdeal.Proof.Ascon
/-! # Prediction for many owners of Ascon keys -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Ascon Qrom Fintype Symmetric.Ideal
open Vrf.Core hiding Played
open Keys (Key)
set_option exponentiation.threshold 6000

theorem reprobeAny {Q K A Pk : Type} {R : Q → Type} [Fintype A] [Nonempty A] {Seen : Pk → Type} (C : Keyed Q R K) {k} (h : k = C.keygen) (m see E g B) :
    (probedBy ((⟨C.PK, C.Key, C.In, C.Val, k, C.value, C.offset⟩ : Keyed Q R K).crowd m) (A := A) (Seen := Seen) see).chance E (System.predicts _ g) B =
      (probedBy (C.crowd m) see).chance E (System.predicts _ g) B := by subst h; rfl
theorem thickAny_le {n m : ℕ} {W : ℝ} (hn : n + m < 2 ^ 64) (W0 : 0 ≤ W) (hW : W ≤ 2 ^ 128) :
    ((2 ^ 320 : ℕ) : ℝ) * ((2 ^ 320 : ℕ) + m) * ((2 ^ 136 : ℕ) : ℝ) ^ (2 * (16 + 1)) / ((2 ^ 320 : ℕ).descFactorial (16 + 1) : ℕ) +
    ((2 ^ 320 : ℕ) : ℝ) * ((n + 1).choose (3 + 1) : ℕ) * (((2 ^ 136 : ℕ) : ℝ) / ((2 ^ 320 : ℕ) : ℝ)) ^ (3 + 1) + m.choose (4 + 1) / ((2 ^ 128 : ℕ) : ℝ) ^ 4 +
    W ^ (5 + 1) * (((2 ^ 136 : ℕ) : ℝ) / ((2 ^ 320 : ℕ) : ℝ)) ^ 5 ≤ 1 / 2 ^ 151 := by
  have hm : (m : ℝ) ≤ 2 ^ 64 := by exact_mod_cast (by omega : m ≤ 2 ^ 64)
  have c : ((n + 1).choose (3 + 1) : ℝ) ≤ (2 ^ 64) ^ (3 + 1) := by exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have c' : (m.choose (4 + 1) : ℝ) ≤ (2 ^ 64) ^ (4 + 1) := by exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have w : W ^ (5 + 1) ≤ (2 ^ 128) ^ (5 + 1) := by gcongr
  have d : ((2 : ℝ) ^ 319) ^ (16 + 1) ≤ ((2 ^ 320 : ℕ).descFactorial (16 + 1) : ℕ) := by
    exact_mod_cast (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_sub_le_descFactorial _ _)
  have a := div_le_div_of_nonneg_left (a := ((2 ^ 320 : ℕ) : ℝ) * ((2 ^ 320 : ℕ) + m) * ((2 ^ 136 : ℕ) : ℝ) ^ (2 * (16 + 1))) (by positivity) (by positivity) d
  generalize _ / (((2 ^ 320 : ℕ).descFactorial (16 + 1) : ℕ) : ℝ) = x at a ⊢
  generalize ((n + 1).choose (3 + 1) : ℝ) = C at c
  generalize (m.choose (4 + 1) : ℝ) = C' at c'
  generalize W ^ (5 + 1) = y at w
  norm_num at a c c' w ⊢
  linarith
theorem fat_nonneg {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (ν E f) : 0 ≤ M.fat ν E f := ENNReal.toReal_nonneg
theorem thickAny_nonneg {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) {m n T j r μ W} (h : 0 ≤ W) : 0 ≤ M.thickAny m n T j r μ W := by
  unfold Mode.thickAny; positivity
theorem figureAny {τ r W q : ℝ} {d h n m : ℕ} (q0 : 0 ≤ q) (t0 : 0 ≤ τ) (th : τ ≤ 1 / 2 ^ 150) (W0 : 0 ≤ W)
    (R : r + 3 * (n + m + 1) * loadAny ≤ (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61) {g : ℕ} (w : work q (max d (n + 2)) (h + g) ≤ W) :
    let μ := 2 * loadAny + τ
    (√(r + μ * (h + g) + 3 * (n + m + 1) * loadAny) + 2 * √(μ * q * d) + √(8 * loadAny * q * (n + 2))) ^ 2 ≤
      (√(8.2 * W / 2 ^ 128) + √((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61)) ^ 2 := by
  intro μ
  have em : μ = 2 * loadAny + τ := rfl
  clear_value μ
  have l0 : 0 < loadAny := by norm_num [loadAny]
  have s : √((h : ℝ) + g) + 2 * √(q * max (d : ℝ) (n + 2)) ≤ √W := Real.le_sqrt_of_sq_le w
  have m0 : 0 ≤ μ := by rw [em]; positivity
  have s1 : √(r + μ * (h + g) + 3 * (n + m + 1) * loadAny) ≤ √((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61) + √μ * √(h + g) := by
    rw [← Real.sqrt_mul m0]
    have a : 0 ≤ (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61 := by positivity
    have b : 0 ≤ μ * (h + g) := by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt a, Real.sq_sqrt b]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61))) (Real.sqrt_nonneg (μ * (h + g)))]
  have s2 : √(μ * q * d) ≤ √μ * √(q * max (d : ℝ) (n + 2)) := by
    rw [← Real.sqrt_mul m0, mul_assoc]; gcongr; exact le_max_left ..
  have s3 : √(8 * loadAny * q * (n + 2)) ≤ 2 * (√μ * √(q * max (d : ℝ) (n + 2))) := by
    rw [← Real.sqrt_mul m0, Keyed.Root.two_root, mul_assoc (8 * loadAny)]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by gcongr; exact le_max_right ..) (by positivity) (by positivity))
  have s4 : 2 * (√μ * √W) ≤ √(8.2 * W / 2 ^ 128) := by
    rw [← Real.sqrt_mul m0, Keyed.Root.two_root]
    have : 4 * μ ≤ 8.2 / 2 ^ 128 := by rw [em, loadAny]; linarith
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right this W0).trans_eq (by ring))
  have s5 := mul_le_mul_of_nonneg_left s (Real.sqrt_nonneg μ)
  have s6 := mul_nonneg (Real.sqrt_nonneg μ) (Real.sqrt_nonneg ((h : ℝ) + g))
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
theorem predictingAny128 (H : PredictingAny) : PredictingAny128 := by
  intro Z Z' V V' X In e E he h₁ h₂ hE m A Pk _ _ Seen _ see S B c q d h q' d' u n g W t b1 b2 b3 hn w w' hW hf
  let S' := probedBy ((mode X In e).keyed.crowd m) see
  have k (x) : S.mark x = S'.mark x ∧ onP (S := S) x = Mode.onP (S := S') x ∧ onChecksAny x = (mode X In e).onChecksAny x ∧
      requests (S := S) x = Mode.requests (S := S') x := by
    rcases x with ((((_ | _ | _) | _) | _) | _) | _ | a | _ | _
    all_goals first | exact a.elim | exact ⟨rfl, rfl, rfl, rfl⟩
  rw [funext fun c => (k c).1] at b1 b2
  rw [funext fun c => (k c).2.1] at b1; rw [funext fun c => (k c).2.2.1] at b2; rw [funext fun c => (k c).2.2.2] at b3
  have a : card (mode X In e).X = 2 ^ 320 := card_block
  have b : card (mode X In e).Key = 2 ^ 136 := Keys.card_selfKey
  have n' : (n : ℝ) + m + 1 ≤ 2 ^ 64 := by exact_mod_cast hn
  have n0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); have m0 := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have := H _ _ _ _ _ (mode X In e) _ E m _ _ _ _ _ (mode_ok In he h₁ h₂) (mode_apart In) hE (loadsAny In) (by rw [b]; norm_num) A Pk Seen see
    B c q d h q' d' u n g 16 3 4 5 _ t (by
      have k : (Nat.card maskHom.ker : ℝ) ≤ 256 := by exact_mod_cast mask_ker
      change (Nat.card (mode X In e).out.ker : ℝ) ≤ 256 at k
      have := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ n + 1 by linarith)
      rw [Mode.checkShare, b]; push_cast
      generalize ((n : ℝ) + 1) * Nat.card (mode X In e).out.ker = x at this
      linarith) (by rw [a]; norm_num) b1 b2 b3
  refine ((reprobeAny (mode X In e).keyed (keygen_eq In) m see _ g B).le.trans this).trans (add_le_add ?_ (by rw [card_block]; norm_num))
  set y := work q' d' (2 * u + g + m + 2 : ℕ)
  have y0 : 0 ≤ y := sq_nonneg _
  have f := mul_le_mul_of_nonneg_left ((fat_le In he h₁ h₂ hE).trans hf) m0
  have f' := mul_le_mul_of_nonneg_left hf m0
  have f0 : 0 ≤ m * (mode X In e).fat (law X In) E 2 := mul_nonneg m0 (fat_nonneg ..)
  have th : (mode X In e).thickAny m (n + 1) 16 3 4 5 y ≤ 1 / 2 ^ 151 := by
    rw [Mode.thickAny, a, b, show card (mode X In e).S = 2 ^ 128 by simp]; exact thickAny_le hn y0 (w'.trans hW)
  have t0 : 0 ≤ (mode X In e).thickAny m (n + 1) 16 3 4 5 y := thickAny_nonneg _ y0
  rw [max_eq_left (by norm_num [loadAny]), add_assoc (2 * loadAny)]
  refine figureAny (mul_nonneg c.cast_nonneg q.cast_nonneg) (add_nonneg t0 f0) (by linarith) (y0.trans w') ?_ w
  have z := badAny In he h₁ h₂ hE (n + 1) m y
  have c₁ := choose_le (n := n + 1) (by omega)
  have c₂ := choose_few (m := m) (by omega)
  have a4 : y ^ 4 / 2 ^ 552 ≤ (W / 2 ^ 138) ^ 4 := by rw [div_pow, ← pow_mul]; gcongr
  have a2 : y ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr; linarith
  rw [rareAny, rare] at z; rw [loadAny]
  push_cast at c₁
  linarith
end Vrf.Symmetric.AsconVrf
