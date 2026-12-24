import CliqueCounting.Background.Bilinear
import CliqueCounting.Model.Products

/-!
# Fast matrix multiplication in a model

A bilinear algorithm of fixed size is applied recursively. A model has no loops, so we take a constant fraction of the levels of
the recursion in one step, with the Kronecker power of the coefficients. Each such step lowers the exponent by a fixed amount, and
finitely many steps lead from the schoolbook method to any exponent above that of the bilinear algorithm.
-/

namespace CliqueCounting.Model

open Complexity.WordRAM Finset
open Fintype (card)

variable {α : ℝ} {R : ℕ → Type} [∀ n, CommRing (R n)] {M : Model α R} {C : Type} [CommRing C]

/-- Applying a bilinear algorithm to block matrices: combine blocks, multiply the combinations, and combine the results. -/
theorem Product.bilinear {B S P I : ℕ → Type} [∀ n, Stored (B n)] [∀ n, Stored (S n)] [∀ n, Stored (P n)] [∀ n, Stored (I n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (S n)] [∀ n, Fintype (P n)] [∀ n, Fintype (I n)] [∀ n, DecidableEq (S n)]
    [∀ n, Nonempty (S n)] [∀ n, Nonempty (P n)] (h : M.Product (fun n => B n × P n) I I I) (A : ∀ n, Bilinear (R n) (S n) (P n))
    (left : M.Has₂ fun n => (A n).left) (right : M.Has₂ fun n => (A n).right) (out : M.Has₂ fun n => (A n).out)
    (divide : ∀ f : ∀ n, B n × (S n × I n) × S n × I n → R n, (M.Has fun n p => (A n).scale * f n p) → M.Has f)
    (hB : Listed (time α) B) (hS : Listed (time α) S) (hP : Listed (time α) P) (hI : Listed (time α) I)
    (cost : IsBigOPow (fun n => (card (B n) * (card (P n) * (card (I n) * card (S n)) ^ 2) : ℕ)) α) :
    M.Product B (fun n => S n × I n) (fun n => S n × I n) fun n => S n × I n := by
  intro f g hf hg
  have cost₁ : IsBigOPow (fun n => (card ((B n × P n) × I n × I n) * card (S n × S n) : ℕ)) α :=
    cost.of_nat_le fun n => le_of_eq (by simp only [Fintype.card_prod]; ring)
  have cost₂ : IsBigOPow (fun n => (card (B n × (S n × I n) × S n × I n) * card (P n) : ℕ)) α :=
    cost.of_nat_le fun n => le_of_eq (by simp only [Fintype.card_prod]; ring)
  have combine {c : ∀ n, P n → S n × S n → R n} {f : ∀ n, B n → S n × I n → S n × I n → R n} (hc : M.Has₂ c) (hf : M.Has₃ f) :
      M.Has₃ fun n (t : B n × P n) i j => ∑ x, c n t.2 x * f n t.1 (x.1, i) (x.2, j) :=
    M.has_sum (I := fun n => (B n × P n) × I n × I n) (J := fun n => S n × S n)
      (f := fun n p => c n p.1.1.2 p.2 * f n p.1.1.1 (p.2.1, p.1.2.1) (p.2.2, p.1.2.2)) ((hB.prod hP).prod (hI.prod hI)) (hS.prod hS)
      (cost₁.of_nat_le fun _ => Nat.le_mul_of_pos_right _ Fintype.card_pos) cost₁ (.mul hc.entry hf.entry)
  have products := h _ _ (combine left hf) (combine right hg)
  refine divide _ ((M.has_sum (hB.prod ((hS.prod hI).prod (hS.prod hI))) hP
    (cost₂.of_nat_le fun _ => Nat.le_mul_of_pos_right _ Fintype.card_pos) cost₂
    ((out.entry (i := fun _ p => p.2) (j := fun _ p => (p.1.2.2.1, p.1.2.1.1))).mul
      (products.entry (i := fun _ p => (p.1.1, p.2)) (j := fun _ p => p.1.2.1.2) (k := fun _ p => p.1.2.2.2)))).congr
    fun n ⟨b, i, k⟩ => ?_)
  exact ((A n).blocks (fun x j => f n b (x.1, i.2) (x.2, j)) (fun y j => g n b (y.1, j) (y.2, k.2)) i.1 k.1).symm

/-- The model can use constants from the ring `C`: it has the products of logarithmically many of them, and it can divide by
such a power of `d` when there is no remainder. -/
structure HasConstants (M : Model α R) (ι : ∀ n, C →+* R n) (d : C) : Prop where
  coefficients {b r : ℕ} (c : Matrix (Fin r) (Fin b × Fin b) C) {k : ℕ → ℕ} : Short (time α) k →
    M.Has₂ fun n t x => ι n (kronecker (k n) c t x)
  divide {I : ℕ → Type} [∀ n, Stored (I n)] {k : ℕ → ℕ} : Short (time α) k →
    ∀ f : ∀ n, I n → R n, (M.Has fun n i => ι n (d ^ k n) * f n i) → M.Has f

/-- The two costs of one step. A product of order `N` becomes `p ≤ w ^ ρ` products of order `N' ≈ N / w`, where `w ≈ N ^ (1 / c)`. -/
private theorem step_costs {N N' w p b ρ τ σ Δ : ℝ} {c : ℕ} (hN' : 0 < N') (hw : 1 ≤ w) (hb : 0 ≤ b) (hp : p ≤ w ^ ρ)
    (lower : w ^ c ≤ N) (upper : N' ≤ (b * w) ^ c) (round : N' * w ≤ 2 * N) (hΔ : 0 ≤ Δ) (gain : c * Δ = τ - ρ)
    (hc : ρ ≤ c * (τ - 2)) (hτ : 2 ≤ τ) (hσ : τ ≤ σ) :
    p * N' ^ (σ + Δ) ≤ b ^ (τ - ρ) * 2 ^ σ * N ^ σ ∧ p * (N' * w) ^ 2 ≤ 4 * N ^ σ := by
  have pos := one_pos.trans_le hw
  have hN := (one_le_pow₀ hw).trans lower
  constructor
  · calc p * N' ^ (σ + Δ) ≤ w ^ ρ * (N' ^ σ * ((b * w) ^ c) ^ Δ) := by rw [Real.rpow_add hN']; gcongr
      _ = b ^ (τ - ρ) * (N' ^ σ * w ^ τ) := by
        rw [← Real.rpow_natCast_mul (by positivity), gain, Real.mul_rpow hb pos.le, Real.rpow_sub pos]
        field_simp
      _ ≤ b ^ (τ - ρ) * (N' * w) ^ σ := by
        rw [Real.mul_rpow hN'.le pos.le]
        have := Real.rpow_le_rpow_of_exponent_le hw hσ
        gcongr _ * (_ * ?_)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.mul_rpow zero_le_two (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) round (by linarith)) (Real.rpow_nonneg hb _)
  · have : p ≤ N ^ (σ - 2) := calc
      p ≤ w ^ (c * (τ - 2)) := hp.trans (Real.rpow_le_rpow_of_exponent_le hw hc)
      _ ≤ N ^ (τ - 2) := Real.rpow_natCast_mul pos.le .. ▸ Real.rpow_le_rpow (by positivity) lower (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    calc p * (N' * w) ^ 2 ≤ N ^ (σ - 2) * (2 * N) ^ 2 := by gcongr
      _ = _ := by rw [Real.rpow_sub (by linarith), Real.rpow_two]; field_simp; norm_num

variable {ι : ∀ n, C →+* R n} {b r : ℕ} (A : Bilinear C (Fin b) (Fin r)) (constants : M.HasConstants ι A.scale) (hb : 1 < b)
  (hr : 0 < r)
include constants hb hr

/-- A fraction `1 / c` of the levels of the recursion lowers the exponent by `Δ`. -/
theorem Multiplies.improve {ρ τ σ Δ : ℝ} {c : ℕ} (h : M.Multiplies (σ + Δ)) (rank : r = (b : ℝ) ^ ρ) (hΔ : 0 ≤ Δ) (pos : 0 < c)
    (gain : c * Δ = τ - ρ) (hc : ρ ≤ c * (τ - 2)) (hτ : 2 ≤ τ) (hσ : τ ≤ σ) : M.Multiplies σ := by
  intro B _ _ N hB hN nonzero cost
  have : Nonempty (Fin b) := ⟨⟨1, hb⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have base := Nat.one_lt_pow pos.ne' hb
  obtain ⟨k, hk, lower, upper⟩ : ∃ k, Short (time α) k ∧ (∀ n, (b ^ k n) ^ c ≤ N n) ∧ ∀ n, N n < (b * b ^ k n) ^ c :=
    ⟨_, .log base hN, fun n => by rw [pow_right_comm]; exact Nat.pow_log_le_self _ (nonzero n).ne',
      fun n => by rw [← pow_succ', pow_right_comm]; exact Nat.lt_pow_succ_log_self base _⟩
  have costs (n) := step_costs (N := N n) (N' := (N n / b ^ k n + 1 : ℕ)) (w := (b ^ k n : ℕ)) (p := (r ^ k n : ℕ)) (b := b)
    (Nat.cast_pos.2 (Nat.succ_pos _)) (by exact_mod_cast Nat.one_le_pow _ _ hb.le) b.cast_nonneg
    (by rw [Nat.cast_pow, Nat.cast_pow, rank, ← Real.rpow_natCast_mul b.cast_nonneg, mul_comm, Real.rpow_mul_natCast b.cast_nonneg])
    (by exact_mod_cast lower n) (by exact_mod_cast Nat.succ_le_of_lt ((Nat.div_le_self ..).trans_lt (upper n)))
    (by exact_mod_cast round_le ((Nat.le_self_pow pos.ne' _).trans (lower n))) hΔ gain hc hτ hσ
  have hN' : Fast (time α) fun n => N n / b ^ k n + 1 := (hN.divNat (hk.fast_pow b)).addNat (.const 1)
  have smaller := h (hB.prod (.words hk r)) hN' (fun _ => Nat.succ_pos _)
    (cost.of_le_mul (b ^ (τ - ρ) * 2 ^ σ) fun n => by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_left (costs n).1 (card (B n)).cast_nonneg])
  have padded := (Listed.fin hN).embeds ((Listed.words hk b).prod (.fin hN')) fun n => by
    simpa [mul_comm] using le_round (N n) (Nat.pow_pos (n := k n) hb.le)
  refine .pad (smaller.bilinear (fun n => (A.pow (k n)).map (ι n)) (constants.coefficients _ hk) (constants.coefficients _ hk)
    (constants.coefficients _ hk) (constants.divide hk) hB (.words hk b) (.words hk r) (.fin hN')
    (cost.of_le_mul 4 fun n => ?_)) padded padded padded
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow _ 2]
  linarith [mul_le_mul_of_nonneg_left (costs n).2 (card (B n)).cast_nonneg]

/-- **A bilinear algorithm with `r < b ^ τ` products for `b × b` matrices gives the exponent `τ`.** -/
theorem multiplies_of_bilinear {τ : ℝ} (hτ : 2 < τ) (few : r < (b : ℝ) ^ τ) : M.Multiplies τ := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨ρ, rank⟩ : ∃ ρ : ℝ, r = (b : ℝ) ^ ρ := ⟨_, (Real.rpow_logb (one_pos.trans hb') hb'.ne' (Nat.cast_pos.2 hr)).symm⟩
  have lt : ρ < τ := (Real.rpow_lt_rpow_left_iff hb').1 (rank ▸ few)
  obtain ⟨c, hc⟩ := exists_nat_gt (max 0 (ρ / (τ - 2)))
  obtain ⟨pos, hc⟩ := max_lt_iff.1 hc
  have hΔ := div_pos (sub_pos.2 lt) pos
  have descend (t : ℕ) : M.Multiplies (τ + t * ((τ - ρ) / c)) → M.Multiplies τ := by
    induction t with
    | zero => simp
    | succ t ih =>
      exact fun h => ih ((h.mono (by push_cast; linarith)).improve A constants hb hr rank hΔ.le (Nat.cast_pos.1 pos)
        (mul_div_cancel₀ _ pos.ne') ((div_le_iff₀ (sub_pos.2 hτ)).1 hc.le) hτ.le
        (le_add_of_nonneg_right (mul_nonneg t.cast_nonneg hΔ.le)))
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ((τ - ρ) / c))
  exact descend t (M.multiplies_three.mono (by linarith [(div_lt_iff₀ hΔ).1 ht]))

end CliqueCounting.Model
