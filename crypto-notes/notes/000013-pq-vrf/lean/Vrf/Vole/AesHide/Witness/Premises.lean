import Vrf.Vole.AesHide.Statement.Meaning
import Vrf.Vole.AesHide.Proof.Stuck
import Vrf.Vole.AesHide.Proof.Figures
import Vrf.Vole.Gadget.Main
/-! # The premises hold at the crate's sets, and the level of the bound -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Fintype Nizk Polynomial
attribute [local irreducible] List.finRange

def toGf : Blk ≃ₗ[F2] Math.Gf 128 := .ofFinrankEq _ _ (by
  have := Module.card_eq_pow_finrank (K := F2) (V := Math.Gf 128)
  rw [Math.Gf.card, ZMod.card] at this
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact Nat.pow_right_injective le_rfl this)
/-- One statement: the first bit of the tail is the product of the first two bits of the offset. -/
@[reducible] def sample' (τ b c : ℕ) : Params where
  G := Crt.even τ b
  tl := 712
  c := c
  dm := 8
  nq := 904
  nh := 1280
  thr := 2 ^ (b - 64) / 9
  St := Unit
  Y := Unit
  Lane := (Crt.even τ b).Leaves (Bits (Fin c))
  quad _ _ x := x (.inr 0) + x (.inl 0) * x (.inl 1)
  high _ _ _ := 0
  shown := id
  toK := toGf
  eno e := Fintype.equivFin _ e
  sno := Fin.castLE (Nat.sub_le ..)
  lane f _ := f
theorem quad_deg {K ι : Type} [Field K] (a b c : ι) : LineDeg 2 fun x : ι → K => x a + x b * x c := fun w v =>
  ⟨C (w a) + C (v a) * X + (C (w b) + C (v b) * X) * (C (w c) + C (v c) * X), by compute_degree, fun t => by
    simp only [eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem card_E (τ b : ℕ) : card (Crt.even τ b).E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
theorem premises_at (τ b c : ℕ) (h : (τ, b) ∈ Crt.sets) (h1 : τ ≤ 20) (h2 : ∀ i, Crt.depth τ b i - 1 < 22) (h3 : c ≤ 256) (h4 : 0 < b) :
    let P := sample' τ b c
    Finite P.St ∧ Finite P.Y ∧ Finite P.Lane ∧ P.Ok ∧ P.G.Exact ∧ P.R.Graded (P.dm + 1) ∧ 2 ≤ Nat.card P.G.Chal ∧
      ∃ s : P.St, (∀ δ, ∃ w, True' s w ∧ w ∘ .inl = δ) ∧ ∃ w, ¬ True' s w := by
  refine ⟨inferInstance, inferInstance, inferInstance, ⟨h1, h2, fun _ => trivial, (by decide : 8 + 4 ≤ 128), h3,
    fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e), fun e => (Fintype.equivFin _ e).2.trans ((card_E τ b).trans_lt (by decide)),
    Fin.castLE_injective (Nat.sub_le ..), fun _ _ e => congrFun e 0, (by decide : 4 * (128 + 712 + 8 + 4 + 904) + 1280 ≤ 2 ^ 20)⟩, (Crt.exact_sets _ h).1, ⟨fun _ _ _ w v => ?_, fun _ _ _ _ _ _ => ⟨0, by simp, fun _ => ?_⟩⟩,
    ?_, (), fun δ => ⟨Sum.elim δ fun _ => δ 0 * δ 1, fun _ => ⟨fun _ => ?_, fun _ _ _ => rfl⟩, rfl⟩, Sum.elim 0 1, fun e => ?_⟩
  · exact quad_deg (.inl (.inr 0)) (.inl (.inl 0)) (.inl (.inl 1)) w v
  · exact eval_zero.symm
  · rw [(Crt.exact_sets _ h).2.2.1]
    exact Nat.le_self_pow h4.ne' 2
  · show algebraMap F2 (Math.Gf 128) (δ 0 * δ 1) + algebraMap F2 _ (δ 0) * algebraMap F2 _ (δ 1) = 0
    rw [map_mul, CharTwo.add_self_eq_zero]
  · have : algebraMap F2 (Math.Gf 128) 1 + algebraMap F2 _ 0 * algebraMap F2 _ 0 = 0 := (e Empty.elim).1 (0 : Fin 904)
    rw [map_one, map_zero, mul_zero, add_zero] at this
    exact one_ne_zero this
theorem premises : Premises := by
  have k (τ b c) : keys (sample' τ b c) = ∑ i : Fin τ, (Crt.depth τ b i - 1 + (c + 712 + 12 * (Crt.depth τ b i - 1 + 1) + 127) / 128 + 1) + 624 := by
    rw [keys, card_E]; rfl
  have n (τ b c) : nvHide (sample' τ b c) = ∑ i : Fin τ, 2 ^ (Crt.depth τ b i - 1 + 2) *
      ((c + 712 + 12 * (Crt.depth τ b i - 1 + 1) + 127) / 128 + 2) + 4 * 312 + 4 * (128 + 712 + 8 + 904) + 1280 + keys (sample' τ b c) + 16 := by
    rw [nvHide, card_E]; rfl
  have f : ∀ x ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], (x.1, x.2.1) ∈ Crt.sets ∧ x.1 ≤ 20 ∧
      (∀ i, Crt.depth x.1 x.2.1 i - 1 < 22) ∧ x.2.2 ≤ 256 ∧ 0 < x.2.1 ∧ keys (sample' x.1 x.2.1 x.2.2) ≤ 2 ^ 10 ∧
      nvHide (sample' x.1 x.2.1 x.2.2) ≤ 2 ^ 24 := by
    simp only [n, k]; decide +kernel
  intro x hx
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := f x hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := premises_at x.1 x.2.1 x.2.2 f1 f2 f3 f4 f5
  exact ⟨sample' x.1 x.2.1 x.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, a1, a2, a3, a4, a5, a6, f6, f7,
    a7.trans_eq (@Nat.card_eq_fintype_card _ (_)), a8⟩

theorem pow_small {x : ℝ} (h : 1 / 2 ^ 25 ≤ x) (h1 : x ≤ 1) (k : ℕ) (hk : k = 2 ^ 32) : (1 - x) ^ k ≤ 1 / 2 ^ 128 := by
  calc _ ≤ Real.exp (-x) ^ k := pow_le_pow_left₀ (sub_nonneg.2 h1) (by linarith [Real.add_one_le_exp (-x)]) _
    _ ≤ Real.exp (128 * -1) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (k : ℝ) = 2 ^ 32 := by rw [hk]; norm_num
      rw [this]; linarith
    _ ≤ _ := by
      rw [show (128 : ℝ) = (128 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_neg, ← one_div_pow, one_div]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp 1])) _
theorem level : Level := fun P q hk hn hc lo hi hq => by
  have a : crowd P 2 (2 ^ 64) ≤ 1 / 2 ^ 36 := (crowdFigure P hk).trans_eq (by
    rw [show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  have c : (2 : ℝ) ≤ card P.G.Chal := by exact_mod_cast hc
  have l : (2 : ℝ) ^ 41 ≤ P.thr := by exact_mod_cast lo
  have u : (P.thr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  have c1 : 1 / (card P.G.Chal : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two c
  have c0 : 0 ≤ 1 / (card P.G.Chal : ℝ) := by positivity
  have b : (faker P).stuck ≤ 1 / 2 ^ 128 := (stuck_le P hi (by omega) _ rfl).trans (pow_small (by nlinarith) (by nlinarith) _ rfl)
  have k : (keys P : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hk
  have n : (nvHide P : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  simp only [hideErr, Nat.cast_pow, Nat.cast_ofNat]
  linarith
theorem level₂ : Level₂ := fun P q hk hn hc lo hi hq => by
  have n : (nvHide P : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ nvHide P := by positivity
  have q' : (q : ℝ) ≤ 2 ^ 126 := by exact_mod_cast hq
  have q0 : (0 : ℝ) ≤ q := by positivity
  have c : crowd P 2 (2 ^ 64) ≤ 1 / 2 ^ 36 := (crowdFigure P hk).trans_eq (by
    rw [show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
  have c' : (2 : ℝ) ≤ card P.G.Chal := by exact_mod_cast hc
  have l : (2 : ℝ) ^ 41 ≤ P.thr := by exact_mod_cast lo
  have u : (P.thr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  have c1 : 1 / (card P.G.Chal : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two c'
  have c0 : 0 ≤ 1 / (card P.G.Chal : ℝ) := by positivity
  have b : (faker P).stuck ≤ 1 / 2 ^ 128 := (stuck_le P hi (by omega) _ rfl).trans (pow_small (by nlinarith) (by nlinarith) _ rfl)
  have k : (keys P : ℝ) ≤ 2 ^ 10 := by exact_mod_cast hk
  rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  simp only [hideErr₂, Nat.cast_pow, Nat.cast_ofNat]
  have m1 : (q : ℝ) * nvHide P ≤ 2 ^ 126 * 2 ^ 24 := mul_le_mul q' n n0 (by positivity)
  have m2 : (nvHide P : ℝ) * nvHide P ≤ 2 ^ 24 * 2 ^ 24 := mul_le_mul n n n0 (by positivity)
  have e : (2 * ((q : ℝ) + 3 * 2 ^ 64 * nvHide P) / 2 ^ 128) ^ 2 =
      (2 * q / 2 ^ 128) ^ 2 + 24 / 2 ^ 192 * (q * nvHide P) + 36 / 2 ^ 128 * (nvHide P * nvHide P) := by ring
  rw [e]; linarith
end Vrf.Vole.Cipher
