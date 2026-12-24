import SumsOfProducts.Referee.Digits
import Shared.Complexity.Math.Counting

/-!
# Short exposing maps (Lemma 7.3)

Listing all products of a bit of `x` and a bit of `y` would square the length of the digest. Instead, read `x` and `y`
as polynomials in `q` variables, of degree below `N = 2 ^ b` in each, and list the coefficients of `y` times a few
derivatives of `x`. Such a product has only `2 ^ q` times as many coefficients as a factor.

The paper lets `N` grow slowly, and gets better bounds than Lemma 7.8 needs. Here `N` is a large constant, and the
losses are an arbitrarily small power of the length.
-/

noncomputable section

namespace SumsOfProducts.Referee

open MvPolynomial Finset Filter

variable {Ω I J : Type} [Fintype I] [Fintype J] {q N : ℕ}

/-- The string `x` as a polynomial, with the bit `i` at the exponents `e i`. -/
def toPoly (e : I → Fin q → Fin N) (x : I → Ω → 𝔽₂) (ω : Ω) : Poly q :=
  ∑ i, x i ω • monomial (exponents (e i)) (1 : 𝔽₂)

theorem toPoly_mem_box (e : I → Fin q → Fin N) (x : I → Ω → 𝔽₂) (ω : Ω) : toPoly e x ω ∈ box q N :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (monomial_mem_box _)

theorem coeff_toPoly (e : I ↪ (Fin q → Fin N)) (x : I → Ω → 𝔽₂) (i : I) (ω : Ω) :
    (toPoly e x ω).coeff (exponents (e i)) = x i ω := by
  classical
  simp [toPoly, coeff_sum, exponents_inj]

/-- An output of the map is given by a set of at most `h` variables for each digit, and by a monomial. -/
abbrev Output (q b h : ℕ) := (Fin b → {T : Finset (Fin q) // #T ≤ h}) × (Fin q → Fin (2 * 2 ^ b))

variable {b : ℕ} (eI : I ↪ (Fin q → Fin (2 ^ b))) (eJ : J ↪ (Fin q → Fin (2 ^ b)))

/-- The map that lists the coefficients of `y` times the derivatives of `x` that have order at most `h` at every
digit. -/
def shortMap (h : ℕ) (o : Output q b h) (i : I) (j : J) : 𝔽₂ :=
  (monomial (exponents (eJ j)) 1 * digitDerivs b (fun k => (o.1 k).1) (monomial (exponents (eI i)) 1)).coeff (exponents o.2)

theorem bilinear_shortMap {h : ℕ} (x : I → Ω → 𝔽₂) (y : J → Ω → 𝔽₂) (o : Output q b h) (ω : Ω) :
    bilinear (shortMap eI eJ h) x y o ω =
      (toPoly eJ y ω * digitDerivs b (fun k => (o.1 k).1) (toPoly eI x ω)).coeff (exponents o.2) := by
  rw [toPoly, toPoly, map_sum, sum_mul_sum, sum_comm]
  simp only [bilinear, shortMap, map_smul, smul_mul_smul_comm, coeff_sum, coeff_smul, Finset.sum_apply, Pi.smul_apply,
    Pi.mul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem exposing_shortMap {κ γ : ℕ} (κ_pos : 0 < κ) (large : ((2 ^ (b + 2)) ^ (q / κ)) ^ b < γ) :
    Exposing γ (shortMap eI eJ (2 * 2 ^ b * (2 ^ κ * κ))) := by
  classical
  intro Ω x y w i S size
  let B := shortMap eI eJ (2 * 2 ^ b * (2 ^ κ * κ))
  let s := scene B x y w
  let Y : s.Carriers q (2 ^ b) := ⟨fun _ => toPoly eJ y, eJ,
    fun _ => sum_smul_mem_coeffsIn (V := s.linear) (g := y) (fun j => Submodule.subset_span ⟨j, rfl⟩) _,
    fun _ => toPoly_mem_box eJ y, coeff_toPoly eJ y⟩
  -- an output is a masked output plus its mask, so the listed polynomials are good
  have output (o) : bilinear B x y o ∈ s.visible ⊔ s.low 0 := by
    rw [← add_sub_cancel_left (w o) (bilinear B x y o)]
    exact Submodule.sub_mem_sup (subset_determined (.inr ⟨o, rfl⟩))
      (Scene.hidden_le_low (subset_determined (.inr ⟨o, rfl⟩)))
  have listed (T : Fin b → Finset (Fin q)) (bounded : ∀ k, #(T k) ≤ 2 * 2 ^ b * (2 ^ κ * κ)) :
      (fun ω => toPoly eJ y ω * digitDerivs b T (toPoly eI x ω)) ∈ coeffsIn q (s.visible ⊔ s.low 0) := by
    convert sum_smul_mem_coeffsIn (fun a => output (fun k => ⟨T k, bounded k⟩, a))
      (fun a => monomial (exponents a) 1) using 1
    funext ω
    simp only [B, bilinear_shortMap]
    exact eq_sum_of_mem_box
      (mul_mem_box (toPoly_mem_box eJ y ω) (digitDerivs_mem_box T _ (toPoly_mem_box eI x ω)) (by omega))
  obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by omega)
  have product := Scene.good_mono (d' := γ - 1) (by omega) <|
    Scene.all_digits κ_pos b Nat.one_pos Y (toPoly_mem_box eI x) (fun _ T bounded m hm =>
      smul_mem_coeffsIn (Scene.linear_pow_le hm) (listed T bounded) ((mul_comm _ _).trans_le Scene.sup_mul_polys_le))
      j (exponents (eI i))
  have others : ∏ j' ∈ S.erase j, y j' ∈ s.linear ^ (γ - 1) := by
    rw [← size, ← card_erase_of_mem hj, ← prod_const]
    exact Submodule.prod_mem_prod fun j' _ => Submodule.subset_span ⟨j', rfl⟩
  convert comp_mem_of_mem_coeffsIn (U := s.visible ⊔ s.low (γ - 1)) (lcoeff 𝔽₂ 0) (product _ others)
    (fun g hg r => by simpa only [Pi.smul_def, smul_eq_mul, mul_comm r] using Submodule.smul_mem _ r hg) using 1
  funext ω
  simp only [← mul_prod_erase S y hj, coeff_toPoly, lcoeff_apply, coeff_smul, coeff_zero_one, smul_eq_mul, Pi.mul_apply,
    s, scene]
  ring

theorem card_output_le (q b h : ℕ) : Fintype.card (Output q b h) ≤ (q + 1) ^ (h * b) * (2 * 2 ^ b) ^ q := by
  have small : Fintype.card {T : Finset (Fin q) // #T ≤ h} ≤ (q + 1) ^ h := by
    simpa [Fintype.card_subtype] using Complexity.card_filter_powerset_card_le (univ : Finset (Fin q)) h
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small b)

theorem eventually_pow_lt_two_pow (k : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ k < 2 ^ n := by
  have limit := tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two
  filter_upwards [limit.eventually (gt_mem_nhds zero_lt_one)] with n h
  exact_mod_cast (div_lt_one (by positivity)).1 h

/-- **Lemma 7.3.** Strings of `n ≤ u ^ A` bits have a `u`-exposing map with `n u` outputs. -/
theorem exists_short_exposing (A : ℕ) : ∀ᶠ u : ℕ in atTop, ∀ (n : ℕ) (I J : Type) [Fintype I] [Fintype J],
    0 < n → n ≤ u ^ A → Fintype.card I ≤ n → Fintype.card J ≤ n →
    ∃ (O : Type) (_ : Fintype O) (B : O → I → J → 𝔽₂), Fintype.card O ≤ n * u ∧ Exposing u B := by
  obtain ⟨b, hb⟩ : ∃ b, b = 4 * (A + 1) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 2) * b := ⟨_, rfl⟩
  obtain ⟨q₀, few_sets⟩ := eventually_atTop.1 (eventually_pow_lt_two_pow (2 * (2 * 2 ^ b * (2 ^ κ * κ) * b)))
  obtain ⟨C, hC⟩ : ∃ C, C = (4 * 2 ^ b) ^ (q₀ + 2) := ⟨_, rfl⟩
  filter_upwards [eventually_gt_atTop (C ^ 2)] with u large n I J _ _ pos short hI hJ
  -- there are `r = log_N n` variables, and a constant number more
  obtain ⟨r, lower, upper⟩ : ∃ r, (2 ^ b) ^ r ≤ n ∧ n < (2 ^ b) ^ (r + 1) :=
    ⟨_, Nat.pow_log_le_self _ pos.ne', Nat.lt_pow_succ_log_self (Nat.one_lt_two_pow (by omega)) n⟩
  obtain ⟨q, hq⟩ : ∃ q, q = q₀ + 2 + r := ⟨_, rfl⟩
  have loss : C * 4 ^ r ≤ u := by
    have : (4 ^ r) ^ 2 ≤ u := (Nat.pow_le_pow_iff_left A.succ_ne_zero).1 <|
      calc ((4 ^ r) ^ 2) ^ (A + 1) = (2 ^ b) ^ r := by
            rw [show 4 ^ r = (2 ^ 2) ^ r from rfl]; simp only [← pow_mul]; rw [hb]; congr 1; ring
        _ ≤ u ^ (A + 1) := (lower.trans short).trans (Nat.pow_le_pow_right (by omega) A.le_succ)
    refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
    rw [mul_pow, sq u]
    exact Nat.mul_le_mul large.le this
  have room : n ≤ Fintype.card (Fin q → Fin (2 ^ b)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact upper.le.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  obtain ⟨eI⟩ := Function.Embedding.nonempty_of_card_le (hI.trans room)
  obtain ⟨eJ⟩ := Function.Embedding.nonempty_of_card_le (hJ.trans room)
  refine ⟨_, inferInstance, _, (card_output_le q b _).trans ?_,
    exposing_shortMap eI eJ (κ := κ) (by rw [hκ, hb]; positivity) ?_⟩
  · calc _ ≤ 2 ^ q * (2 * 2 ^ b) ^ q := Nat.mul_le_mul_right _ <|
          le_trans (by rw [pow_mul q]; exact Nat.pow_le_pow_left (by nlinarith only [hq]) _) (few_sets q (by omega)).le
      _ = C * 4 ^ r * (2 ^ b) ^ r := by
        rw [← mul_pow, ← mul_assoc, show 2 * 2 = 4 from rfl, hq, pow_add, hC, mul_assoc _ (4 ^ r), ← mul_pow 4]
      _ ≤ n * u := (Nat.mul_le_mul loss lower).trans_eq (mul_comm u n)
  · calc _ = 2 ^ (κ * (q / κ)) := by rw [← pow_mul, ← pow_mul, mul_comm (q / κ), ← mul_assoc, ← hκ]
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le q κ)
      _ < 4 ^ q := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ C * 4 ^ r := by
        rw [hq, pow_add, hC]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 4 (by positivity)) _)
      _ ≤ u := loss

end SumsOfProducts.Referee
