import Mathlib
/-! Lemmas 1, 2 and 4 of notes/zero-knowledge/encrypted-run-proofs.md: output_lift (phase), short_pass_prob (fold) and ntt_lift_norm (trace). -/
open Finset
namespace EncryptedRunProofs.RelaxedPreimages
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section PhaseBound
variable {R A D : Type*} [CommRing R] [NormedCommRing A] [NormedAlgebra ℝ A] [Fintype D]

theorem nrm_nat (φ : R →+* A) (n : ℕ) (x : R) : ‖φ ((n : R) * x)‖ = n * ‖φ x‖ := by
  rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
  simp

/-- (z,r,u) is a preimage under the first three components of Psi_K of (ya, y0, y1). -/
def Pre (p P Q T : ℕ) (g K0 K1 z : D → R) (r0 r1 u0 u1 ya y0 y1 : R) : Prop :=
  (Q : R) ∣ (∑ i, g i * z i) - ya ∧
  (P * Q : R) ∣ (∑ i, K0 i * z i) - p * (r0 + T * u0) - y0 ∧
  (P * Q : R) ∣ (∑ i, K1 i * z i) - p * (r1 + T * u1) - y1

/-- algebraic half of output_lift: qP f' = P f + p(Σ E z - (r0 + T u0) + (r1 + T u1) s), with f' a lift of the output phase c0 - c1 s mod Q'. -/
theorem output_lift_alg (p P q Q' T : ℕ) (g K0 K1 E z : D → R) (s s' r0 r1 u0 u1 a b0 b1 c0 c1 f : R)
    (hK : ∀ i, (P * (Q' * q : ℕ) : R) ∣ K0 i - K1 i * s - (P * g i * s' + p * E i))
    (hpre : Pre p P (Q' * q) T g K0 K1 z r0 r1 u0 u1 a (q * P * c0 - P * b0) (q * P * c1 - P * b1))
    (hf : ((Q' * q : ℕ) : R) ∣ f - (b0 - b1 * s + a * s')) :
    ∃ f' : R, (Q' : R) ∣ f' - (c0 - c1 * s) ∧
      (q * P : R) * f' = P * f + p * ((∑ i, E i * z i) - (r0 + T * u0) + (r1 + T * u1) * s) := by
  obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩⟩ := hpre
  obtain ⟨m4, h4⟩ := hf
  obtain ⟨m5, h5⟩ : (P * (Q' * q : ℕ) : R) ∣
      ∑ i, (K0 i - K1 i * s - (P * g i * s' + p * E i)) * z i :=
    dvd_sum fun i _ => (hK i).mul_right _
  have e : ∑ i, (K0 i - K1 i * s - (P * g i * s' + p * E i)) * z i
      = (∑ i, K0 i * z i) - (∑ i, K1 i * z i) * s
        - (P * s' * (∑ i, g i * z i) + p * ∑ i, E i * z i) := by
    simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e] at h5
  push_cast at h1 h2 h3 h4 h5
  refine ⟨c0 - c1 * s + Q' * (m4 - m1 * s' + m2 - m3 * s - m5), ⟨_, add_sub_cancel_left _ _⟩, ?_⟩
  linear_combination (P * s') * h1 - h2 + s * h3 - (P : R) * h4 + h5

/-- output_lift. The norm is |x| = ‖φ x‖ (for example the canonical norm, A = J → ℂ). P = 1 is allowed. -/
theorem output_lift (φ : R →+* A) (p P q Q' T : ℕ) (hP : 0 < P) (hq : 0 < q) (hcop : Nat.Coprime P p)
    (g K0 K1 E z : D → R) (s s' r0 r1 u0 u1 a b0 b1 c0 c1 f : R) (S Bz Br β BE : ℝ)
    (hK : ∀ i, (P * (Q' * q : ℕ) : R) ∣ K0 i - K1 i * s - (P * g i * s' + p * E i))
    (hpre : Pre p P (Q' * q) T g K0 K1 z r0 r1 u0 u1 a (q * P * c0 - P * b0) (q * P * c1 - P * b1))
    (hf : ((Q' * q : ℕ) : R) ∣ f - (b0 - b1 * s + a * s'))
    (hE : ∀ i, ‖φ (E i)‖ ≤ BE) (hz : ∀ i, ‖φ (z i)‖ ≤ S * Bz)
    (hr0 : ‖φ r0‖ ≤ S * Br) (hr1 : ‖φ r1‖ ≤ S * Br) (hu0 : ‖φ u0‖ ≤ β) (hu1 : ‖φ u1‖ ≤ β) :
    ∃ f' : R, (Q' : R) ∣ f' - (c0 - c1 * s) ∧ (p : R) ∣ q * f' - f ∧
      ‖φ f'‖ ≤ ‖φ f‖ / q
        + p * (Fintype.card D * BE * (S * Bz) + (T * β + S * Br) * (1 + ‖φ s‖)) / (q * P) := by
  obtain ⟨f', h1, h2⟩ := output_lift_alg p P q Q' T g K0 K1 E z s s' r0 r1 u0 u1 a b0 b1 c0 c1 f hK hpre hf
  refine ⟨f', h1, ?_, ?_⟩
  · have hc : IsCoprime (p : R) (P : R) := (Nat.Coprime.cast hcop.symm)
    refine hc.dvd_of_dvd_mul_left ⟨(∑ i, E i * z i) - (r0 + T * u0) + (r1 + T * u1) * s, ?_⟩
    linear_combination h2
  · have hEz : ‖φ (∑ i, E i * z i)‖ ≤ Fintype.card D * BE * (S * Bz) := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ (univ : Finset D), ‖φ (E i * z i)‖ ≤ BE * (S * Bz) := fun i _ => by
        rw [map_mul]
        exact (norm_mul_le _ _).trans
          (mul_le_mul (hE i) (hz i) (norm_nonneg _) ((norm_nonneg _).trans (hE i)))
      have := sum_le_card_nsmul _ _ _ this
      rw [card_univ, nsmul_eq_mul] at this
      linarith
    have hru : ∀ r u : R, ‖φ r‖ ≤ S * Br → ‖φ u‖ ≤ β → ‖φ (r + T * u)‖ ≤ T * β + S * Br := by
      intro r u hr hu
      rw [map_add]
      refine (norm_add_le _ _).trans ?_
      rw [nrm_nat]
      have := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) T)
      linarith
    have a0 := hru r0 u0 hr0 hu0
    have a1 := hru r1 u1 hr1 hu1
    have a2 : ‖φ ((r1 + T * u1) * s)‖ ≤ (T * β + S * Br) * ‖φ s‖ := by
      rw [map_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
    have a3 : ‖φ ((∑ i, E i * z i) - (r0 + T * u0) + (r1 + T * u1) * s)‖
        ≤ Fintype.card D * BE * (S * Bz) + (T * β + S * Br) * (1 + ‖φ s‖) := by
      rw [map_add, map_sub]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (φ (∑ i, E i * z i)) (φ (r0 + T * u0))
      linarith
    have a4 : ((q * P : ℕ) : ℝ) * ‖φ f'‖ ≤ P * ‖φ f‖
        + p * (Fintype.card D * BE * (S * Bz) + (T * β + S * Br) * (1 + ‖φ s‖)) := by
      rw [← nrm_nat, Nat.cast_mul, h2, map_add]
      refine (norm_add_le _ _).trans ?_
      rw [nrm_nat, nrm_nat]
      have := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α := ℝ) p)
      linarith
    have hP' : (0 : ℝ) < P := by exact_mod_cast hP
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    push_cast at a4
    have e : ‖φ f‖ / q = P * ‖φ f‖ / (q * P) := by field_simp
    rw [e, ← add_div, le_div_iff₀ (by positivity)]
    linarith
end PhaseBound

section FoldBound
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

theorem one_value (i : I) (G : (I → C) → Prop) [DecidablePred G]
    (h : ∀ f g, G f → G g → (∀ j, j ≠ i → f j = g j) → f i = g i) :
    (univ.filter G).card * Fintype.card C ≤ Fintype.card (I → C) := by
  rw [← card_univ (α := C), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun x => Function.update x.1 i x.2) (fun _ _ => by simp) ?_
  rintro ⟨f, c⟩ hf ⟨g, d⟩ hg e
  simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
    Set.mem_setOf_eq, Set.mem_univ, and_true] at hf hg
  have e1 : ∀ j, j ≠ i → f j = g j := fun j hj => by
    have := congrFun e j
    simpa [Function.update_of_ne hj] using this
  have e2 : c = d := by simpa using congrFun e i
  have e3 := h f g hf hg e1
  refine Prod.ext (funext fun j => ?_) e2
  by_cases hj : j = i
  · rw [hj]; exact e3
  · exact e1 j hj

variable {R A W M : Type*} [CommRing R] [NormedCommRing A] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [Module R M]

/-- a size on witnesses: subadditive, |v|-homogeneous -/
structure IsSize (φ : R →+* A) (sz : W → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ sz w
  sub : ∀ w w', sz (w - w') ≤ sz w + sz w'
  smul : ∀ (v : R) w, sz (v • w) ≤ ‖φ v‖ * sz w

/-- N(y) ≤ S: y has a preimage of size at most S -/
def Short (Ψ : W →ₗ[R] M) (sz : W → ℝ) (y : M) (S : ℝ) : Prop := ∃ w, Ψ w = y ∧ sz w ≤ S

open Classical in
/-- short_pass_prob for any challenge family whose differences divide t with cofactor of norm ≤ H. -/
theorem short_pass_prob_abs (φ : R →+* A) (Ψ : W →ₗ[R] M) (sz : W → ℝ) (hs : IsSize φ sz)
    (ch : C → R) (t : R) (H b : ℝ)
    (hch : ∀ c d, c ≠ d → ∃ v, v * (ch c - ch d) = t ∧ ‖φ v‖ ≤ H)
    (y : I → M) (i : I) (hbad : ¬ Short Ψ sz (t • y i) (2 * H * b)) :
    (univ.filter fun f : I → C => Short Ψ sz (∑ j, ch (f j) • y j) b).card * Fintype.card C
      ≤ Fintype.card (I → C) := by
  refine one_value i _ ?_
  rintro f g ⟨w, hw, hw'⟩ ⟨x, hx, hx'⟩ hfg
  by_contra hne
  obtain ⟨v, hv, hH⟩ := hch _ _ hne
  refine hbad ⟨v • (w - x), ?_, ?_⟩
  · rw [map_smul, map_sub, hw, hx, ← sum_sub_distrib, sum_eq_single i]
    · rw [← sub_smul, smul_smul, hv]
    · intro j _ hj; rw [hfg j hj, sub_self]
    · simp
  · have h1 := hs.sub w x
    have h2 : ‖φ v‖ * sz (w - x) ≤ H * (2 * b) :=
      mul_le_mul hH (by linarith) (hs.nonneg _) ((norm_nonneg _).trans hH)
    have := hs.smul v (w - x)
    linarith

/-- 2/(ξ^a - ξ^b) lies in R with norm ≤ h, for h = 2^e, ξ^h = -1. -/
theorem monomial_lt [NormOneClass A] (φ : R →+* A) (ξ : R) (e : ℕ) (hξ : ξ ^ 2 ^ e = -1)
    (hn : ‖φ ξ‖ ≤ 1) (a b : ℕ) (hab : b < a) (ha : a < 2 * 2 ^ e) :
    ∃ v, v * (ξ ^ a - ξ ^ b) = 2 ∧ ‖φ v‖ ≤ (2 ^ e : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  obtain ⟨j, o, ho, hk⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  have hj : j ≤ e := by
    have h1 : 2 ^ j ≤ k := by rw [hk]; exact Nat.le_mul_of_pos_right _ ho.pos
    have h2 : 2 ^ j < 2 ^ (e + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    omega
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hη : (ξ ^ k) ^ 2 ^ l = -1 := by
    rw [← pow_mul, show k * 2 ^ l = 2 ^ (j + l) * o by rw [hk]; ring, pow_mul, hξ, ho.neg_one_pow]
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show b ≤ 2 * 2 ^ (j + l) by omega)
  have hinv : ξ ^ b * ξ ^ c = 1 := by rw [← pow_add, ← hc, mul_comm, pow_mul, hξ]; ring
  have hg := geom_sum_mul (ξ ^ k) (2 ^ l)
  rw [hη] at hg
  have hp : ∀ n, ‖φ (ξ ^ n)‖ ≤ 1 := fun n => by
    rw [map_pow]; exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hn)
  refine ⟨-(ξ ^ c * ∑ i ∈ range (2 ^ l), (ξ ^ k) ^ i), ?_, ?_⟩
  · rw [pow_add]
    linear_combination (-(ξ ^ b * ξ ^ c)) * hg + 2 * hinv
  · rw [map_neg, norm_neg, mul_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ range (2 ^ l), ‖φ (ξ ^ c * (ξ ^ k) ^ i)‖ ≤ 1 := fun i _ => by
      rw [← pow_mul, ← pow_add]; exact hp _
    have := sum_le_card_nsmul _ _ _ this
    rw [card_range, nsmul_eq_mul, mul_one] at this
    refine this.trans ?_
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)

open Classical in
/-- short_pass_prob, monomial challenges ξ^c, c < 2h, h = 2^e (ξ = X^(n/h)): pass probability ≤ 1/2h. -/
theorem short_pass_prob [NormOneClass A] (φ : R →+* A) (Ψ : W →ₗ[R] M) (sz : W → ℝ) (hs : IsSize φ sz)
    (ξ : R) (e : ℕ) (hξ : ξ ^ 2 ^ e = -1) (hn : ‖φ ξ‖ ≤ 1) (b : ℝ) (y : I → M) (i : I)
    (hbad : ¬ Short Ψ sz ((2 : R) • y i) (2 * (2 ^ e : ℕ) * b)) :
    (univ.filter fun f : I → Fin (2 * 2 ^ e) =>
        Short Ψ sz (∑ j, ξ ^ (f j : ℕ) • y j) b).card * (2 * 2 ^ e)
      ≤ Fintype.card (I → Fin (2 * 2 ^ e)) := by
  have := short_pass_prob_abs φ Ψ sz hs (fun c : Fin (2 * 2 ^ e) => ξ ^ (c : ℕ)) 2 (2 ^ e : ℕ) b (by
    intro c d hcd
    rcases lt_or_gt_of_ne hcd with h | h
    · obtain ⟨v, h1, h2⟩ := monomial_lt φ ξ e hξ hn d c h d.2
      exact ⟨-v, by linear_combination h1, by rwa [map_neg, norm_neg]⟩
    · exact monomial_lt φ ξ e hξ hn c d h c.2) y i hbad
  rw [Fintype.card_fin] at this
  convert this

/-- in the canonical norm a root of -1 has norm ≤ 1 -/
theorem canon_root {J : Type*} [Fintype J] (φ : R →+* (J → ℂ)) (ξ : R) (h : ℕ) (hh : h ≠ 0)
    (hξ : ξ ^ h = -1) : ‖φ ξ‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  have h1 : (φ ξ j) ^ h = -1 := by
    have := congrFun (congrArg φ hξ) j
    simpa using this
  have h2 : ‖φ ξ j‖ ^ h = 1 := by rw [← norm_pow, h1]; simp
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hh).1 h2).le

open Classical in
/-- binary challenges C = {0,1}: no factor 2, error 1/2 -/
theorem short_pass_prob_bin [NormOneClass A] (φ : R →+* A) (Ψ : W →ₗ[R] M) (sz : W → ℝ) (hs : IsSize φ sz)
    (b : ℝ) (y : I → M) (i : I) (hbad : ¬ Short Ψ sz (y i) (2 * b)) :
    (univ.filter fun f : I → Bool =>
        Short Ψ sz (∑ j, (if f j then (1 : R) else 0) • y j) b).card * 2
      ≤ Fintype.card (I → Bool) := by
  have := short_pass_prob_abs φ Ψ sz hs (fun c : Bool => if c then (1 : R) else 0) 1 1 b (by
    intro c d hcd
    cases c <;> cases d
    · exact absurd rfl hcd
    · exact ⟨-1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact absurd rfl hcd) y i (by simpa using hbad)
  rw [Fintype.card_bool] at this
  convert this

open Classical in
/-- ternary challenges (1/4,1/2,1/4) as a difference of two bits: no factor 2, error 1/2 -/
theorem short_pass_prob_tern [NormOneClass A] (φ : R →+* A) (Ψ : W →ₗ[R] M) (sz : W → ℝ) (hs : IsSize φ sz)
    (b : ℝ) (y : I → M) (i : I) (hbad : ¬ Short Ψ sz (y i) (2 * b)) :
    (univ.filter fun f : I ⊕ I → Bool => Short Ψ sz
        (∑ j, ((if f (.inl j) then (1 : R) else 0) - (if f (.inr j) then (1 : R) else 0)) • y j)
        b).card * 2 ≤ Fintype.card (I ⊕ I → Bool) := by
  have := short_pass_prob_bin φ Ψ sz hs b (Sum.elim y fun j => - y j) (.inl i) hbad
  have e : ∀ f : I ⊕ I → Bool,
      (∑ j, ((if f (.inl j) then (1 : R) else 0) - (if f (.inr j) then (1 : R) else 0)) • y j)
      = ∑ j, (if f j then (1 : R) else 0) • (Sum.elim y fun j => - y j) j := fun f => by
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Sum.elim_inl, Sum.elim_inr, sub_smul, smul_neg, sub_eq_add_neg]
  simp only [e]
  convert this

/-- kap independent folds (rows of the challenge matrix): error (1/c)^kap -/
theorem rows {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (G : Ω → Prop) [DecidablePred G] (c kap : ℕ)
    (h : (univ.filter G).card * c ≤ Fintype.card Ω) :
    (univ.filter fun F : Fin kap → Ω => ∀ j, G (F j)).card * c ^ kap
      ≤ Fintype.card (Fin kap → Ω) := by
  have e : (univ.filter fun F : Fin kap → Ω => ∀ j, G (F j))
      = Fintype.piFinset fun _ => univ.filter G := by
    ext F; simp
  rw [e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, ← mul_pow]
  exact Nat.pow_le_pow_left h _
end FoldBound

section Inst
variable {R A D : Type*} [CommRing R] [NormedCommRing A] [Fintype D]

theorem size_base (φ : R →+* A) (B : ℝ) (hB : 0 < B) : IsSize φ fun x : R => ‖φ x‖ / B where
  nonneg _ := by positivity
  sub w w' := by rw [← add_div, map_sub]; gcongr; exact norm_sub_le _ _
  smul v w := by rw [← mul_div_assoc, smul_eq_mul, map_mul]; gcongr; exact norm_mul_le _ _

theorem size_pi (φ : R →+* A) (B : ℝ) (hB : 0 < B) :
    IsSize φ fun z : D → R => ‖fun i => φ (z i)‖ / B where
  nonneg _ := by positivity
  sub w w' := by
    rw [← add_div]; gcongr
    have : (fun i => φ ((w - w') i)) = (fun i => φ (w i)) - fun i => φ (w' i) := by
      funext i; simp
    rw [this]; exact norm_sub_le _ _
  smul v w := by
    rw [← mul_div_assoc]; gcongr
    have : (fun i => φ ((v • w) i)) = φ v • fun i => φ (w i) := by
      funext i; simp
    rw [this]; exact norm_smul_le _ _

theorem size_prod {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    {φ : R →+* A} {s : W → ℝ} {s' : W' → ℝ} (h : IsSize φ s) (h' : IsSize φ s') :
    IsSize φ fun w : W × W' => max (s w.1) (s' w.2) where
  nonneg w := (h.nonneg _).trans (le_max_left _ _)
  sub w w' := max_le ((h.sub _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h'.sub _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  smul v w := max_le
    ((h.smul _ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)))
    ((h'.smul _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))

/-- witnesses (z, r0, r1, u0, u1) -/
abbrev Wit (D R : Type*) := (D → R) × R × R × R × R

/-- max(|z|/Bz, |r|/Br, |u|/Bu) -/
noncomputable def szK (φ : R →+* A) (Bz Br Bu : ℝ) (w : Wit D R) : ℝ :=
  max (‖fun i => φ (w.1 i)‖ / Bz) (max (‖φ w.2.1‖ / Br) (max (‖φ w.2.2.1‖ / Br)
    (max (‖φ w.2.2.2.1‖ / Bu) (‖φ w.2.2.2.2‖ / Bu))))

theorem szK_size (φ : R →+* A) (Bz Br Bu : ℝ) (hz : 0 < Bz) (hr : 0 < Br) (hu : 0 < Bu) :
    IsSize φ (szK (D := D) φ Bz Br Bu) :=
  size_prod (size_pi φ Bz hz) (size_prod (size_base φ Br hr) (size_prod (size_base φ Br hr)
    (size_prod (size_base φ Bu hu) (size_base φ Bu hu))))

def rawK (p T : ℕ) (g K0 K1 : D → R) : Wit D R →ₗ[R] R × R × R × R × R where
  toFun w := (∑ i, g i * w.1 i, (∑ i, K0 i * w.1 i) - p * (w.2.1 + T * w.2.2.2.1),
    (∑ i, K1 i * w.1 i) - p * (w.2.2.1 + T * w.2.2.2.2), w.2.2.2.1, w.2.2.2.2)
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib, Prod.mk_add_mk,
      Prod.mk.injEq, true_and, and_true]
    constructor <;> ring
  map_smul' v a := by
    have e : ∀ k : D → R, ∑ i, k i * (v * a.1 i) = v * ∑ i, k i * a.1 i := fun k => by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, e, RingHom.id_apply,
      Prod.smul_mk, Prod.mk.injEq, true_and, and_true]
    constructor <;> ring

def modK (R : Type*) [CommRing R] (P Q Q0 : ℕ) : Submodule R (R × R × R × R × R) :=
  Submodule.prod (Ideal.span {(Q : R)}) (Submodule.prod (Ideal.span {(P * Q : R)})
    (Submodule.prod (Ideal.span {(P * Q : R)})
      (Submodule.prod (Ideal.span {(Q0 : R)}) (Ideal.span {(Q0 : R)}))))

/-- Psi_K -/
def PsiK (p P Q Q0 T : ℕ) (g K0 K1 : D → R) : Wit D R →ₗ[R] (R × R × R × R × R) ⧸ modK R P Q Q0 :=
  (modK R P Q Q0).mkQ ∘ₗ rawK p T g K0 K1

/-- output_lift in the language of short_pass_prob: N(Y) ≤ S for Y = 2y = (a, qPc_j - Pb_j, 2rho_j), and the hypothesis that every lift of 2rho_j of norm ≤ S Bu has norm ≤ β, give the output lift. -/
theorem output_lift_short [NormedAlgebra ℝ A] (φ : R →+* A) (p P q Q' Q0 T : ℕ) (hP : 0 < P) (hq : 0 < q)
    (hcop : Nat.Coprime P p) (g K0 K1 E : D → R) (s s' a b0 b1 c0 c1 ρ0 ρ1 f : R)
    (S Bz Br Bu β BE : ℝ) (hz : 0 < Bz) (hr : 0 < Br) (hu : 0 < Bu)
    (hK : ∀ i, (P * (Q' * q : ℕ) : R) ∣ K0 i - K1 i * s - (P * g i * s' + p * E i))
    (hE : ∀ i, ‖φ (E i)‖ ≤ BE)
    (hf : ((Q' * q : ℕ) : R) ∣ f - (b0 - b1 * s + a * s'))
    (hS : Short (PsiK p P (Q' * q) Q0 T g K0 K1) (szK φ Bz Br Bu)
      (Submodule.Quotient.mk (a, q * P * c0 - P * b0, q * P * c1 - P * b1, 2 * ρ0, 2 * ρ1)) S)
    (hlift0 : ∀ u, (Q0 : R) ∣ u - 2 * ρ0 → ‖φ u‖ ≤ S * Bu → ‖φ u‖ ≤ β)
    (hlift1 : ∀ u, (Q0 : R) ∣ u - 2 * ρ1 → ‖φ u‖ ≤ S * Bu → ‖φ u‖ ≤ β) :
    ∃ f' : R, (Q' : R) ∣ f' - (c0 - c1 * s) ∧ (p : R) ∣ q * f' - f ∧
      ‖φ f'‖ ≤ ‖φ f‖ / q
        + p * (Fintype.card D * BE * (S * Bz) + (T * β + S * Br) * (1 + ‖φ s‖)) / (q * P) := by
  obtain ⟨⟨z, r0, r1, u0, u1⟩, h1, h2⟩ := hS
  have h3 := (Submodule.Quotient.eq _).1 h1
  simp only [modK, Submodule.mem_prod, Ideal.mem_span_singleton] at h3
  obtain ⟨e1, e2, e3, e4, e5⟩ := h3
  simp only [szK, max_le_iff, div_le_iff₀, hz, hr, hu] at h2
  obtain ⟨n1, n2, n3, n4, n5⟩ := h2
  exact output_lift φ p P q Q' T hP hq hcop g K0 K1 E z s s' r0 r1 u0 u1 a b0 b1 c0 c1 f S Bz Br β BE hK
    ⟨e1, e2, e3⟩ hf hE (fun i => (norm_le_pi_norm (fun i => φ (z i)) i).trans n1) n2 n3
    (hlift0 u0 e4 n4) (hlift1 u1 e5 n5)

end Inst

section TraceBound
open Polynomial

theorem sub_one_dvd_two {K : Type*} [CommRing K] (ξ : K) (e : ℕ) (hξ : ξ ^ 2 ^ e = -1) (m : ℕ)
    (hm : ¬ 2 ^ e ∣ m) : (ξ ^ (2 * m) - 1) ∣ 2 := by
  obtain ⟨j, o, ho, hk⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by rintro rfl; simp at hm)
  have hj : j + 1 ≤ e := by
    by_contra hc
    exact hm (hk ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) o)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hη : (ξ ^ (2 * m)) ^ 2 ^ l = -1 := by
    rw [← pow_mul, show 2 * m * 2 ^ l = 2 ^ (j + 1 + l) * o by rw [hk]; ring, pow_mul, hξ,
      ho.neg_one_pow]
  have hg := geom_sum_mul (ξ ^ (2 * m)) (2 ^ l)
  rw [hη] at hg
  exact ⟨-∑ i ∈ range (2 ^ l), (ξ ^ (2 * m)) ^ i, by linear_combination hg⟩

def tr1 (n m : ℕ) : ℤ := if n ∣ m then n * (-1) ^ (m / n) else 0

theorem pow_sum {K : Type*} [CommRing K] (h2 : IsUnit (2 : K)) (ξ : K) (e : ℕ)
    (hξ : ξ ^ 2 ^ e = -1) (m : ℕ) :
    ∑ j ∈ range (2 ^ e), (ξ ^ (2 * j + 1)) ^ m = (tr1 (2 ^ e) m : K) := by
  unfold tr1
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by positivity)]
    have : ∀ j ∈ range (2 ^ e), (ξ ^ (2 * j + 1)) ^ (2 ^ e * c) = (-1) ^ c := fun j _ => by
      rw [pow_mul, ← pow_mul ξ, mul_comm, pow_mul, hξ, (odd_two_mul_add_one j).neg_one_pow]
    rw [sum_congr rfl this]; simp
  · have hu := isUnit_of_dvd_unit (sub_one_dvd_two ξ e hξ m h) h2
    have hg := geom_sum_mul (ξ ^ (2 * m)) (2 ^ e)
    have h1 : (ξ ^ (2 * m)) ^ 2 ^ e = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hξ, pow_mul]; simp
    rw [h1, sub_self, hu.mul_left_eq_zero] at hg
    have : ∀ j ∈ range (2 ^ e), (ξ ^ (2 * j + 1)) ^ m = ξ ^ m * (ξ ^ (2 * m)) ^ j := fun j _ => by
      ring
    rw [sum_congr rfl this, ← mul_sum, hg]; simp

/-- the integer trace of w mod X^n+1 -/
noncomputable def tr (n : ℕ) (w : ℤ[X]) : ℤ := ∑ m ∈ range (w.natDegree + 1), w.coeff m * tr1 n m

theorem trace_eq {K : Type*} [CommRing K] (h2 : IsUnit (2 : K)) (ξ : K) (e : ℕ)
    (hξ : ξ ^ 2 ^ e = -1) (w : ℤ[X]) :
    ∑ j ∈ range (2 ^ e), aeval (ξ ^ (2 * j + 1)) w = (tr (2 ^ e) w : K) := by
  simp only [aeval_eq_sum_range, tr]
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  rw [← smul_sum, pow_sum h2 ξ e hξ, zsmul_eq_mul]

theorem odd_root {K : Type*} [CommRing K] {e : ℕ} (x : K) (o : ℕ) (ho : Odd o) (hx : x ^ 2 ^ e = -1) :
    (x ^ o) ^ 2 ^ e = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, hx, ho.neg_one_pow]

theorem trace_real (e k : ℕ) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) (u : ℤ[X]) :
    (tr (2 ^ e) ((u * u.comp (X ^ (2 * 2 ^ e - 1))) ^ k) : ℝ)
      = ∑ j ∈ range (2 ^ e), ‖aeval (ζ ^ (2 * j + 1)) u‖ ^ (2 * k) := by
  have hpos : 0 < 2 ^ e := by positivity
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, ← trace_eq (IsUnit.mk0 2 two_ne_zero) ζ e hζ]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have a := odd_root ζ _ (odd_two_mul_add_one j) hζ
  generalize ζ ^ (2 * j + 1) = x at a
  have n1 : ‖x‖ = 1 := by
    have : ‖x‖ ^ 2 ^ e = 1 := by rw [← norm_pow, a]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').1 this
  have c1 : x ^ (2 * 2 ^ e - 1) = (starRingEnd ℂ) x := by
    rw [← Complex.inv_eq_conj n1]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 * 2 ^ e - 1 + 1 = 2 ^ e * 2 by omega, pow_mul, a]; simp
  have c2 : aeval ((starRingEnd ℂ) x) u = (starRingEnd ℂ) (aeval x u) :=
    aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom x u
  rw [map_pow, map_mul, aeval_comp, map_pow, aeval_X, c1, c2, Complex.mul_conj', pow_mul]

/-- The trace test modulo each factor t l of Q0, with its own root ω l; x^(2n-1) = x^(-1) is the conjugate point. -/
def TraceTest {L : Type} (e k : ℕ) (t : L → ℕ) (ω : ∀ l, ZMod (t l)) (ρ : ℤ[X]) (β : ℝ) (τ : ℤ) : Prop :=
  0 ≤ τ ∧ (τ : ℝ) ≤ 2 * β ^ (2 * k) ∧ ∀ l, (τ : ZMod (t l)) = ∑ j ∈ range (2 ^ e),
    (aeval (ω l ^ (2 * j + 1)) ρ * aeval ((ω l ^ (2 * j + 1)) ^ (2 * 2 ^ e - 1)) ρ) ^ k

/-- Q0 is the product of coprime odd factors t l, each with a root of X^n + 1. -/
structure Moduli {L : Type} [Fintype L] (e Q0 : ℕ) (t : L → ℕ) (ω : ∀ l, ZMod (t l)) : Prop where
  prod : Q0 = ∏ l, t l
  cop : Pairwise fun l l' => Nat.Coprime (t l) (t l')
  odd : ∀ l, IsUnit (2 : ZMod (t l))
  root : ∀ l, ω l ^ 2 ^ e = -1

def factors : Fin 7 → ℕ := ![943718401, 1004535809, 998244353, 985661441, 975175681, 962592769, 950009857]

def roots (l : Fin 7) : ZMod (factors l) :=
  ((![692434233, 50393163, 629671588, 57152593, 357180380, 568322430, 922209277] l : ℕ) : ZMod (factors l))

/-- Seven coprime factors that are 1 modulo 2^21 give a modulus above 2^196 for n = 2^15. They are coprime to the moduli
that the page fixes: p = 65537, and q = 7·2^20 + 1 and q0 = 483·2^21 + 1 of the last switch. -/
theorem moduli_params : Moduli 15 (∏ l, factors l) factors roots ∧ 2 ^ 196 < ∏ l, factors l ∧
    ∀ l, factors l % 2 ^ 21 = 1 ∧ (factors l).Coprime (65537 * (7 * 2 ^ 20 + 1) * (483 * 2 ^ 21 + 1)) := by
  refine ⟨⟨rfl, by unfold Pairwise; decide +kernel, fun l => ?_, fun l => ?_⟩, by decide +kernel, by decide +kernel⟩
  · exact_mod_cast (ZMod.isUnit_iff_coprime 2 (factors l)).2 (by revert l; decide +kernel)
  · have sq : ∀ (e : ℕ) (x : ZMod (factors l)), x ^ 2 ^ e = (fun y => y * y)^[e] x := fun e => by
      induction e with
      | zero => simp
      | succ e ih => intro x; rw [pow_succ', pow_mul, ih, sq]; rfl
    rw [sq]; clear sq; revert l; decide +kernel

/-- An honest server passes: if the sum of the 2k-th powers is at most 2β^(2k), it is an integer that passes the test. -/
theorem traceTest_complete {L : Type} [Fintype L] (e k Q0 : ℕ) (t : L → ℕ) (ω : ∀ l, ZMod (t l))
    (hm : Moduli e Q0 t ω) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) (u : ℤ[X]) (β : ℝ)
    (h : ∑ j ∈ range (2 ^ e), ‖aeval (ζ ^ (2 * j + 1)) u‖ ^ (2 * k) ≤ 2 * β ^ (2 * k)) :
    TraceTest e k t ω u β (tr (2 ^ e) ((u * u.comp (X ^ (2 * 2 ^ e - 1))) ^ k)) := by
  have t2 := trace_real e k ζ hζ u
  refine ⟨?_, t2 ▸ h, fun l => ?_⟩
  · have : (0 : ℝ) ≤ tr (2 ^ e) ((u * u.comp (X ^ (2 * 2 ^ e - 1))) ^ k) :=
      t2 ▸ sum_nonneg fun _ _ => by positivity
    exact_mod_cast this
  · rw [← trace_eq (hm.odd l) (ω l) e (hm.root l)]
    refine sum_congr rfl fun j _ => ?_
    rw [map_pow, map_mul, aeval_comp, map_pow, aeval_X]

/-- Lemma 4. n = 2^e ≥ 2; u and ρ in Z[X] agree modulo Q0 and X^n + 1. -/
theorem ntt_lift_norm {L : Type} [Fintype L] (e k Q0 : ℕ) (he : e ≠ 0) (hk : k ≠ 0) (t : L → ℕ)
    (ω : ∀ l, ZMod (t l)) (hm : Moduli e Q0 t ω) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) (u ρ A B : ℤ[X])
    (hu : u = ρ + (Q0 : ℤ[X]) * A + (X ^ 2 ^ e + 1) * B) (Bd β : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ Bd)
    (hBd : ∀ j ∈ range (2 ^ e), ‖aeval (ζ ^ (2 * j + 1)) u‖ ≤ Bd)
    (hQ : 2 * (2 ^ e : ℕ) * Bd ^ (2 * k) < Q0) (τ : ℤ) (hT : TraceTest e k t ω ρ β τ) :
    (τ : ℝ) = ∑ j ∈ range (2 ^ e), ‖aeval (ζ ^ (2 * j + 1)) u‖ ^ (2 * k) ∧
    ∀ j ∈ range (2 ^ e), ‖aeval (ζ ^ (2 * j + 1)) u‖ ≤ β := by
  obtain ⟨hτ0, hτβ, hτ⟩ := hT
  set w : ℤ[X] := (u * u.comp (X ^ (2 * 2 ^ e - 1))) ^ k with hw
  have hpos : 0 < 2 ^ e := by positivity
  have hodd : Odd (2 * 2 ^ e - 1) := ⟨2 ^ e - 1, by omega⟩
  have red : ∀ l (x : ZMod (t l)), x ^ 2 ^ e = -1 → aeval x u = aeval x ρ := fun l x hx => by
    have : (Q0 : ZMod (t l)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hm.prod ▸ dvd_prod_of_mem t (mem_univ l))
    rw [hu]; simp [hx, this]
  have op : ∀ {K : Type} [CommRing K] (x : K) (o : ℕ), Odd o → x ^ 2 ^ e = -1 →
      (x ^ o) ^ 2 ^ e = -1 := fun x o ho hx => by
    rw [← pow_mul, mul_comm, pow_mul, hx, ho.neg_one_pow]
  have t1 : ∀ l, (τ : ZMod (t l)) = (tr (2 ^ e) w : ZMod (t l)) := fun l => by
    rw [hτ, ← trace_eq (hm.odd l) (ω l) e (hm.root l)]
    refine sum_congr rfl fun j _ => ?_
    have a := op (ω l) _ (odd_two_mul_add_one j) (hm.root l)
    rw [← red l _ a, ← red l _ (op _ _ hodd a), hw, map_pow, map_mul, aeval_comp, map_pow, aeval_X]
  have t2 := trace_real e k ζ hζ u
  rw [← hw] at t2
  have nn : ∀ j ∈ range (2 ^ e), 0 ≤ ‖aeval (ζ ^ (2 * j + 1)) u‖ ^ (2 * k) := fun _ _ => by
    positivity
  have lo : (0 : ℝ) ≤ tr (2 ^ e) w := t2 ▸ sum_nonneg nn
  have hi : (2 * tr (2 ^ e) w : ℝ) < Q0 := by
    have := sum_le_card_nsmul (range (2 ^ e)) _ (Bd ^ (2 * k)) fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hBd j hj) (2 * k)
    rw [card_range, nsmul_eq_mul, ← t2] at this
    linarith
  have lo' : 0 ≤ tr (2 ^ e) w := by exact_mod_cast lo
  have hi' : 2 * tr (2 ^ e) w < Q0 := by exact_mod_cast hi
  have hτQ : τ < Q0 := by
    have a1 : β ^ (2 * k) ≤ Bd ^ (2 * k) := pow_le_pow_left₀ hβ hβB _
    have a2 : (1 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast hpos
    have a3 : 0 ≤ Bd ^ (2 * k) := pow_nonneg (hβ.trans hβB) _
    have : (τ : ℝ) < Q0 := by nlinarith
    exact_mod_cast this
  have d : (Q0 : ℤ) ∣ tr (2 ^ e) w - τ := by
    rw [hm.prod, Nat.cast_prod]
    exact Fintype.prod_dvd_of_coprime (fun l l' h => Nat.isCoprime_iff_coprime.2 (hm.cop h))
      fun l => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (t1 l)
  have z : tr (2 ^ e) w - τ = 0 := Int.eq_zero_of_abs_lt_dvd d (by
    rw [abs_lt]; constructor <;> omega)
  have eq : (τ : ℝ) = ∑ j ∈ range (2 ^ e), ‖aeval (ζ ^ (2 * j + 1)) u‖ ^ (2 * k) := by
    rw [← t2, sub_eq_zero.1 z]
  refine ⟨eq, fun j hj => ?_⟩
  have hj' := mem_range.1 hj
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ e = 2 * m := ⟨2 ^ (e - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hne : j ≠ 2 ^ e - 1 - j := by omega
  have hmem : 2 ^ e - 1 - j ∈ range (2 ^ e) := mem_range.2 (by omega)
  have n1 : ‖ζ ^ (2 * j + 1)‖ = 1 := by
    have : ‖ζ ^ (2 * j + 1)‖ ^ 2 ^ e = 1 := by rw [← norm_pow, op ζ _ (odd_two_mul_add_one j) hζ]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').1 this
  have c1 : ζ ^ (2 * (2 ^ e - 1 - j) + 1) = (starRingEnd ℂ) (ζ ^ (2 * j + 1)) := by
    rw [← Complex.inv_eq_conj n1]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show 2 * (2 ^ e - 1 - j) + 1 + (2 * j + 1) = 2 ^ e * 2 by omega, pow_mul, hζ]; simp
  have c2 : ‖aeval (ζ ^ (2 * (2 ^ e - 1 - j) + 1)) u‖ = ‖aeval (ζ ^ (2 * j + 1)) u‖ := by
    have := aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom (ζ ^ (2 * j + 1)) u
    rw [c1]
    exact (congrArg norm this).trans (Complex.norm_conj _)
  have two := add_le_sum nn hj hmem hne
  rw [c2, ← eq] at two
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hβ (by omega : 2 * k ≠ 0)).1 (by linarith)
end TraceBound

section Ring
open Polynomial

abbrev Rn (e : ℕ) := AdjoinRoot (X ^ 2 ^ e + 1 : ℤ[X])

/-- canonical embedding of Z[X]/(X^n+1), n = 2^e -/
noncomputable def canon (e : ℕ) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) : Rn e →+* (Fin (2 ^ e) → ℂ) :=
  RingHom.pi fun j => AdjoinRoot.lift (algebraMap ℤ ℂ) (ζ ^ (2 * (j : ℕ) + 1)) (by
    rw [eval₂_add, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm, pow_mul, hζ,
      (odd_two_mul_add_one (j : ℕ)).neg_one_pow]; simp)

theorem canon_mk (e : ℕ) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) (u : ℤ[X]) (j : Fin (2 ^ e)) :
    canon e ζ hζ (AdjoinRoot.mk _ u) j = aeval (ζ ^ (2 * (j : ℕ) + 1)) u := by
  rw [aeval_def, canon, RingHom.pi_apply, AdjoinRoot.lift_mk]

/-- X^(n/h) in Z[X]/(X^n+1), n = 2^(l+e), h = 2^e: the challenge base ξ of short_pass_prob -/
theorem ring_xi (l e : ℕ) (ζ : ℂ) (hζ : ζ ^ 2 ^ (l + e) = -1) :
    ((AdjoinRoot.root _ : Rn (l + e)) ^ 2 ^ l) ^ 2 ^ e = -1 ∧
    ‖canon _ ζ hζ ((AdjoinRoot.root _ : Rn (l + e)) ^ 2 ^ l)‖ ≤ 1 := by
  have h : ((AdjoinRoot.root _ : Rn (l + e)) ^ 2 ^ l) ^ 2 ^ e = -1 := by
    have := AdjoinRoot.mk_self (f := (X ^ 2 ^ (l + e) + 1 : ℤ[X]))
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
    rw [← pow_mul, ← pow_add]
    exact eq_neg_of_add_eq_zero_left this
  exact ⟨h, canon_root _ _ _ (by positivity) h⟩

/-- ntt_lift_norm in the form output_lift_short consumes (hypotheses hlift0, hlift1); ρ stands for the page's θ ρ_j. -/
theorem ntt_lift_norm_ring {L : Type} [Fintype L] (e k Q0 : ℕ) (he : e ≠ 0) (hk : k ≠ 0) (t : L → ℕ)
    (ω : ∀ l, ZMod (t l)) (hm : Moduli e Q0 t ω) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) (ρ : ℤ[X]) (Bd β : ℝ) (hβ : 0 ≤ β) (hβB : β ≤ Bd)
    (hQ : 2 * (2 ^ e : ℕ) * Bd ^ (2 * k) < Q0) (τ : ℤ) (hT : TraceTest e k t ω ρ β τ) (u : Rn e) (hu : (Q0 : Rn e) ∣ u - AdjoinRoot.mk _ ρ)
    (hB : ‖canon e ζ hζ u‖ ≤ Bd) : ‖canon e ζ hζ u‖ ≤ β := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective a
  have e1 : u = AdjoinRoot.mk _ (ρ + (Q0 : ℤ[X]) * A) := by
    rw [map_add, map_mul, map_natCast, ← ha]; ring
  subst e1
  have := (ntt_lift_norm e k Q0 he hk t ω hm ζ hζ (ρ + (Q0 : ℤ[X]) * A) ρ A 0 (by simp) Bd β hβ hβB
    (fun j hj => by
      rw [← canon_mk e ζ hζ _ ⟨j, mem_range.1 hj⟩]
      exact (norm_le_pi_norm _ _).trans hB) hQ τ hT).2
  refine (pi_norm_le_iff_of_nonneg hβ).2 fun j => ?_
  rw [canon_mk]
  exact this j (mem_range.2 j.2)

theorem dvd_tr (n : ℕ) (w : ℤ[X]) : (n : ℤ) ∣ tr n w :=
  dvd_sum fun m _ => Dvd.dvd.mul_left (by unfold tr1; split_ifs <;> simp) _

/-- A constant c that is farther than B from every multiple of Q has no lift modulo Q of norm at most B. -/
theorem no_lift (e : ℕ) (ζ : ℂ) (hζ : ζ ^ 2 ^ e = -1) (Q : ℕ) (c : ℤ) (B : ℝ)
    (h : ∀ k : ℤ, B < |((c + Q * k : ℤ) : ℝ)|) (f : Rn e) (hf : (Q : Rn e) ∣ f - c) :
    B < ‖canon e ζ hζ f‖ := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨A, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨k, hk⟩ := dvd_tr (2 ^ e) A
  have e1 : f = (c : Rn e) + (Q : Rn e) * AdjoinRoot.mk (X ^ 2 ^ e + 1 : ℤ[X]) A := by rw [← ha]; ring
  have e2 : ∑ j, canon e ζ hζ f j = (2 ^ e : ℕ) * ((c + Q * k : ℤ) : ℂ) := by
    have := trace_eq (IsUnit.mk0 2 two_ne_zero) ζ e hζ A
    rw [hk, ← Fin.sum_univ_eq_sum_range (fun j => aeval (ζ ^ (2 * j + 1)) A)] at this
    simp only [e1, map_add, map_mul, map_intCast, map_natCast, Pi.add_apply, Pi.mul_apply, canon_mk,
      Pi.intCast_apply, Pi.natCast_apply, sum_add_distrib, ← mul_sum, this]
    simp; ring
  have e3 := (norm_sum_le _ _).trans (sum_le_card_nsmul univ _ _ fun j _ => norm_le_pi_norm (canon e ζ hζ f) j)
  rw [e2, norm_mul, Complex.norm_natCast, Complex.norm_intCast, card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
  exact (h k).trans_le (le_of_mul_le_mul_left e3 (by positivity))
end Ring

section Step
open Classical in
/-- One keyed switch (output_lift + short_pass_prob + kap folds): items y fixed before the challenges, 2 y_i is the item of
switch i, the lift-norm hypothesis of output_lift_short holds for it, and no output lift with the bound of output_lift exists. Then all kap folds
are short with probability at most (2h)^-kap, h = 2^e, slack S = 2 h b. -/
theorem keyed_switch_step {R A D I : Type*} [CommRing R] [NormedCommRing A] [NormedAlgebra ℝ A] [NormOneClass A]
    [Fintype D] [Fintype I] [DecidableEq I]
    (φ : R →+* A) (p P q Q' Q0 T : ℕ) (hP : 0 < P) (hq : 0 < q)
    (hcop : Nat.Coprime P p) (g K0 K1 E : D → R) (s s' a b0 b1 c0 c1 ρ0 ρ1 f : R)
    (b Bz Br Bu β BE : ℝ) (hz : 0 < Bz) (hr : 0 < Br) (hu : 0 < Bu)
    (ξ : R) (e kap : ℕ) (hξ : ξ ^ 2 ^ e = -1) (hn : ‖φ ξ‖ ≤ 1)
    (hK : ∀ i, (P * (Q' * q : ℕ) : R) ∣ K0 i - K1 i * s - (P * g i * s' + p * E i))
    (hE : ∀ i, ‖φ (E i)‖ ≤ BE)
    (hf : ((Q' * q : ℕ) : R) ∣ f - (b0 - b1 * s + a * s'))
    (y : I → (R × R × R × R × R) ⧸ modK R P (Q' * q) Q0) (i : I)
    (hy : (2 : R) • y i =
      Submodule.Quotient.mk (a, q * P * c0 - P * b0, q * P * c1 - P * b1, 2 * ρ0, 2 * ρ1))
    (hlift0 : ∀ u, (Q0 : R) ∣ u - 2 * ρ0 → ‖φ u‖ ≤ (2 * (2 ^ e : ℕ) * b) * Bu → ‖φ u‖ ≤ β)
    (hlift1 : ∀ u, (Q0 : R) ∣ u - 2 * ρ1 → ‖φ u‖ ≤ (2 * (2 ^ e : ℕ) * b) * Bu → ‖φ u‖ ≤ β)
    (hbad : ¬ ∃ f' : R, (Q' : R) ∣ f' - (c0 - c1 * s) ∧ (p : R) ∣ q * f' - f ∧
      ‖φ f'‖ ≤ ‖φ f‖ / q + p * (Fintype.card D * BE * ((2 * (2 ^ e : ℕ) * b) * Bz)
        + (T * β + (2 * (2 ^ e : ℕ) * b) * Br) * (1 + ‖φ s‖)) / (q * P)) :
    (univ.filter fun F : Fin kap → I → Fin (2 * 2 ^ e) => ∀ r,
        Short (PsiK p P (Q' * q) Q0 T g K0 K1) (szK φ Bz Br Bu) (∑ j, ξ ^ (F r j : ℕ) • y j) b).card
      * (2 * 2 ^ e) ^ kap ≤ Fintype.card (Fin kap → I → Fin (2 * 2 ^ e)) := by
  have h1 := short_pass_prob φ (PsiK p P (Q' * q) Q0 T g K0 K1) (szK φ Bz Br Bu) (szK_size φ Bz Br Bu hz hr hu)
    ξ e hξ hn b y i (fun hS => hbad (output_lift_short φ p P q Q' Q0 T hP hq hcop g K0 K1 E s s' a b0 b1 c0 c1
      ρ0 ρ1 f _ Bz Br Bu β BE hz hr hu hK hE hf (hy ▸ hS) hlift0 hlift1))
  have h2 := rows (fun f : I → Fin (2 * 2 ^ e) =>
    Short (PsiK p P (Q' * q) Q0 T g K0 K1) (szK φ Bz Br Bu) (∑ j, ξ ^ (f j : ℕ) • y j) b)
    (2 * 2 ^ e) kap (by convert h1)
  convert h2

open Classical Polynomial in
/-- Lemmas 1, 2 and 4 together, in Z[X]/(X^n+1) with n = 2^(l+e), challenges X^(cn/h) with h = 2^e, and slack
S = 2hb. The top bits 2ρ_j pass the trace test. If the output has no lift within the bound of Lemma 1, all
kap folds are short with probability at most (2h)^-kap. -/
theorem keyed_switch_ring {D I L : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype L]
    (l e k kap : ℕ) (he : l + e ≠ 0) (hk : k ≠ 0) (ζ : ℂ) (hζ : ζ ^ 2 ^ (l + e) = -1)
    (p P q Q' Q0 T : ℕ) (hP : 0 < P) (hq : 0 < q) (hcop : Nat.Coprime P p)
    (t : L → ℕ) (ω : ∀ l, ZMod (t l)) (hm : Moduli (l + e) Q0 t ω)
    (g K0 K1 E : D → Rn (l + e)) (s s' a b0 b1 c0 c1 ρ0 ρ1 f : Rn (l + e))
    (b Bz Br Bu β BE S : ℝ) (hz : 0 < Bz) (hr : 0 < Br) (hu : 0 < Bu) (hS : S = 2 * (2 ^ e : ℕ) * b)
    (hβ : 0 ≤ β) (hβB : β ≤ S * Bu) (hQ : 2 * (2 ^ (l + e) : ℕ) * (S * Bu) ^ (2 * k) < Q0)
    (hK : ∀ i, (P * (Q' * q : ℕ) : Rn (l + e)) ∣ K0 i - K1 i * s - (P * g i * s' + p * E i))
    (hE : ∀ i, ‖canon _ ζ hζ (E i)‖ ≤ BE)
    (hf : ((Q' * q : ℕ) : Rn (l + e)) ∣ f - (b0 - b1 * s + a * s'))
    (y : I → (_ × _ × _ × _ × _) ⧸ modK (Rn (l + e)) P (Q' * q) Q0) (i : I)
    (hy : (2 : Rn (l + e)) • y i =
      Submodule.Quotient.mk (a, q * P * c0 - P * b0, q * P * c1 - P * b1, 2 * ρ0, 2 * ρ1))
    (r0 r1 : ℤ[X]) (h0 : AdjoinRoot.mk _ r0 = 2 * ρ0) (h1 : AdjoinRoot.mk _ r1 = 2 * ρ1) (τ0 τ1 : ℤ)
    (T0 : TraceTest (l + e) k t ω r0 β τ0) (T1 : TraceTest (l + e) k t ω r1 β τ1)
    (hbad : ¬ ∃ f', (Q' : Rn (l + e)) ∣ f' - (c0 - c1 * s) ∧ (p : Rn (l + e)) ∣ q * f' - f ∧
      ‖canon _ ζ hζ f'‖ ≤ ‖canon _ ζ hζ f‖ / q + p * (Fintype.card D * BE * (S * Bz)
        + (T * β + S * Br) * (1 + ‖canon _ ζ hζ s‖)) / (q * P)) :
    (univ.filter fun F : Fin kap → I → Fin (2 * 2 ^ e) => ∀ r,
        Short (PsiK p P (Q' * q) Q0 T g K0 K1) (szK (canon _ ζ hζ) Bz Br Bu)
          (∑ j, ((AdjoinRoot.root _ : Rn (l + e)) ^ 2 ^ l) ^ (F r j : ℕ) • y j) b).card
      * (2 * 2 ^ e) ^ kap ≤ Fintype.card (Fin kap → I → Fin (2 * 2 ^ e)) := by
  subst hS
  exact keyed_switch_step (canon _ ζ hζ) p P q Q' Q0 T hP hq hcop g K0 K1 E s s' a b0 b1 c0 c1 ρ0 ρ1 f
    b Bz Br Bu β BE hz hr hu _ e kap (ring_xi l e ζ hζ).1 (ring_xi l e ζ hζ).2 hK hE hf y i hy
    (fun u h => ntt_lift_norm_ring _ k Q0 he hk t ω hm ζ hζ r0 _ β hβ hβB hQ τ0 T0 u (h0 ▸ h))
    (fun u h => ntt_lift_norm_ring _ k Q0 he hk t ω hm ζ hζ r1 _ β hβ hβB hQ τ1 T1 u (h1 ▸ h)) hbad

open Classical in
/-- The error 1/2h of Lemma 2 cannot be improved: two copies of any item cancel for 2h of the (2h)^2 pairs of challenges. -/
theorem short_pass_tight {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup M]
    [Module R M] (Ψ : W →ₗ[R] M) (sz : W → ℝ) (b : ℝ) (h0 : sz 0 ≤ b) (ξ : R) (h : ℕ) (hξ : ξ ^ h = -1) (y : M) :
    2 * h ≤ (univ.filter fun f : Fin 2 → Fin (2 * h) => Short Ψ sz (∑ j, ξ ^ (f j : ℕ) • y) b).card := by
  conv_lhs => rw [← Fintype.card_fin (2 * h), ← card_univ]
  refine card_le_card_of_injOn (fun c => ![c, ⟨if c < h then c + h else c - h, by
    have := c.2; split_ifs <;> omega⟩]) (fun c _ => ?_) fun c _ d _ e => by simpa using congrFun e 0
  refine mem_filter.2 ⟨mem_univ _, 0, ?_, h0⟩
  rw [map_zero, Fin.sum_univ_two, ← add_smul]
  by_cases hc : (c : ℕ) < h
  · simp [hc, pow_add, hξ]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (not_lt.1 hc)
    simp [hc, hm, pow_add, hξ]
end Step

#print axioms keyed_switch_step
#print axioms keyed_switch_ring
#print axioms short_pass_tight
#print axioms no_lift
#print axioms traceTest_complete
#print axioms moduli_params
#print axioms output_lift_alg
#print axioms output_lift
#print axioms output_lift_short
#print axioms short_pass_prob_abs
#print axioms monomial_lt
#print axioms short_pass_prob
#print axioms short_pass_prob_bin
#print axioms short_pass_prob_tern
#print axioms rows
#print axioms szK_size
#print axioms ring_xi
#print axioms canon_root
#print axioms trace_eq
#print axioms ntt_lift_norm
#print axioms ntt_lift_norm_ring

end EncryptedRunProofs.RelaxedPreimages
