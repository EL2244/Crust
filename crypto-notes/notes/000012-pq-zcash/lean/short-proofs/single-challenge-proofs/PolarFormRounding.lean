import Mathlib
open Finset
namespace ScalarFoldForms
section Params
variable {V K Pos τ Port Rr Nu Ix Hk : Type*} [AddCommGroup V] [Fintype K] [DecidableEq K] [Fintype Pos]
  [DecidableEq Pos] [Fintype τ] [Fintype Port] [Fintype Rr] [Fintype Ix] [Fintype Hk]

/-- Xhat = 2(U z + Σ c u) - Σ c J -/
def Xh (U : Pos → V →ₗ[ℤ] ℤ) (u J : K → Pos → ℤ) (z : V) (c : K → ℤ) (p : Pos) : ℤ :=
  2 * (U p z + ∑ j, c j * u j p) - ∑ j, c j * J j p

lemma par (x y a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - b)^2 ≤ ((2*x - a) - (2*y - b))^2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by ring⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases lt_trichotomy d 0 with h | rfl | h <;>
    nlinarith

/-- **Lemma D3, rules (R1) and (R3).** The forms C_t (link classes τ, type classes Ty), A_r and M_0 vanish on every integer
combination of the columns (compare polar_zero). tot is the total weight of a test, and inc the number of link ends at it. -/
theorem polar_forms_vanish {Ty : Type*} [Fintype Ty] (U : Pos → V →ₗ[ℤ] ℤ) (u J : K → Pos → ℤ) (hJ : ∀ j p, J j p = 0 ∨ J j p = 1)
    (P P' : τ → Port → Pos) (Wi : τ → K → K → Prop) [∀ t, DecidableRel (Wi t)]
    (sym : ∀ t i j, Wi t i j → Wi t j i)
    (g : τ → K → V →ₗ[ℤ] ℤ) (uu : Rr → K → V →ₗ[ℤ] ℤ) (w : Rr → K → ℤ) (Lam : ℤ) (hL : Lam ≠ 0)
    (om : Pos → ℤ) (f : K → ℤ) (omt : Ty → Pos → ℤ) (Wt : Ty → K → Prop) [∀ t, DecidablePred (Wt t)] (gt : Ty → K → V →ₗ[ℤ] ℤ)
    (tot inc : K → Pos → ℤ) (htot : tot = fun j p => om p + ∑ t, if Wt t j then omt t p else 0)
    (hinc : inc = fun j p => ∑ t, ∑ i, if Wi t j i then
      ∑ k, ((if P t k = p then 1 else 0) + (if P' t k = p then 1 else 0)) else 0)
    (hf : ∑ i, f i = ∑ t, ∑ i, ∑ j, if Wi t i j then ∑ k, J i (P t k) * J j (P' t k) else 0)
    (tot0 : ∀ j p, 0 ≤ tot j p) (hom : ∀ j p, 0 < inc j p → inc j p < 2 * tot j p)
    (W : K → V)
    (hC : ∀ t c, ∑ k, Xh U u J (∑ j, c j • W j) c (P t k) * Xh U u J (∑ j, c j • W j) c (P' t k)
      - ∑ i, c i * g t i (∑ j, c j • W j) = 0)
    (hT : ∀ t c, -∑ p, omt t p * (Xh U u J (∑ j, c j • W j) c p ^ 2 - (∑ j, c j * J j p)^2)
      - ∑ i, c i * gt t i (∑ j, c j • W j) = 0)
    (hA : ∀ r (c : K → ℤ), ∑ i, c i * uu r i (∑ j, c j • W j) = 0)
    (hM : ∀ c, Lam * (∑ p, om p * (Xh U u J (∑ j, c j • W j) c p ^ 2 - (∑ j, c j * J j p)^2)
      + ∑ i, c i * (f i * c i - ((∑ t, ∑ l, if Wi t l i then g t l (∑ j, c j • W j) else 0) +
        ∑ t, if Wt t i then gt t i (∑ j, c j • W j) else 0)))
      - ∑ r, ∑ i, w r i * c i * uu r i (∑ j, c j • W j) = 0) :
    (∀ j p, 0 < tot j p → U p (W j) + u j p = 0 ∨ U p (W j) + u j p = J j p) ∧
    ∀ t i j k, Wi t i j → (2 * (U (P t k) (W i) + u i (P t k)) - J i (P t k)) * (2 * (U (P' t k) (W j) + u j (P' t k)) - J j (P' t k)) =
      J i (P t k) * J j (P' t k) := by
  set x : K → Pos → ℤ := fun j p => U p (W j) + u j p with hx
  set X : K → Pos → ℤ := fun j p => 2 * x j p - J j p with hX
  have A1 : ∀ r j, uu r j (W j) = 0 := fun r j => by simpa [Pi.single_apply] using hA r (Pi.single j 1)
  have T1 : ∀ t j, gt t j (W j) = -∑ p, omt t p * (X j p ^ 2 - J j p ^ 2) := fun t j => by
    have := hT t (Pi.single j 1)
    simp [Pi.single_apply, Xh] at this
    simp only [hX, hx]; linarith
  have M1 : ∀ j, ∑ p, tot j p * (X j p ^ 2 - J j p ^ 2) + f j
      = ∑ t, ∑ l, if Wi t l j then g t l (W j) else 0 := fun j => by
    have := hM (Pi.single j 1)
    simp [Pi.single_apply, Xh, A1, hL] at this
    have e : ∑ p, tot j p * (X j p ^ 2 - J j p ^ 2) =
        ∑ p, om p * (X j p ^ 2 - J j p ^ 2) - ∑ t, if Wt t j then gt t j (W j) else 0 := by
      simp only [htot, add_mul, sum_add_distrib, sum_mul, T1]
      rw [sum_comm, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [e]; simp only [hX, hx]; linarith
  have C1 : ∀ t j, ∑ k, X j (P t k) * X j (P' t k) = g t j (W j) := fun t j => by
    have := hC t (Pi.single j 1)
    simp [Pi.single_apply, Xh] at this
    simp only [hX, hx]; linarith
  have C2 : ∀ t i j, g t i (W j) + g t j (W i) =
      ∑ k, X i (P t k) * X j (P' t k) + ∑ k, X j (P t k) * X i (P' t k) := fun t i j => by
    have := hC t (Pi.single i 1 + Pi.single j 1)
    have e : ∀ p, Xh U u J (∑ l, (Pi.single i 1 + Pi.single j 1 : K → ℤ) l • W l) (Pi.single i 1 + Pi.single j 1) p
        = X i p + X j p := fun p => by
      simp [Xh, Pi.single_apply, add_smul, add_mul, sum_add_distrib, hX, hx]; ring
    simp only [e] at this
    simp [Pi.single_apply, add_smul, add_mul, mul_add, sum_add_distrib] at this
    linarith [C1 t i, C1 t j]
  have sw : ∀ t (F : K → K → ℤ), (∑ i, ∑ j, if Wi t i j then F j i else 0) = ∑ i, ∑ j, if Wi t i j then F i j else 0 := by
    intro t F
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact if_congr ⟨sym t _ _, sym t _ _⟩ rfl rfl
  have G : ∀ t, (∑ i, ∑ j, if Wi t i j then g t i (W j) else 0) =
      ∑ i, ∑ j, if Wi t i j then ∑ k, X i (P t k) * X j (P' t k) else 0 := fun t => by
    have a := sw t fun i j => g t i (W j)
    have b := sw t fun i j => ∑ k, X i (P t k) * X j (P' t k)
    have : (∑ i, ∑ j, if Wi t i j then g t i (W j) else 0) + (∑ i, ∑ j, if Wi t i j then g t j (W i) else 0) =
      (∑ i, ∑ j, if Wi t i j then ∑ k, X i (P t k) * X j (P' t k) else 0) +
      (∑ i, ∑ j, if Wi t i j then ∑ k, X j (P t k) * X i (P' t k) else 0) := by
      simp only [← sum_add_distrib (s := (univ : Finset K))]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs
      · exact C2 t i j
      · rfl
    linarith
  set d : K → Pos → ℤ := fun j p => X j p ^ 2 - J j p ^ 2 with hd
  set e : τ → K → K → Port → ℤ := fun t i j k =>
    (X i (P t k) - X j (P' t k))^2 - (J i (P t k) - J j (P' t k))^2 with he
  have ge : ∀ t j i k p, Wi t j i → P t k = p ∨ P' t k = p → 0 < inc j p := fun t j i k p hw hp => by
    have o : ∀ t k, (0:ℤ) ≤ (if P t k = p then 1 else 0) + (if P' t k = p then 1 else 0) := fun _ _ => by positivity
    have o2 : ∀ t i, (0:ℤ) ≤ if Wi t j i then ∑ k, ((if P t k = p then 1 else 0) + (if P' t k = p then 1 else 0)) else 0 :=
      fun t i => by split_ifs; exacts [sum_nonneg fun _ _ => o _ _, le_rfl]
    rw [hinc]
    refine sum_pos' (fun t _ => sum_nonneg fun i _ => o2 t i) ⟨t, mem_univ _, sum_pos' (fun i _ => o2 t i) ⟨i, mem_univ _, ?_⟩⟩
    rw [if_pos hw]
    refine sum_pos' (fun k _ => o t k) ⟨k, mem_univ _, ?_⟩
    rcases hp with hp | hp <;> rw [if_pos hp] <;> positivity
  have i0 : ∀ j p, 0 ≤ inc j p := fun j p => by rw [hinc]; positivity
  have c0 : ∀ j p, 0 ≤ 2 * tot j p - inc j p := fun j p => by
    have := hom j p; have := tot0 j p; have := i0 j p; omega
  have d0 : ∀ j p, 0 ≤ d j p := fun j p => by
    have := par (x j p) 0 (J j p) 0 (hJ j p) (Or.inl rfl)
    simp only [hd, hX]; nlinarith
  have e0 : ∀ t i j k, 0 ≤ e t i j k := fun t i j k => sub_nonneg.2 (par _ _ _ _ (hJ _ _) (hJ _ _))
  have S1 : ∑ j, ∑ p, tot j p * d j p + ∑ j, f j =
      ∑ t, ∑ i, ∑ j, if Wi t i j then ∑ k, X i (P t k) * X j (P' t k) else 0 := by
    rw [← sum_add_distrib, sum_congr rfl fun j _ => M1 j, sum_comm]
    exact sum_congr rfl fun t _ => by rw [← G t, sum_comm]
  have I1 : ∑ j, ∑ p, inc j p * d j p = ∑ t, ((∑ i, ∑ j, if Wi t i j then ∑ k, d i (P t k) else 0) +
      ∑ i, ∑ j, if Wi t i j then ∑ k, d j (P' t k) else 0) := by
    have : ∀ j, ∑ p, inc j p * d j p = ∑ t, ∑ i, if Wi t j i then ∑ k, d j (P t k) + ∑ k, d j (P' t k) else 0 := by
      intro j
      simp only [hinc, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · simp only [sum_mul]; rw [sum_comm, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by simp [add_mul, sum_add_distrib]
      · simp
    rw [sum_congr rfl fun j _ => this j, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sw t fun i _ => ∑ k, d i (P' t k)]
    simp only [← sum_add_distrib (s := (univ : Finset K))]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
  have E1 : (∑ t, ∑ i, ∑ j, if Wi t i j then ∑ k, e t i j k else 0) = ∑ j, ∑ p, inc j p * d j p
      - 2 * (∑ t, ∑ i, ∑ j, if Wi t i j then ∑ k, X i (P t k) * X j (P' t k) else 0) + 2 * ∑ i, f i := by
    rw [I1, hf]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by simp only [he, hd]; ring
    · simp
  have D1 : ∑ j, ∑ p, (2 * tot j p - inc j p) * d j p =
      2 * ∑ j, ∑ p, tot j p * d j p - ∑ j, ∑ p, inc j p * d j p := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have n1 : ∀ j p, 0 ≤ (2 * tot j p - inc j p) * d j p := fun j p =>
    mul_nonneg (c0 j p) (d0 j p)
  have n2 : ∀ t i j, 0 ≤ if Wi t i j then ∑ k, e t i j k else 0 := fun t i j => by
    split_ifs
    · exact sum_nonneg fun k _ => e0 _ _ _ _
    · rfl
  have N1 : 0 ≤ ∑ j, ∑ p, (2 * tot j p - inc j p) * d j p := sum_nonneg fun _ _ => sum_nonneg fun _ _ => n1 _ _
  have N2 : 0 ≤ ∑ t, ∑ i, ∑ j, if Wi t i j then ∑ k, e t i j k else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => n2 _ _ _
  have dz : ∀ j p, 0 < tot j p → d j p = 0 := fun j p hp => by
    have z := (sum_eq_zero_iff_of_nonneg fun _ _ => n1 j _).1 ((sum_eq_zero_iff_of_nonneg
      (f := fun j => ∑ p, (2 * tot j p - inc j p) * d j p) fun _ _ => sum_nonneg fun _ _ => n1 _ _).1
      (by linarith) j (mem_univ _)) p (mem_univ _)
    exact (mul_eq_zero.1 z).resolve_left (by have := hom j p; have := i0 j p; omega)
  constructor
  · intro j p hp
    have z2 := dz j p hp
    have : x j p * (x j p - J j p) = 0 := by simp only [hd, hX] at z2; linarith
    exact (mul_eq_zero.1 this).imp id sub_eq_zero.1
  · intro t i j k hw
    have z := (sum_eq_zero_iff_of_nonneg fun _ _ => n2 t i _).1 ((sum_eq_zero_iff_of_nonneg
      (f := fun i => ∑ j, if Wi t i j then ∑ k, e t i j k else 0) fun _ _ => sum_nonneg fun _ _ => n2 t _ _).1
      ((sum_eq_zero_iff_of_nonneg (f := fun t => ∑ i, ∑ j, if Wi t i j then ∑ k, e t i j k else 0)
        fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => n2 _ _ _).1 (by linarith) t (mem_univ _))
      i (mem_univ _)) j (mem_univ _)
    simp only [hw, if_true] at z
    have z2 := (sum_eq_zero_iff_of_nonneg fun _ _ => e0 t i j _).1 z k (mem_univ _)
    have a1 := ge t i j k _ hw (.inl rfl)
    have a2 := ge t j i k _ (sym _ _ _ hw) (.inr rfl)
    have b1 := dz i (P t k) (by have := hom _ _ a1; omega)
    have b2 := dz j (P' t k) (by have := hom _ _ a2; omega)
    simp only [he, hd] at z2 b1 b2
    change X i (P t k) * X j (P' t k) = _
    linarith

omit [DecidableEq K] in
theorem polar_sum_squares (L : Ix → V →ₗ[ℤ] ℤ) (u : K → Ix → ℤ) (ψ : Hk → (K → ℤ) → ℤ) (h : Hk → V →ₗ[ℤ] ℤ) (W : K → V)
    (hN : ∀ c : K → ℤ, ∑ a, (L a (∑ j, c j • W j) + ∑ j, c j * u j a)^2 - ∑ k, ψ k c * h k (∑ j, c j • W j) = 0)
    (lam : K → ℤ) (hl : ∀ k, ψ k lam = 0) (a : Ix) : ∑ j, lam j * (L a (W j) + u j a) = 0 := by
  have := hN lam
  simp only [hl, zero_mul, sum_const_zero, sub_zero] at this
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 this a (mem_univ _)
  simpa [mul_add, sum_add_distrib] using this

omit [DecidableEq K] in
/-- E_ij = 0 for all i, j makes the form vanish on all combinations. -/
theorem polar_zero (B : V →ₗ[ℤ] V →ₗ[ℤ] ℤ) (Om : K → V) (h : ∀ i j, B (Om i) (Om j) + B (Om j) (Om i) = 0)
    (c : K → ℤ) : B (∑ j, c j • Om j) (∑ j, c j • Om j) = 0 := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
  have a : ∑ i, ∑ j, c i * (c j * B (Om j) (Om i)) = ∑ i, ∑ j, c j * (c i * B (Om i) (Om j)) := sum_comm
  have b : ∑ i, ∑ j, c i * (c j * B (Om j) (Om i)) + ∑ i, ∑ j, c j * (c i * B (Om i) (Om j)) = 0 := by
    simp only [← sum_add_distrib]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by linear_combination c i * c j * h i j
  linarith
end Params

section RoundingNorms
/-- **Rounding**: Δ = round(q/N), message M, noise ν; the term |M|/2 is needed. -/
theorem round_decode (q N Δ M ν y : ℤ) (hq : 0 < q) (hN : 0 < N) (hΔ : 2 * |N * Δ - q| ≤ N)
    (hy : y ≡ Δ * M + ν [ZMOD q]) (hb : N * (2 * |ν| + |M|) < q) :
    round ((N * y : ℚ) / q) ≡ M [ZMOD N] := by
  obtain ⟨d, hd⟩ := hy.symm.dvd
  have e : N * y = q * (M + N * d) + ((N * Δ - q) * M + N * ν) := by linear_combination N * hd
  have b : 2 * |(N * Δ - q) * M + N * ν| < q := by
    have := abs_add_le ((N * Δ - q) * M) (N * ν)
    rw [abs_mul, abs_mul, abs_of_pos hN] at this
    nlinarith [mul_le_mul_of_nonneg_right hΔ (abs_nonneg M)]
  generalize (N * Δ - q) * M + N * ν = r at e b
  have q0 : (0:ℚ) < q := by exact_mod_cast hq
  have e' : (N * y : ℚ) / q = ((M + N * d : ℤ) : ℚ) + r / q := by
    have : (N * y : ℚ) = q * ((M + N * d : ℤ) : ℚ) + r := by exact_mod_cast e
    rw [this]; field_simp
  have b' : 2 * |(r:ℚ)| < q := by exact_mod_cast b
  have z : round ((r:ℚ) / q) = 0 := by
    rw [round_eq_zero_iff]
    constructor
    · rw [le_div_iff₀ q0]; linarith [neg_abs_le (r:ℚ)]
    · rw [div_lt_iff₀ q0]; linarith [le_abs_self (r:ℚ)]
  rw [e', round_intCast_add, z]; simp [Int.ModEq]

/-- Without |M|/2 it fails: q = 11, N = 2, Δ = 6, |ν| = 2 < q/4, M = 2 decodes to 1. -/
theorem round_decode_needs_message : ¬ (round ((2 * (6 * 2 + 2) : ℚ) / 11) ≡ 2 [ZMOD 2]) := by
  have : round ((2 * (6 * 2 + 2) : ℚ) / 11) = 3 := by rw [round_eq]; norm_num [Int.floor_eq_iff]
  rw [this]; decide

/-- Power-basis coefficient k of Σ a_i b_i in Z[ζ_p]: cyclic coefficient k minus cyclic coefficient p-1. -/
def coef {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] (a b : ι → ZMod p → ℤ) (k : ZMod p) : ℤ :=
  ∑ x : ι × ZMod p, a x.1 x.2 * b x.1 (k - x.2) - ∑ x : ι × ZMod p, a x.1 x.2 * b x.1 (-1 - x.2)

/-- Cauchy-Schwarz in the power basis holds with a factor 2. -/
theorem power_basis_cs {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] (a b : ι → ZMod p → ℤ) (k : ZMod p) :
    coef a b k ^ 2 ≤ 4 * ((∑ x : ι × ZMod p, a x.1 x.2 ^ 2) * ∑ x : ι × ZMod p, b x.1 x.2 ^ 2) := by
  have h : ∀ k : ZMod p, (∑ x : ι × ZMod p, a x.1 x.2 * b x.1 (k - x.2))^2 ≤
      (∑ x : ι × ZMod p, a x.1 x.2 ^ 2) * ∑ x : ι × ZMod p, b x.1 x.2 ^ 2 := fun k => by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    congr 1
    exact Equiv.sum_comp ((Equiv.refl ι).prodCongr (Equiv.subLeft k)) fun x => b x.1 x.2 ^ 2
  have h1 := h k; have h2 := h (-1)
  unfold coef
  generalize ∑ x : ι × ZMod p, a x.1 x.2 * b x.1 (k - x.2) = s at *
  generalize ∑ x : ι × ZMod p, a x.1 x.2 * b x.1 (-1 - x.2) = t at *
  nlinarith [sq_nonneg (s + t)]

/-- A factor above 1 is needed: p = 5, a = b = 1 - ζ², (1-ζ²)² has coefficient -3, |a||b| = 2. -/
theorem power_basis_cs_factor : coef (p := 5) (ι := Unit) (fun _ => ![1,0,-1,0,0]) (fun _ => ![1,0,-1,0,0]) 2 = -3 := by
  decide
end RoundingNorms
end ScalarFoldForms
#print axioms ScalarFoldForms.polar_forms_vanish
#print axioms ScalarFoldForms.polar_sum_squares
#print axioms ScalarFoldForms.polar_zero
#print axioms ScalarFoldForms.round_decode
#print axioms ScalarFoldForms.round_decode_needs_message
#print axioms ScalarFoldForms.power_basis_cs
#print axioms ScalarFoldForms.power_basis_cs_factor
