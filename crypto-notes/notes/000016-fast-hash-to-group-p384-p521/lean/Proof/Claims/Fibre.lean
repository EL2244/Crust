import Proof.Claims.FourthRoot
import Proof.Claims.Lines
import Proof.Claims.Sharp

/-! # The inverses at a single point, and the fourth-root map with bits as coins -/
namespace HashToGroup
open Standards Sp800186 HashToGroup.Game Finset
open Sec1 (clog2)
open HashToGroup.Proof (ConstsFourth k384 k521 retryProb retryCount ExactOn fibre tv)
open scoped Classical

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {L : ℕ}

section
variable {α Ω : Type} [Fintype α] [Nonempty α] [Fintype Ω] [Nonempty Ω]

theorem retry_biasOn {a : Ω → Option α} {S T : Set α} (h : Exact a S) (hST : S ⊆ T) (k : ℕ) {Ω' : Type} [Fintype Ω']
    [Nonempty Ω'] : biasOn (fun c : (Fin k → Ω) × Ω' => Proof.retry a k c.1) T
      ≤ (1 - success a) ^ k + (T \ S).ncard / T.ncard := by
  have ex : ExactOn (· ∈ S) Set.univ True a :=
    (exact_congr (.refl _) (.refl _) (fun ω => by simp) fun x => by simp).1 h
  have law (o) : ((uniform ((Fin k → Ω) × Ω')).map (fun c => Proof.retry a k c.1) o).toReal = retryProb a k o := by
    have : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
    rw [uniform_map, preimages_eq, fibre, retryProb, retryCount, card_filter, Fintype.sum_prod_type]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; field_simp
  have hs : fibre (· ∈ S) True = S.ncard := (preimages_eq _ _).symm.trans (by simp [preimages])
  have hf : retryProb a k none = (1 - success a) ^ k := by
    rw [ex.retry_fail, success_congr (.refl _) (a := a) (a' := a) fun _ => rfl, ex.card_isSome]
  have f0 := Proof.retryProb_nonneg a k none
  have one := Proof.sum_retryProb a k
  have ht : T.ncard = S.ncard + (T \ S).ncard := by rw [add_comm, Set.ncard_diff_add_ncard_of_subset hST]
  simp only [biasOn, law, Fintype.sum_option, Option.elim_none, Option.elim_some, sub_zero, abs_of_nonneg f0, ← hf]
  have sumT (U : Set α) (c : ℝ) : ∑ x, U.indicator (fun _ => c) x = U.ncard * c := by
    rw [show U.ncard = _ from ncard_congr (.refl α) (P := (· ∈ U)) (Q := (· ∈ U)) fun _ => .rfl]
    simp [Set.indicator, ← sum_filter]
  -- The sum of |q − r| is that of q and r less twice the smaller one, and on S the smaller one is at least (1 − f) / |T|.
  have each (x) : |retryProb a k (some x) - T.indicator (fun _ => 1 / (T.ncard : ℝ)) x| ≤ retryProb a k (some x)
      + T.indicator (fun _ => 1 / (T.ncard : ℝ)) x - 2 * S.indicator (fun _ => (1 - retryProb a k none) / T.ncard) x := by
    have q0 := Proof.retryProb_nonneg a k (some x)
    by_cases hx : x ∈ S
    · have s0 : (0 : ℝ) < S.ncard := by exact_mod_cast (Set.ncard_pos).2 ⟨x, hx⟩
      have st : (S.ncard : ℝ) ≤ T.ncard := by exact_mod_cast Set.ncard_le_ncard hST
      have f1 : 0 ≤ 1 - retryProb a k none := by
        linarith [sum_nonneg fun y (_ : y ∈ univ) => Proof.retryProb_nonneg a k (some y)]
      have a1 : (1 - retryProb a k none) / T.ncard ≤ (1 - retryProb a k none) / S.ncard := by gcongr
      have a2 : (1 - retryProb a k none) / T.ncard ≤ 1 / T.ncard := by gcongr; linarith
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hST hx), ex.retry_uniform (eq_true hx), hs, abs_le]
      constructor <;> linarith
    · have r0 : 0 ≤ T.indicator (fun _ => 1 / (T.ncard : ℝ)) x := Set.indicator_nonneg (fun _ _ => by positivity) x
      rw [Set.indicator_of_notMem hx, abs_le]; constructor <;> linarith
  have := sum_le_sum fun x (_ : x ∈ univ) => each x
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sumT] at this
  rcases Nat.eq_zero_or_pos T.ncard with t0 | t0
  · have : S = ∅ := (Set.ncard_eq_zero).1 (by omega)
    have : ∑ x, retryProb a k (some x) = 0 :=
      sum_eq_zero fun x _ => Proof.retryProb_eq_zero (fun ω x e => (ex.1 ω x e).2) (by simp [this]) k
    simp only [t0, Nat.cast_zero, div_zero, mul_zero] at *
    linarith
  · have t0' : (0 : ℝ) < T.ncard := by exact_mod_cast t0
    have e1 : (T.ncard : ℝ) * (1 / T.ncard) = 1 := by field_simp
    have e2 : ((T \ S).ncard : ℝ) / T.ncard = 1 - S.ncard / T.ncard := by rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq t0'.ne']; exact_mod_cast by omega
    have e3 : (S.ncard : ℝ) * ((1 - retryProb a k none) / T.ncard) = S.ncard / T.ncard - retryProb a k none * (S.ncard / T.ncard) := by ring
    have e4 : (S.ncard : ℝ) / T.ncard ≤ 1 := (div_le_one t0').2 (by exact_mod_cast by omega)
    nlinarith

end

theorem retry_halves (hL : clog2 p ≤ 8 * L) {Ω : Type} (k) (a : Ω → Option (GF p × GF p)) (c : Coins p L k Ω) :
    (retry L k a c).map (halves L) = Proof.retry a k c.1 := by
  rw [retry, findSome_eq]
  cases Proof.retry a k c.1 with
  | none => rfl
  | some h => exact Claim.write_read hL h c.2

theorem half_pow_le {s : ℝ} (h : |s - 1 / 2| ≤ 1 / 2 ^ 16) (k : ℕ) : (1 - s) ^ k ≤ (1 / 2 + 1 / 2 ^ 16) ^ k := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact pow_le_pow_left₀ (by linarith) (by linarith) k

/-- Reading s from bytes moves the joint law by at most m times the bias of a half. -/
theorem Twin.fourthRoot_jointDist_bits {E : Weierstrass (GF p)} [E.Smooth] {C : Proof.Curve} (T : Twin E C) [C.Layout]
    (hL : C.bytes = L) (k : ConstsFourth C) (h2 : IsSquare k.sqrt2) (m) :
    jointDist (FourthRoot.onBytes E L) (fun P coins => (FourthRoot.INVERT_BYTES E L m P.1 coins).getD 0) ≤
      jointDist (Proof.deriveFourth k) (Proof.toBytes k.sampleFourth m) + m * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  rw [← T.fourthRoot_jointDist_eq hL k h2]
  subst hL
  refine (Proof.jointDist_comp_le _ (fun (P : E.Point) coins => (FourthRoot.INVERT E _ m P.1 coins).getD 0)
    fun c : Coins p C.bytes m (Vector Byte C.bytes × Bool) => (fun i => (half (c.1 i).1.toList, (c.1 i).2), c.2)).trans
    (add_le_add_right (le_of_eq_of_le ?_ (Proof.tv_readCoins_le m)) _)
  refine (bias_congr (.refl _) (.refl _) (f := fun c : Coins p C.bytes m (Vector Byte C.bytes × Bool) =>
    ((fun i => (half (c.1 i).1.toList, (c.1 i).2), c.2) : Coins p C.bytes m (GF p × Bool))) fun _ => rfl).symm.trans (bias_congr
    (T.coinsEquiv ((Equiv.prodComm ..).trans ((Equiv.refl Bool).prodCongr (halfEquiv C))) m)
    (T.coinsEquiv ((Equiv.prodComm ..).trans ((Equiv.refl Bool).prodCongr T.φ.toEquiv)) m)
    fun c => ?_)
  exact Prod.ext (funext fun i => Prod.ext rfl (T.φ_half (c.1 i).1)) rfl

namespace Claim
variable (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

/-- For every point but P0, the halves are uniform among the preimages, up to the failure of all tries. -/
theorem invert_fibre (hL : clog2 p ≤ 8 * L) (k : ℕ) (P) (h : E.OnCurve (some P)) (hP0 : P ≠ P0 E) :
    biasOn (fun coins => (INVERT E L k (some P) coins).map (halves L)) {h' | onPairs E h' = ⟨_, h⟩}
      ≤ (1 - success (TRY E P)) ^ k := by
  have ex : Exact (fun c => (TRY E P c).map unmix) {h' | onPairs E h' = ⟨_, h⟩} := by
    obtain ⟨h1, h2⟩ := try_exact E P h hP0
    have key (h') : onPairs E h' = ⟨_, h⟩ ↔ affine (formB E (mix h')) = some P := by
      rw [(total_onPairs E h').1.affine_eq, Subtype.ext_iff]
    refine ⟨fun c a e => ?_, fun a ha => ?_⟩
    · obtain ⟨st, e', rfl⟩ := Option.map_eq_some_iff.1 e
      exact (key _).2 ((mixing st).2.symm ▸ h1 c st e')
    · refine (h2 (mix a) ((key a).1 ha)).imp fun c ⟨e, u⟩ => ⟨by simp [e, (mixing a).1], fun c' e' => u c' ?_⟩
      obtain ⟨st, e', rfl⟩ := Option.map_eq_some_iff.1 e'
      rwa [(mixing st).2]
  have := retry_biasOn ex .rfl k (Ω' := Pad p L × Pad p L)
  simp only [Set.diff_self, Set.ncard_empty, Nat.cast_zero, zero_div, add_zero, success, Option.isSome_map] at this
  simpa only [INVERT, Option.bind_eq_bind, Option.bind_some, retry_halves hL, success] using this

set_option exponentiation.threshold 600 in
theorem invert_fibre_numbers :
    (∀ P h, P ≠ P0 E384 → biasOn (fun coins => (INVERT E384 48 256 (some P) coins).map (halves 48))
      {h' | onPairs E384 h' = ⟨some P, h⟩} ≤ 1 / 2 ^ 255) ∧
    ∀ P h, P ≠ P0 E521 → biasOn (fun coins => (INVERT E521 66 320 (some P) coins).map (halves 66))
      {h' | onPairs E521 h' = ⟨some P, h⟩} ≤ 1 / 2 ^ 319 := by
  have := admissible.1
  have := admissible.2
  refine ⟨fun P h hP => ?_, fun P h hP => ?_⟩
  · exact (invert_fibre E384 order.2.2.1.le _ P h hP).trans
      ((half_pow_le ((success_384 P h hP).trans (by norm_num)) _).trans (by norm_num))
  · exact (invert_fibre E521 (by have := order.2.2.2; omega) _ P h hP).trans
      ((half_pow_le ((success_521 P h hP).trans (by norm_num)) _).trans (by norm_num))

namespace FourthRoot

private theorem ncard_v_zero (h16 : p % 16 = 15) (P : E.Point) :
    {uv : GF p × GF p | uv.2 = 0 ∧ FourthRoot.onPairs E uv = P}.ncard ≤ 352 := by
  let T := twin E
  let k := ConstsFourth.byRule (curve E) h16
  refine (ncard_congr T.φ₂ fun uv => ?_).trans_le (k.card_v_zero_le (T.ψ P))
  rw [← T.ψ_fourthRoot k (isSquare_sqrt2 E h16), T.ψ.injective.eq_iff]
  exact and_congr_left' (map_eq_zero T.φ).symm

/-- The preimages that the inverse does not draw. -/
theorem count_v_zero (h16 : p % 16 = 15) (P : E.Point) : preimages (fun u => FourthRoot.onPairs E (u, 0)) P ≤ 352 := by
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun u => (u, 0)) (fun u hu => ?_) fun _ _ _ _ e => ?_)
    (ncard_v_zero E h16 P)
  · exact ⟨rfl, hu⟩
  exact congrArg Prod.fst e

/-- For every point, the identity included, the halves are nearly uniform among the preimages. -/
theorem invert_fibre (h16 : p % 16 = 15) (hL : clog2 p ≤ 8 * L) (k : ℕ) (P : E.Point) :
    biasOn (fun coins => (FourthRoot.INVERT E L k P.1 coins).map (halves L)) {uv | FourthRoot.onPairs E uv = P}
      ≤ (1 - success (FourthRoot.TRY E P.1)) ^ k + 352 / preimages (FourthRoot.onPairs E) P := by
  have := retry_biasOn (try_exact E h16 P) (T := {uv | FourthRoot.onPairs E uv = P}) (fun _ h => h.2) k
    (Ω' := Pad p L × Pad p L)
  simp only [FourthRoot.INVERT, retry_halves hL]
  refine this.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) _)
  refine Nat.cast_le.2 (le_trans (Set.ncard_le_ncard fun uv h => ?_) (ncard_v_zero E h16 P))
  exact ⟨not_not.1 fun z => h.2 ⟨z, h.1⟩, h.1⟩

private theorem few {n q N e : ℕ} (h : |(n : ℝ) / q ^ 2 * N - 1| ≤ 1 / 2) (c : 0 < N ∧ 704 * N * 2 ^ e ≤ q ^ 2) :
    (352 : ℝ) / n ≤ 1 / 2 ^ e := by
  have hN : (0 : ℝ) < N := by exact_mod_cast c.1
  have hc : (704 : ℝ) * N * 2 ^ e ≤ q ^ 2 := by exact_mod_cast c.2
  have hq : (0 : ℝ) < q ^ 2 := lt_of_lt_of_le (by positivity) hc
  have h1 : (q : ℝ) ^ 2 ≤ 2 * n * N := by
    have := (abs_le.1 h).1
    rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ hq] at this; linarith
  have hn : (0 : ℝ) < n := by by_contra z; nlinarith [not_lt.1 z]
  rw [div_le_div_iff₀ hn (by positivity)]
  nlinarith

set_option exponentiation.threshold 600 in
theorem invert_fibre_numbers :
    (∀ P : E384.Point, biasOn (fun coins => (FourthRoot.INVERT E384 48 256 P.1 coins).map (halves 48))
      {uv | FourthRoot.onPairs E384 uv = P} ≤ 1 / 2 ^ 255) ∧
    ∀ P : E521.Point, biasOn (fun coins => (FourthRoot.INVERT E521 66 320 P.1 coins).map (halves 66))
      {uv | FourthRoot.onPairs E521 uv = P} ≤ 1 / 2 ^ 319 := by
  have := admissible.1
  have := admissible.2
  refine ⟨fun P => ?_, fun P => ?_⟩
  · exact (invert_fibre E384 (by decide +kernel) order.2.2.1.le _ P).trans ((add_le_add
      (half_pow_le ((pointwise_384 P).2.trans (by norm_num)) _)
      (few (e := 300) ((pointwise_384 P).1.trans (by norm_num)) (by decide +kernel))).trans (by norm_num))
  · exact (invert_fibre E521 (by decide +kernel) (by have := order.2.2.2; omega) _ P).trans ((add_le_add
      (half_pow_le ((pointwise_521 P).2.trans (by norm_num)) _)
      (few (e := 400) ((pointwise_521 P).1.trans (by norm_num)) (by decide +kernel))).trans (by norm_num))

private theorem bits {C : Proof.Curve} [C.Layout] (k : ConstsFourth C) (m M a b : ℕ)
    (rate : ∀ P, |(#{c | (k.sampleFourth P c).isSome} : ℝ) / (2 * C.p) - 1 / 2| ≤ 1 / 2 ^ 16) (hM : 0 < M ∧ M ^ 2 ≤ C.p)
    (h : (141422 / 100000 / M + 2200 / C.p + 2 * ((2 ^ C.bits - C.p) / 2 ^ C.bits) +
      (1 / C.p + (1 - (1 / 2 - 1 / 2 ^ 16)) ^ m + m * ((2 ^ C.bits - C.p) / 2 ^ C.bits)) : ℚ) ≤ a / b) :
    jointDist (Proof.deriveFourth k) (Proof.toBytes k.sampleFourth m) + m * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)
      ≤ a / b := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h1 := k.jointDistFourth_le_of_rate (ρ := 1 / 2 - 1 / 2 ^ 16) (fun P => by
    rw [← le_div_iff₀ (by positivity)]; linarith [(abs_le.1 (rate P)).1]) m
  have h2 := k.tv_mapFourth_add_le _ M a b hM h
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_mul] at h2
  linarith

/-- Indifferentiability with a simulator whose coins are bits. -/
theorem indifferentiable_bits (M : Type) [DecidableEq M] :
    Indifferentiable (M := M) (FourthRoot.onBytes E384 48)
      (samplerSim fun P coins => (FourthRoot.INVERT_BYTES E384 48 256 P.1 coins).getD 0) (2 ^ (-191.499 : ℝ)) ∧
    Indifferentiable (M := M) (FourthRoot.onBytes E521 66)
      (samplerSim fun P coins => (FourthRoot.INVERT_BYTES E521 66 320 P.1 coins).getD 0) (2 ^ (-259.999 : ℝ)) :=
  ⟨indifferentiable_of_sampler _ _ ((twin384.fourthRoot_jointDist_bits (L := 48) rfl _ isSquare_sqrt2_384 256).trans
      ((bits k384 256 (2 ^ 192 - 1) 14145 (10 ^ 4 * 2 ^ 192) (fun P => (Proof.successR_384 P).trans (by norm_num))
        (by decide +kernel) (by decide +kernel)).trans (Proof.div_le_rpow (m := 191499) (by norm_num) (by decide +kernel)))),
   indifferentiable_of_sampler _ _ ((twin521.fourthRoot_jointDist_bits (L := 66) rfl _ isSquare_sqrt2_521 320).trans
      ((bits k521 320 (141421 * 2 ^ 260 / 10 ^ 5) 10005 (10 ^ 4 * 2 ^ 260) (fun P => (Proof.successR_521 P).trans (by norm_num))
        (by decide +kernel) (by decide +kernel)).trans (Proof.div_le_rpow (m := 259999) (by norm_num) (by decide +kernel))))⟩

end FourthRoot
end Claim
end HashToGroup
