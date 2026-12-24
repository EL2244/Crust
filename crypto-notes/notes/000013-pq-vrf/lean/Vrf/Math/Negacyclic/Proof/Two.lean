import Vrf.Math.Negacyclic.Proof.Window
import Vrf.Math.Negacyclic.Proof.Law
/-! # Windows modulo a power of two -/
noncomputable section
namespace Vrf.Math.Negacyclic
open Common Common.Subgaussian Digest Digest.Poly Vrf.Math.Ring Finset Classical
open Polynomial hiding X
open scoped ENNReal
variable {d : ℕ}

theorem natDegree_one_add_X : (1 + Polynomial.X : (ZMod 2)[X]).natDegree = 1 := by
  rw [add_comm, ← map_one C, natDegree_X_add_C]
theorem modulus_two [h : Pow2 d] : modulus d (ZMod 2) = (1 + Polynomial.X) ^ d := by
  obtain ⟨k, rfl⟩ := h.out
  rw [add_pow_char_pow, one_pow, modulus, map_one, add_comm]
theorem dvd_poly [Pow2 d] {n : ℕ} (hn : n ≤ d) {y : Poly d (ZMod 2)} (h : (1 + X) ^ n ∣ y) : (1 + Polynomial.X) ^ n ∣ poly y := by
  obtain ⟨z, hz⟩ := h
  have : modulus d (ZMod 2) ∣ poly y - (1 + Polynomial.X) ^ n * poly z := ofPoly_eq_zero.1 (by simp [ofPoly_poly, ← hz])
  rw [modulus_two] at this
  exact (dvd_sub_left (dvd_mul_right _ _)).1 ((pow_dvd_pow _ hn).trans this)

theorem onto_two [Pow2 d] {m : ℕ} {x : Poly d (ZMod 2)} (h : ¬ (1 + X) ^ (d + 1 - m) ∣ x) : Onto m fun _ : Unit => x := by
  have hm : m ≤ d := by by_contra c; exact h (by rw [show d + 1 - m = 0 by omega, pow_zero]; exact one_dvd _)
  refine onto_of_free hm x fun g hg gx => by_contra fun g0 => h ?_
  have e : (1 + Polynomial.X) ^ d ∣ poly g * poly x := by
    rw [← modulus_two, ← ofPoly_eq_zero, map_mul, ofPoly_poly, ofPoly_poly, gx]
  have pr : Prime (1 + Polynomial.X : (ZMod 2)[X]) := by
    have := prime_X_sub_C (-1 : ZMod 2); rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  obtain ⟨j, u, hu, hj⟩ := WfDvdMonoid.max_power_factor (poly_ne_zero g0) pr.irreducible
  have u0 : u ≠ 0 := fun c => hu (c ▸ dvd_zero _)
  have dg := (natDegree_lt_iff_degree_lt (poly_ne_zero g0)).2 (degree_poly_lt hg)
  rw [hj, natDegree_mul (pow_ne_zero _ pr.ne_zero) u0, natDegree_pow, natDegree_one_add_X] at dg
  rw [hj, mul_assoc, ← pow_mul_pow_sub _ (show j ≤ d by omega), mul_dvd_mul_iff_left (pow_ne_zero _ pr.ne_zero)] at e
  have := map_dvd (ofPoly (d := d)) ((pow_dvd_pow _ (show d + 1 - m ≤ d - j by omega)).trans (pr.pow_dvd_of_dvd_mul_left _ hu e))
  simpa [ofPoly_poly] using this

/-- What is onto modulo n is onto modulo each power of n. -/
theorem onto_pow [NeZero d] {w n : ℕ} {x : Poly d ℤ} (h : Onto w fun _ : Unit => cast (ZMod n) x) (e : ℕ) :
    Onto w fun _ : Unit => cast (ZMod (n ^ e)) x := fun s y => by
  have step (y : Poly d ℤ) : ∃ a : Poly d ℤ, ∀ j, (j - s).val < w → (n : ℤ) ∣ y j - (a * x) j := by
    obtain ⟨a, ha⟩ := h s (Ring.cast _ y)
    obtain ⟨a', e⟩ := cast_zmod_surjective n (a ())
    refine ⟨a', fun j hj => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ?_⟩
    have := ha j hj
    rwa [Fintype.sum_unique, ← e, ← map_mul] at this
  have lift (e : ℕ) (y : Poly d ℤ) : ∃ a : Poly d ℤ, ∀ j, (j - s).val < w → (n : ℤ) ^ e ∣ y j - (a * x) j := by
    induction e generalizing y with
    | zero => exact ⟨0, by simp⟩
    | succ e ih =>
      obtain ⟨a, ha⟩ := step y
      obtain ⟨b, hb⟩ := ih (of fun j => (y j - (a * x) j) / n)
      refine ⟨a + n * b, fun j hj => ?_⟩
      have e1 : ((a + n * b) * x) j = (a * x) j + n * (b * x) j := by
        rw [add_mul, mul_assoc, ← natCast_mul_apply]; rfl
      have := mul_dvd_mul_left (n : ℤ) (hb j hj)
      rw [of_apply, mul_sub, Int.mul_ediv_cancel' (ha j hj)] at this
      rw [e1, pow_succ', ← sub_sub]; exact this
  obtain ⟨y, rfl⟩ := cast_zmod_surjective _ y
  obtain ⟨a, ha⟩ := lift e y
  refine ⟨fun _ => Ring.cast _ a, fun j hj => ?_⟩
  rw [Fintype.sum_unique, ← map_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by exact_mod_cast ha j hj)
theorem scalars : Scalars := fun _ _ e _ _ _ _ h => by
  obtain ⟨l, hl⟩ := not_forall.1 h
  exact .of_entry l (onto_pow (onto_two hl) e)

theorem dot : Dot := fun d _ e m hm ι _ _ k h => by
  have w : Window m fun i : Fin m => ((), i.castLE hm) :=
    ⟨fun i j e => Fin.castLE_injective hm (congrArg Prod.snd e), fun _ => ⟨0, fun i _ => by simp⟩⟩
  rw [← pick_law (scalars d e m ι k h) w 0, ← unif_map_equiv (Equiv.funUnique Unit _).symm, PMF.map_comp]
  congr 1; ext b i; simp [pick]

theorem exception : Exception := fun d _ m ι _ μ r h => by
  let f (c : Fin (m - 1) → ZMod 2) : Poly d (ZMod 2) :=
    ofPoly ((1 + Polynomial.X) ^ (d - (m - 1)) * ((degreeLTEquiv _ _).symm c).1)
  have cover (y : Poly d (ZMod 2)) (hy : (1 + X) ^ (d + 1 - m) ∣ y) : ∃ c, y = f c := by
    obtain ⟨p, hp⟩ := dvd_poly (n := d - (m - 1)) (by omega) ((pow_dvd_pow _ (by omega)).trans hy)
    have : p ∈ degreeLT (ZMod 2) (m - 1) := mem_degreeLT.2 <| by
      rcases eq_or_ne p 0 with rfl | p0
      · simp
      have x0 : (1 + Polynomial.X : (ZMod 2)[X]) ^ (d - (m - 1)) ≠ 0 :=
        pow_ne_zero _ (by simpa [add_comm] using X_add_C_ne_zero (1 : ZMod 2))
      have := (natDegree_lt_iff_degree_lt (hp ▸ mul_ne_zero x0 p0)).2 (degree_poly y)
      rw [hp, natDegree_mul x0 p0, natDegree_pow, natDegree_one_add_X] at this
      exact (natDegree_lt_iff_degree_lt p0).1 (by omega)
    exact ⟨degreeLTEquiv _ _ ⟨p, this⟩, by simp only [f, LinearEquiv.symm_apply_apply, ← hp, ofPoly_poly]⟩
  refine (chance_pi (fun l => Subgaussian.pi (μ l)) fun _ => {v | (1 + X) ^ (d + 1 - m) ∣ cast (ZMod 2) (of v)}).trans_le ?_
  rw [← card_univ, ← prod_const]
  refine prod_le_prod' fun l _ => ?_
  calc _ ≤ mean (Subgaussian.pi (μ l)) fun v => ind (∃ c ∈ univ, ∀ j, (v j : ZMod 2) = f c j) := by
        rw [← mean_ind]
        exact mean_ind_mono _ fun v _ hv => (cover _ hv).imp fun c hc => ⟨mem_univ _, congrFun hc⟩
    _ ≤ ∑ c, mean (Subgaussian.pi (μ l)) fun v => ind (∀ j, (v j : ZMod 2) = f c j) := mean_ind_exists_le ..
    _ ≤ ∑ _c : Fin (m - 1) → ZMod 2, r ^ d := sum_le_sum fun c _ => by
        rw [mean_ind]
        refine (chance_pi (μ l) fun j => {z | (z : ZMod 2) = f c j}).trans_le ?_
        exact (prod_le_pow_card _ _ _ fun j _ => h l j _).trans_eq (by simp)
    _ = _ := by simp

theorem parity_le (b : ZMod 2) : (interval (-1) 2).toOuterMeasure {z | (z : ZMod 2) = b} ≤ 2 / 3 := by
  have c : #{v : Fin 3 | ((-1 + v.val : ℤ) : ZMod 2) = b} ≤ 2 := by revert b; decide
  refine (PMF.toOuterMeasure_map_apply ..).trans_le ?_
  refine le_trans (le_of_eq ?_) ((chance_finset {v : Fin 3 | ((-1 + v.val : ℤ) : ZMod 2) = b}).trans_le ?_)
  · congr 1; ext v; simp
  · rw [Fintype.card_fin]; gcongr <;> first | exact_mod_cast c | simp
theorem deep_lt (n m N : ℕ) (h : (2 ^ (m - 1) * 2 ^ 256) ^ n * 2 ^ N < (3 ^ 256) ^ n) : deep n m < 2⁻¹ ^ N := by
  refine (exception 256 m (Fin n) _ (2 / 3) fun _ _ => parity_le).trans_lt ?_
  have t : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  rw [Fintype.card_fin, ← ENNReal.toReal_lt_toReal (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top t)))
    (ENNReal.pow_ne_top (by simp))]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [div_pow, ← mul_div_assoc, div_pow, inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h
theorem more {A B C D n : ℕ} (a : A ≤ B) (b : B ≤ C) (c : B ^ n * D < C ^ n) (p : 0 < C) (k : ℕ) :
    A ^ (n + k) * D < C ^ (n + k) := by
  rw [pow_add, pow_add, mul_right_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt (by gcongr) c) (by gcongr; omega) (by positivity)
theorem ternary : Ternary := by
  refine ⟨deep_lt _ _ _ (by decide +kernel), deep_lt _ _ _ (by decide +kernel), deep_lt _ _ _ (by decide +kernel),
    deep_lt _ _ _ (by decide +kernel), fun n hn m hm => deep_lt _ _ _ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have a : 2 ^ (m - 1) * 2 ^ 256 ≤ 2 ^ 7 * 2 ^ 256 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have b : 2 ^ 7 * 2 ^ 256 ≤ 3 ^ 256 := by decide +kernel
  have c : (2 ^ 7 * 2 ^ 256) ^ 36 * 2 ^ 5000 < (3 ^ 256) ^ 36 := by decide +kernel
  have p : 0 < 3 ^ 256 := by positivity
  exact more a b c p k
end Vrf.Math.Negacyclic
