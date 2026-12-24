import Vrf.Math.Torus.Statement
import Vrf.Math.Torus.Proof.Pack
import Vrf.Math.Ring
/-! Chances as ratios, and the bound for a row near given centres. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Torus
open Digest Finset MeasureTheory Vrf.Math

section chance
variable {α : Type} [Fintype α] [Nonempty α]

open Classical in
theorem chance_eq (E : Set α) : chance E = ((univ.filter (· ∈ E)).card : ℝ) / Fintype.card α := by
  rw [chance, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, Fintype.card_subtype]
  simp

theorem chance_nonneg (E : Set α) : 0 ≤ chance E := ENNReal.toReal_nonneg

theorem chance_mono {E E' : Set α} (h : E ⊆ E') : chance E ≤ chance E' := by
  classical
  rw [chance_eq, chance_eq]
  gcongr

/-- The outer measure itself, from a bound on the chance. -/
theorem outer_le {E : Set α} {c : ℝ} (h : chance E ≤ c) :
    (PMF.uniformOfFintype α).toOuterMeasure E ≤ ENNReal.ofReal c := by
  classical
  have : (PMF.uniformOfFintype α).toOuterMeasure E ≠ ⊤ := by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]
    exact ENNReal.div_ne_top (by simp) (by simp)
  rw [← ENNReal.ofReal_toReal this]
  exact ENNReal.ofReal_le_ofReal h

/-- Independent rows. -/
theorem chance_pi {ρ : Type} [Fintype ρ] [DecidableEq ρ] (E : ρ → Set α) :
    chance {A : ρ → α | ∀ r, A r ∈ E r} = ∏ r, chance (E r) := by
  classical
  simp only [chance_eq, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  rw [← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 2
  ext A
  simp

/-- A bound for each value of the other entries is a bound. -/
theorem chance_fiber {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι) (E : Set (ι → α)) {p c : ℝ}
    (h : ∀ g : ι → α, chance {y | Function.update g l y ∈ E} * p ≤ c) : chance E * p ≤ c := by
  classical
  have hα : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hι : (0 : ℝ) < Fintype.card (ι → α) := Nat.cast_pos.2 Fintype.card_pos
  have key : ∑ g : ι → α, (univ.filter fun y => Function.update g l y ∈ E).card =
      Fintype.card α * (univ.filter (· ∈ E)).card := by
    let e : (ι → α) × α ≃ α × (ι → α) :=
      ⟨fun z => (z.1 l, Function.update z.1 l z.2), fun z => (Function.update z.2 l z.1, z.2 l),
        fun z => by simp, fun z => by simp⟩
    simp only [card_filter]
    rw [← Fintype.sum_prod_type', ← card_univ, ← smul_eq_mul, ← sum_const, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun z => rfl
  have h2 := sum_le_sum fun g (_ : g ∈ (univ : Finset (ι → α))) => h g
  simp only [chance_eq, ← sum_mul, ← sum_div, sum_const, card_univ, nsmul_eq_mul, Set.mem_ofPred_eq] at h2
  rw [← Nat.cast_sum, key, Nat.cast_mul, mul_div_cancel_left₀ _ hα.ne'] at h2
  rw [chance_eq, div_mul_eq_mul_div, div_le_iff₀ hι]
  linarith
end chance

variable {d q : ℕ} [NeZero d] [NeZero q]

/-- Coefficient `u ∈ s` has a lift within `r u` of `c u`. -/
def Near (s : Finset (Fin d)) (c r : Fin d → ℝ) (y : Digest.Poly d (ZMod q)) : Prop :=
  ∀ u ∈ s, ∃ z : ℤ, (z : ZMod q) = y u ∧ |z - c u| ≤ r u

theorem coef_eq (f : Digest.Poly d ℤ) (a : Digest.Poly d (ZMod q)) (u : Fin d) :
    (a * Digest.Poly.map (Int.castRingHom (ZMod q)) f : Digest.Poly d (ZMod q)) u =
      ((∑ v, Ring.mulMat f u v * (a v).val : ℤ) : ZMod q) := by
  rw [mul_comm, Digest.Poly.mul_apply, Int.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [Ring.mulMat, Matrix.of_apply, Digest.Poly.sign]
  split_ifs <;> simp

theorem near_one {k : ℕ} (hd : d = 2 ^ k) {f : Digest.Poly d ℤ} (hf : f ≠ 0) (F : Set (Fin d → ℝ))
    (hF : MeasurableSet F) {e : ℝ}
    (he : ∀ t ∈ F, (∀ v, t v ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) → ∀ u, |∑ v, ((Ring.mulMat f u v : ℤ) : ℝ) * t v| ≤ e)
    (o : Digest.Poly d (ZMod q)) (s : Finset (Fin d)) (c r : Fin d → ℝ) (hr : ∀ u ∈ s, 0 ≤ r u + e) :
    chance {y : Digest.Poly d (ZMod q) | Near s c r (o + y * Digest.Poly.map (Int.castRingHom _) f)} *
      (cube (Fin d)).real F ≤ ∏ u ∈ s, 2 * (r u + e) / q := by
  classical
  have : Pow2 d := ⟨k, hd⟩
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have := pack q (M := Ring.mulMat f) (Ring.nm_ne_zero hf) F hF
    (univ.filter fun y : Digest.Poly d (ZMod q) => Near s c r (o + y * Digest.Poly.map (Int.castRingHom _) f))
    s (fun u => c u - (o u).val) (fun u => r u + e) hr (by
      intro a ha t ht hc u hu
      obtain ⟨z, hz, hzc⟩ := (mem_filter.1 ha).2 u hu
      have h0 : (((∑ v, Ring.mulMat f u v * (a v).val + (o u).val - z : ℤ)) : ZMod q) = 0 := by
        rw [Int.cast_sub, hz, Digest.Poly.add_apply, coef_eq f a u]
        simp [add_comm]
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
      refine ⟨n, ?_⟩
      have hn' : (∑ v, ((Ring.mulMat f u v : ℤ) : ℝ) * (a v).val + (o u).val - z : ℝ) = q * n := by exact_mod_cast hn
      have : ∑ v, ((Ring.mulMat f u v : ℤ) : ℝ) * ((a v).val + t v) - (c u - (o u).val) - n * q =
          (z - c u) + ∑ v, ((Ring.mulMat f u v : ℤ) : ℝ) * t v := by
        simp only [mul_add, sum_add_distrib]; linarith
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add hzc (he t ht hc u)))
  have hc : (Fintype.card (Digest.Poly d (ZMod q)) : ℝ) = (q : ℝ) ^ Fintype.card (Fin d) := by
    rw [show Fintype.card (Digest.Poly d (ZMod q)) = Fintype.card (Fin d → ZMod q) from rfl]; simp
  rw [chance_eq, div_mul_eq_mul_div, hc, div_le_iff₀ (by positivity), mul_comm (∏ u ∈ s, _)]
  exact this

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem near {k : ℕ} (hd : d = 2 ^ k) (x : ι → Digest.Poly d ℤ) {l : ι} (hf : x l ≠ 0) (F : Set (Fin d → ℝ))
    (hF : MeasurableSet F) {e : ℝ}
    (he : ∀ t ∈ F, (∀ v, t v ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) → ∀ u, |∑ v, ((Ring.mulMat (x l) u v : ℤ) : ℝ) * t v| ≤ e)
    (o : Digest.Poly d (ZMod q)) (s : Finset (Fin d)) (c r : Fin d → ℝ) (hr : ∀ u ∈ s, 0 ≤ r u + e) :
    chance {a : ι → Digest.Poly d (ZMod q) | Near s c r (o + dot a x)} * (cube (Fin d)).real F ≤
      ∏ u ∈ s, 2 * (r u + e) / q := by
  refine chance_fiber l _ fun g => ?_
  have := near_one hd hf F hF he
    (o + ∑ j ∈ univ.erase l, g j * Digest.Poly.map (Int.castRingHom _) (x j)) s c r hr
  convert this using 4
  funext y
  rw [Set.mem_ofPred_eq, dot, ← sum_erase_add _ _ (mem_univ l), Function.update_self, add_assoc]
  congr 3
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem abs_mulMat (f : Digest.Poly d ℤ) (u v : Fin d) : |((Ring.mulMat f u v : ℤ) : ℝ)| = |(f (u - v) : ℝ)| := by
  simp only [Ring.mulMat, Matrix.of_apply, Digest.Poly.sign]
  split_ifs <;> simp

theorem one_le_abs {f : Digest.Poly d ℤ} (hf : f ≠ 0) : ∃ v, 1 ≤ |f v| := by
  by_contra h
  push Not at h
  exact hf (Digest.Poly.ext fun v => by have := h v; rw [Digest.Poly.zero_apply]; exact Int.abs_lt_one_iff.1 this)

theorem one_le_l1 {f : Digest.Poly d ℤ} (hf : f ≠ 0) : 1 ≤ l1 f := by
  obtain ⟨v, hv⟩ := one_le_abs hf
  exact hv.trans (single_le_sum (f := fun v => |f v|) (fun _ _ => abs_nonneg _) (mem_univ v))

theorem near_l1 {k : ℕ} (hd : d = 2 ^ k) (x : ι → Digest.Poly d ℤ) {l : ι} (hf : x l ≠ 0)
    (o : Digest.Poly d (ZMod q)) (s : Finset (Fin d)) (c r : Fin d → ℝ) (hr : ∀ u ∈ s, 0 ≤ r u + l1 (x l) / 2) :
    chance {a : ι → Digest.Poly d (ZMod q) | Near s c r (o + dot a x)} ≤ ∏ u ∈ s, 2 * (r u + l1 (x l) / 2) / q := by
  have := near hd x hf Set.univ .univ (e := l1 (x l) / 2) (fun t _ ht u => by
    rw [l1, Int.cast_sum, ← Equiv.sum_comp (Equiv.subLeft u) (fun v => ((|x l v| : ℤ) : ℝ)), sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_mulMat, Int.cast_abs, Equiv.subLeft_apply, div_eq_mul_one_div _ (2 : ℝ)]
    have : |t v| ≤ 1 / 2 := abs_le.2 ⟨by linarith [(ht v).1], (ht v).2⟩
    gcongr) o s c r hr
  simpa using this

theorem near_tail {k : ℕ} (hd : d = 2 ^ k) {b X : ℝ} (hb : Factor d b) (x : ι → Digest.Poly d ℤ) (hx : x ≠ 0)
    (hX : ∀ l v, |(x l v : ℝ)| ≤ X)
    (o : Digest.Poly d (ZMod q)) (s : Finset (Fin d)) (c r : Fin d → ℝ) (hr : ∀ u ∈ s, 0 ≤ r u) :
    chance {a : ι → Digest.Poly d (ZMod q) | Near s c r (o + dot a x)} ≤ 2 * ∏ u ∈ s, 2 * (r u + b * X) / q := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
  obtain ⟨v, hv⟩ := one_le_abs hl
  have hX0 : 0 < X := by
    have : (1 : ℝ) ≤ |(x l v : ℝ)| := by exact_mod_cast hv
    linarith [hX l v]
  have h1 := forms_half (fun u v => ((Ring.mulMat (x l) u v : ℤ) : ℝ)) (fun u v => by rw [abs_mulMat]; exact hX _ _) hX0
    hb.1 (by simpa using hb.2)
  have hm : MeasurableSet {t : Fin d → ℝ | ∀ u, |∑ v, ((Ring.mulMat (x l) u v : ℤ) : ℝ) * t v| ≤ b * X} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => measurableSet_le (by fun_prop) (by fun_prop)
  have h2 := near hd x hl _ hm (e := b * X) (fun t ht _ => ht) o s c r fun u hu => by
    have := hr u hu; have := hb.1; positivity
  have h3 := mul_le_mul_of_nonneg_left h1
    (chance_nonneg {a : ι → Digest.Poly d (ZMod q) | Near s c r (o + dot a x)})
  linarith

theorem InCells.near {s : Finset (Fin d)} {lo : Fin d → ZMod q} {W : Fin d → ℕ} {y : Digest.Poly d (ZMod q)}
    (h : InCells s lo W y) : Near s (fun u => (lo u).val + ((W u : ℝ) - 1) / 2) (fun u => ((W u : ℝ) - 1) / 2) y := by
  intro u hu
  obtain ⟨j, hj, e⟩ := h u hu
  refine ⟨(lo u).val + j, by simp [e], ?_⟩
  have : (j : ℝ) + 1 ≤ W u := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [abs_le]; push_cast; constructor <;> linarith

theorem Small.near {E : ℝ} {y : Digest.Poly d (ZMod q)} (h : Small E y) : Near univ (fun _ => 0) (fun _ => E) y :=
  fun u _ => ⟨(y u).valMinAbs, ZMod.coe_valMinAbs _, by simpa using h u⟩

/-- A residue with a small lift is small. -/
theorem small_of_lift {E : ℝ} {y : Digest.Poly d (ZMod q)} (z : Fin d → ℤ) (hz : ∀ u, (z u : ZMod q) = y u)
    (h : ∀ u, |(z u : ℝ)| ≤ E) : Small E y := fun u => by
  have h1 : (y u).valMinAbs.natAbs ≤ (z u).natAbs :=
    ZMod.natAbs_min_of_le_div_two q _ _ (by rw [ZMod.coe_valMinAbs, hz]) (ZMod.natAbs_valMinAbs_le _)
  have h2 : |(y u).valMinAbs| ≤ |z u| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast h1
  exact le_trans (by exact_mod_cast h2) (h u)
end Vrf.Torus
