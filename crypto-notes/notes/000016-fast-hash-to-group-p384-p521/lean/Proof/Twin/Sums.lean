import Proof.FourthRoot.AnyPrime
import Proof.SixthRoot
import Proof.SumInverse
import Proof.Swu
import Proof.Twin.Bytes
import Spec.Distance
import Spec.Points
import Spec.Sums

/-! # The functions of Spec/Sums equal their counterparts over ZMod p -/
namespace HashToGroup
open NistP Finset
open Standards hiding Pt IsAff coords Bytes
open HashToGroup.Proof (Consts ConstsAny root toPt Reps xOf yOf addProj icart cubeRoot tv fromBytes IsNestedRoot)
open Rfc9380 (CMOV)
open scoped Classical

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

theorem Admissible.oddOrder (E : Weierstrass (GF p)) [h : Admissible E] : OddOrder E :=
  ⟨h.a_eq, h.odd_order, by have := h.p_mod; omega, by have := h.p_mod; omega⟩

noncomputable def oddCurve (E : Weierstrass (GF p)) [h : OddOrder E] : HashToGroup.Proof.Curve :=
  .ofGF E h.a_eq h.p_mod h.three_lt (N E) rfl (Nat.odd_iff.1 h.odd_order)

noncomputable def oddTwin (E : Weierstrass (GF p)) [OddOrder E] : Twin E (oddCurve E) := by
  unfold oddCurve; exact .ofGF ..

theorem collisions_congr₂ {α α' β β' : Type} [Fintype α'] (e : α ≃ α') {f : α → β} {f' : α' → β'}
    (h : ∀ a a', f a = f a' ↔ f' (e a) = f' (e a')) : collisions f = HashToGroup.Proof.collisions f' :=
  ncard_congr (e.prodCongr e) fun _ => h ..

theorem collisions_congr {α β β' : Type} [Fintype α] {f : α → β} {f' : α → β'}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : collisions f = HashToGroup.Proof.collisions f' :=
  collisions_congr₂ (.refl _) h

theorem toPoint_val {E : Weierstrass (GF p)} {P} (h : E.OnCurve P) : toPoint E P = ⟨P, h⟩ := dif_pos h

namespace Twin
variable {E : Weierstrass (GF p)} [E.Smooth] {C : HashToGroup.Proof.Curve} (T : Twin E C) (k : Consts C)

omit T k in
theorem CMOV_false {α : Type} (a b : α) : CMOV a b false = a := rfl
omit T k in
theorem CMOV_not {α : Type} (a b : α) (c : Bool) : CMOV a b (!c) = CMOV b a c := by cases c <;> rfl

theorem ψ_total (t : GF p) : T.ψ (totalBranch E t) = k.mapTotal (T.φ t) ∧ Represents E (TOTAL E t) (totalBranch E t) := by
  refine T.ψ_point ?_
  twin T k [TOTAL, HashToGroup.Proof.root_sq_iff]
  by_cases h : IsSquare (HashToGroup.Proof.g C (k.x0 + k.eta * T.φ t ^ 2)) <;>
    simp only [h, ite_true, ite_false, true_and, false_and]
  · exact .inr ⟨_, _, k.mapTotal_sq _ h, one_ne_zero, (mul_one _).symm, (mul_one _).symm⟩
  · have ht := k.ne_zero_of_not_isSquare _ h
    exact .inr ⟨_, _, k.mapTotal_nsq _ h, by positivity, by simp only; field_simp, by simp only; field_simp⟩

theorem SOURCE_eq (P h c) : (SOURCE E P c).map T.φ = k.source (T.ψ ⟨some P, h⟩) c := by
  obtain ⟨x, y⟩ := P
  cases c <;>
    twin T k [SOURCE, Consts.source, xOf_ψ, yOf_ψ, apply_ite (Option.map _), Option.map_some, Option.map_none, ne_eq,
      T.eq_iff _ 0, Bool.false_eq_true, ite_false, ite_true] <;>
    grind

theorem TRYSUM_eq {α : Type} (f : α → E.Point) (P : E.Point) (c : α × Bool) :
    (TRYSUM E (fun j => (f j).1) P.1 c).map (T.φ.toEquiv.prodCongr (.refl α))
      = k.trySum (fun j => T.ψ (f j)) (T.ψ P) c := by
  obtain ⟨j, c⟩ := c
  have hQ : E.add P.1 (Weierstrass.neg (f j).1) = (P - f j).1 := by rw [sub_eq_add_neg]; rfl
  simp only [TRYSUM, Consts.trySum, hQ, ← map_sub]
  obtain ⟨_ | Q, h⟩ := P - f j
  · simp [ψ_none]
  · rw [if_neg (T.ψ_ne_zero Q h), ← T.SOURCE_eq k]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases SOURCE E Q c <;> rfl

theorem ψ_ICART (ha : E.a = -3) (hp : p % 3 = 2) (u : GF p) :
    ∃ h : E.OnCurve (ICART E u), T.ψ ⟨_, h⟩ = icart (T.φ u) := by
  by_cases hu : u = 0
  · simp only [ICART, icart, hu, map_zero, if_true]
    exact ⟨trivial, T.ψ_none _⟩
  · obtain ⟨P, e⟩ := T.ψ.surjective (icart (T.φ u))
    have hp' : C.p % 3 = 2 := T.p_eq ▸ hp
    have a := HashToGroup.Proof.icart_isAff hp' ((map_ne_zero T.φ).2 hu) (HashToGroup.Proof.cubeRoot_cube hp' _)
    have : P.1 = ICART E u := by
      simp only [ICART, if_neg hu]
      rw [← T.isAff_iff, e]
      simpa [ha, cubeRoot, T.p_eq, T.φ_b] using a
    exact ⟨this ▸ P.2, by rw [← e]; congr 1; exact Subtype.ext this.symm⟩

theorem sixth_eq (t u : GF p) : T.φ₃ (SixthRoot.MAP E (t, u)) = k.sixthCode (T.φ t) (T.φ u) := by
  have : T.φ₃ (SixthRoot.points E (t, u)).1 = (k.sixthParts (T.φ t) (T.φ u)).1 ∧
      T.φ₃ (SixthRoot.points E (t, u)).2 = (k.sixthParts (T.φ t) (T.φ u)).2 := by
    twin T k [SixthRoot.points, Consts.sixthParts, ite_not]
    and_intros <;> first | trivial | congr
  rw [Consts.sixthCode, ← this.1, ← this.2, ← ADD_eq]; rfl

theorem sixth (ha : E.a = -3) (hp : p % 12 = 11) (h3 : ¬3 ∣ N E) (t u : GF p) :
    Represents E (SixthRoot.MAP E (t, u)) (toPoint E (ICART E (3 * CMOV t 1 (t = 0))) + totalBranch E u) ∧
      T.ψ (point E (SixthRoot.MAP E (t, u))) = k.sixthMap (T.φ₂ (t, u)) := by
  have r := T.sixth_eq k t u ▸ k.sixthCode_reps (T.p_eq ▸ hp) (T.n_eq ▸ h3) (T.φ t) (T.φ u)
  refine ⟨(T.reps_iff ..).2 ?_, (T.ψ_point r).1⟩
  obtain ⟨h, e⟩ := T.ψ_ICART ha (by omega) (3 * CMOV t 1 (t = 0))
  rw [map_add, toPoint_val h, e, (T.ψ_total k u).1]
  convert r
  simp [Consts.sixthMap]

section
open FourthRoot.AnyPrime
variable (ROOT : GF p → GF p → GF p × GF p)

/-- The primitive over ZMod p. -/
def root₂ (s q : C.F) : C.F × C.F := T.φ₂ (ROOT (T.φ.symm s) (T.φ.symm q))

theorem isNestedRoot {ROOT} (h : IsRoot ROOT) : IsNestedRoot (T.root₂ ROOT) := fun s q hs hq => by
  obtain ⟨s, rfl⟩ := T.φ.surjective s
  obtain ⟨q, rfl⟩ := T.φ.surjective q
  have := h s q ((map_ne_zero _).1 hs) ((map_ne_zero _).1 hq)
  simp only [root₂, RingEquiv.symm_apply_apply]
  generalize ROOT s q = zr at this
  obtain ⟨z, r⟩ := zr
  simpa only [φ₂_mk, ← map_pow, ← map_mul, ← map_neg, ← T.eq_iff] using this

theorem any_points_eq (u v : GF p) :
    T.φ₃ (points E ROOT (u, v)).1 = (k.toAny.parts (T.root₂ ROOT) (T.φ u) (T.φ v)).1 ∧
      T.φ₃ (points E ROOT (u, v)).2 = (k.toAny.parts (T.root₂ ROOT) (T.φ u) (T.φ v)).2 := by
  have hz (s q : GF p) : T.φ (ROOT s q).1 = (T.root₂ ROOT (T.φ s) (T.φ q)).1 := by simp [root₂, φ₂]
  have hr (s q : GF p) : T.φ (ROOT s q).2 = (T.root₂ ROOT (T.φ s) (T.φ q)).2 := by simp [root₂, φ₂]
  have hI : T.φ (FourthRoot.BINV E) = 12 / C.b := by simp [FourthRoot.BINV, FourthRoot.B, T.φ_b]
  twin T k [points, ConstsAny.parts, ConstsAny.first, ConstsAny.second, ConstsAny.q, Consts.toAny, hz, hr, hI,
    FourthRoot.B, FourthRoot.K, FourthRoot.SQRT2, σ, root]
  and_intros <;> first | trivial | congr

theorem any_MAP_eq (u v : GF p) : T.φ₃ (MAP E ROOT (u, v)) = k.toAny.code (T.root₂ ROOT) (T.φ u) (T.φ v) := by
  rw [ConstsAny.code, ← (T.any_points_eq k ROOT u v).1, ← (T.any_points_eq k ROOT u v).2, ← ADD_eq]; rfl

end

/-- A map on pairs of field elements, read from bytes. -/
theorem bias_halves [C.Layout] {L : ℕ} (hL : C.bytes = L) {f : GF p × GF p → E.Point} {f' : C.F × C.F → C.Point}
    (h : ∀ c, T.ψ (f c) = f' (T.φ₂ c)) : bias (fun X : Vector Byte (2 * L) => f (halves L X)) = tv (fromBytes f') := by
  subst hL
  rw [← HashToGroup.Proof.tv_comp _ HashToGroup.Proof.halves_bijective]
  exact bias_congr (inputEquiv C) T.ψ.toEquiv fun X => (h _).trans (congrArg _ (T.halves_eq X))

section
open Rfc9380 (SSWU IsSqrt map_to_curve_simple_swu)
variable {Z : GF p} {sqrt : GF p → GF p}

include T in
theorem swu_collisions (ha : E.a = -3) (c : SSWU E.a E.b Z) (s : IsSqrt sqrt) :
    collisions (map_to_curve_simple_swu sqrt E.a E.b Z) ≤ 4 * p + 21 := by
  have : Fact (3 < p) := ⟨T.p_eq ▸ C.three_lt_p⟩
  rw [collisions_congr fun _ _ => .rfl]
  refine (HashToGroup.Proof.collisions_swu_le c s fun x e => ?_).trans_eq (by rw [GF.card])
  refine HashToGroup.Proof.g_ne_zero (T.φ x) ?_
  rw [← T.φ_g, map_eq_zero, ← e, g, Rfc9380.g, ha]; ring

include T in
theorem bias_swu [C.Layout] {L : ℕ} (hL : C.bytes = L) (ha : E.a = -3) (c : SSWU E.a E.b Z) (s : IsSqrt sqrt) {ε : ℝ}
    (h : ∀ f : C.F → C.Point, HashToGroup.Proof.collisions f ≤ 4 * C.p + 21 →
      tv (fromBytes fun c => k.mapTotal c.1 + f c.2) ≤ ε) :
    bias (fun X : Vector Byte (2 * L) => totalBranch E (halves L X).1
      + toPoint E (some (map_to_curve_simple_swu sqrt E.a E.b Z (halves L X).2))) ≤ ε := by
  have : Fact (3 < p) := ⟨T.p_eq ▸ C.three_lt_p⟩
  let f (u : C.F) := T.ψ (toPoint E (some (map_to_curve_simple_swu sqrt E.a E.b Z (T.φ.symm u))))
  rw [T.bias_halves hL (f := fun c => totalBranch E c.1 + toPoint E (some (map_to_curve_simple_swu sqrt E.a E.b Z c.2)))
    (f' := fun c => k.mapTotal c.1 + f c.2) fun ⟨t, u⟩ => (map_add T.ψ ..).trans (by simp [f, (T.ψ_total k _).1])]
  refine h f (le_trans (le_of_eq ?_) ((T.swu_collisions ha c s).trans_eq (by rw [T.p_eq])))
  refine (collisions_congr₂ T.φ.toEquiv fun a b => ?_).symm
  simp only [f, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.symm_apply_apply, T.ψ.apply_eq_iff_eq, toPoint_val (Rfc9380.sswu_onCurve c s _),
    Subtype.mk.injEq, Option.some.injEq]

end

end Twin
end HashToGroup
