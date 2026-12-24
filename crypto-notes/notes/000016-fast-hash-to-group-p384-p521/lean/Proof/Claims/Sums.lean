import Spec.Baselines
import Proof.FourthRoot.Relations
import Proof.SumNumbers
import Proof.Twin.Sums
import Theorems.Rfc9380.Parameters

/-! # The claims on sums of two maps and on the variants of the fourth-root map -/
namespace HashToGroup.Claim
open Standards Sp800186
open HashToGroup.Proof (Consts ConstsFourth fibre toPt)
open scoped Classical

/-! ## The total branch and sums of two maps -/
namespace Sums
open Rfc9380 (CMOV SSWU IsSqrt map_to_curve_simple_swu P384_XMD_SHA384_SSWU_RO P521_XMD_SHA512_SSWU_RO)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [OddOrder E]

omit [OddOrder E] in
theorem oddOrder [Admissible E] : OddOrder E := Admissible.oddOrder E

theorem total_branch (t : GF p) : Represents E (TOTAL E t) (totalBranch E t) ∧ totalBranch E t ≠ 0 ∧
    ∀ s, ¬IS_SQUARE (g E (X0 E - ETA E * s ^ 2)) → formB E (s, t) = TOTAL E t := by
  obtain ⟨h1, h2⟩ := (oddTwin E).ψ_total (.byRule _) t
  refine ⟨h2, fun e => Consts.mapTotal_ne_zero _ _ (h1.symm.trans ((congrArg _ e).trans (map_zero _))), fun s hs => ?_⟩
  simp only [formB, lines, TOTAL, Bool.eq_false_iff.2 hs, Twin.CMOV_false, Bool.false_and, Bool.or_false, Twin.CMOV_not]

theorem total_preimages (P : E.Point) : preimages (totalBranch E) P ≤ 2 :=
  (preimages_congr (oddTwin E).φ.toEquiv (oddTwin E).ψ.toEquiv
    (fun t => ((oddTwin E).ψ_total (.byRule _) t).1) P).trans_le (Consts.fibre_mapTotal_le ..)

theorem total_characters (ψ : AddChar E.Point ℂ) (h : ψ ≠ 1) : ‖∑ t, ψ (totalBranch E t)‖ ≤ 2 * √p + 3 := by
  let T := oddTwin E
  have := (Consts.byRule (oddCurve E)).norm_sum_mapTotal_le (ψ.compAddMonoidHom T.ψ.symm) fun e =>
    h (AddChar.ext _ _ fun P => by simpa using DFunLike.congr_fun e (T.ψ P))
  rw [← T.φ.toEquiv.sum_comp] at this
  simpa [← (T.ψ_total (.byRule _) _).1, T.p_eq] using this

/-- A quarter of the points is missed. -/
theorem total_alone : |({P | preimages (totalBranch E) P = 0}.ncard : ℝ) - N E / 4| ≤ 10 * √p + 1 ∧
    (collisions (totalBranch E) : ℝ) ≤ (3 * p + 1) / 2 + 19 * √p ∧
    |bias (totalBranch E) - 1 / 4| ≤ (12 * √p + 2) / N E := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  have e (t) := (T.ψ_total k t).1
  refine ⟨?_, ?_, ?_⟩
  · rw [ncard_congr T.ψ.toEquiv (P := fun P => preimages (totalBranch E) P = 0) (Q := fun P => fibre k.mapTotal P = 0) fun P => by
      rw [preimages_congr T.φ.toEquiv T.ψ.toEquiv e]]
    exact k.abs_card_missed_sub_le
  · rw [collisions_congr₂ T.φ.toEquiv (f' := k.mapTotal) fun a b => by
      rw [← T.ψ.apply_eq_iff_eq, e, e]; rfl]
    exact k.collisions_mapTotal_le
  · rw [bias_congr T.φ.toEquiv T.ψ.toEquiv e]
    exact k.abs_tv_mapTotal_sub_le

/-- The total branch plus any map. -/
theorem bias_add {α : Type} [Fintype α] [Nonempty α] (f : α → E.Point) :
    bias (fun c : GF p × α => totalBranch E c.1 + f c.2)
      ≤ (2 * √p + 3) * √(N E * collisions f - Fintype.card α ^ 2) / (2 * p * Fintype.card α) := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  rw [bias_congr (T.φ.toEquiv.prodCongr (.refl α)) T.ψ.toEquiv
      (f' := fun c => k.mapTotal c.1 + T.ψ (f c.2)) fun c => (map_add T.ψ ..).trans (by rw [(T.ψ_total k _).1]; rfl),
    collisions_congr (f' := fun a => T.ψ (f a)) fun _ _ => T.ψ.apply_eq_iff_eq.symm]
  exact (k.tv_mapTotal_add_le fun a => T.ψ (f a)).trans_eq (by simp only [T.p_eq, T.n_eq])

theorem bias_add_of_preimages (f : GF p → E.Point) (m : ℕ) (h : ∀ P, preimages f P ≤ m) :
    bias (fun c : GF p × GF p => totalBranch E c.1 + f c.2) ≤ (2 * √p + 3) / (2 * p) * √(m * N E / p - 1) := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  rw [bias_congr T.φ₂ T.ψ.toEquiv (f' := fun c => k.mapTotal c.1 + T.ψ (f (T.φ.symm c.2)))
    fun ⟨t, u⟩ => (map_add T.ψ ..).trans (by simp [(T.ψ_total k _).1])]
  refine k.tv_mapTotal_add_le_of_fibre_le (fun u => T.ψ (f (T.φ.symm u))) fun P => ?_
  obtain ⟨P, rfl⟩ := T.ψ.surjective P
  exact (preimages_congr T.φ.toEquiv T.ψ.toEquiv (fun u => by simp) P).symm.trans_le (h P)

theorem inverse (h : p % 8 = 7) {α : Type} (f : α → E.Point) (P : E.Point) :
    Exact (TRYSUM E (fun j => (f j).1) P.1) {c | totalBranch E c.1 + f c.2 = P} := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  refine (exact_congr (.refl _) _ (T.TRYSUM_eq k f P) fun c => ?_).2 (k.trySum_exact _ h _)
  simp [← (T.ψ_total k _).1, ← map_add]

theorem inverse_mean (h : p % 8 = 7) {α : Type} [Fintype α] [Nonempty α] (f : α → E.Point) :
    (∑ P : E.Point, success (TRYSUM E (fun j => (f j).1) P.1)) / N E = p / (2 * N E) := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  have e (P : E.Point) := success_congr (.refl _) (a := TRYSUM E (fun j => (f j).1) P.1)
    (a' := k.trySum (fun j => T.ψ (f j)) (T.ψ P)) fun c => by rw [Equiv.refl_apply, ← T.TRYSUM_eq k, Option.isSome_map]
  have s := HashToGroup.Proof.ExactOn.sum_card_success (k.trySum_exact (fun j => T.ψ (f j)) h)
  rw [← T.ψ.toEquiv.sum_comp] at s
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_prod, HashToGroup.Proof.card_F] at s
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [e, ← Finset.sum_div, ← Nat.cast_sum]
  erw [s]
  simp only [Fintype.card_prod, Fintype.card_bool, T.p_eq]
  push_cast; field_simp

theorem bias_twice : bias (fun c : GF p × GF p => totalBranch E c.1 + totalBranch E c.2)
    ≤ (2 * √p + 3) * √(N E * ((3 * p + 1) / 2 + 19 * √p) - p ^ 2) / (2 * p * p) := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  rw [bias_congr T.φ₂ T.ψ.toEquiv (f' := fun c => k.mapTotal c.1 + k.mapTotal c.2)
    fun ⟨t, u⟩ => (map_add T.ψ ..).trans (congrArg₂ _ (T.ψ_total k _).1 (T.ψ_total k _).1)]
  exact k.tv_mapTotal_add_mapTotal_le.trans_eq (by rw [T.p_eq, T.n_eq])

/-- The sum in the group is the function that the code is compared with. -/
theorem twice_eq (t u : GF p) : (totalBranch E t + totalBranch E u).1 = Baseline.totalTwice E t u := by
  have h (t) : (totalBranch E t).1 = affine (TOTAL E t) := (total_branch E t).1.affine_eq.symm
  rw [Weierstrass.Point.val_add, h, h]; rfl

theorem twice_numbers :
    bias (fun X : Vector Byte (2 * 48) => totalBranch E384 (halves 48 X).1 + totalBranch E384 (halves 48 X).2)
      ≤ 2 ^ (-192.499 : ℝ) ∧
    bias (fun X : Vector Byte (2 * 66) => totalBranch E521 (halves 66 X).1 + totalBranch E521 (halves 66 X).2)
      ≤ 2 ^ (-260.999 : ℝ) :=
  ⟨(twin384.bias_halves (L := 48) rfl (f := fun c => totalBranch E384 c.1 + totalBranch E384 c.2) fun ⟨_, _⟩ =>
      (map_add ..).trans (congrArg₂ _ (twin384.ψ_total _ _).1 (twin384.ψ_total _ _).1)).trans_le
    HashToGroup.Proof.tv_bytes_twice_384,
   (twin521.bias_halves (L := 66) rfl (f := fun c => totalBranch E521 c.1 + totalBranch E521 c.2) fun ⟨_, _⟩ =>
      (map_add ..).trans (congrArg₂ _ (twin521.ψ_total _ _).1 (twin521.ψ_total _ _).1)).trans_le
    HashToGroup.Proof.tv_bytes_twice_521⟩

theorem icart (h : p % 3 = 2) : (∀ u, E.OnCurve (ICART E u)) ∧ ∀ P, preimages (ICART E) P ≤ 4 := by
  let T := oddTwin E
  have e := T.ψ_ICART (OddOrder.a_eq (E := E)) h
  refine ⟨fun u => (e u).1, fun P => ?_⟩
  by_cases hP : E.OnCurve P
  · refine le_trans (le_of_eq (ncard_congr T.φ.toEquiv fun u => ?_))
      ((HashToGroup.Proof.fibre_eq_card _ _).symm.trans_le (HashToGroup.Proof.fibre_icart_le (C := oddCurve E) h (T.ψ ⟨P, hP⟩)))
    change _ ↔ HashToGroup.Proof.icart (T.φ u) = _
    rw [← (e u).2, T.ψ.apply_eq_iff_eq, Subtype.ext_iff]
  · exact ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun u (hu : ICART E u = P) =>
      hP (hu ▸ (e u).1))).trans_le (Nat.zero_le _)

theorem sixth_root (h : p % 12 = 11) (h3 : ¬3 ∣ N E) (t u : GF p) :
    Represents E (SixthRoot.MAP E (t, u)) (toPoint E (ICART E (3 * CMOV t 1 (t = 0))) + totalBranch E u) := ((oddTwin E).sixth (.byRule _) (OddOrder.a_eq (E := E)) h h3 t u).1

theorem bias_sixth_root (h : p % 12 = 11) (h3 : ¬3 ∣ N E) :
    bias (fun tu => point E (SixthRoot.MAP E tu))
      ≤ (2 * √p + 3) * √(N E * (4 * p + 5) - p ^ 2) / (2 * p * p) := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  rw [bias_congr T.φ₂ T.ψ.toEquiv (f := fun tu => point E (SixthRoot.MAP E tu)) (f' := k.sixthMap)
    fun tu => (T.sixth k (OddOrder.a_eq (E := E)) h h3 tu.1 tu.2).2]
  exact (k.tv_sixthMap_le (by rw [T.p_eq]; omega)).trans_eq (by rw [T.p_eq, T.n_eq])

theorem sixth_root_numbers : P384.p % 12 = 11 ∧ ¬3 ∣ N E384 ∧
    bias (fun X : Vector Byte (2 * 48) => point E384 (SixthRoot.MAP E384 (halves 48 X))) ≤ 2 ^ (-191.207 : ℝ) := by
  have h12 : P384.p % 12 = 11 := by decide +kernel
  have h3 : ¬3 ∣ N E384 := by rw [← twin384.n_eq]; decide +kernel
  exact ⟨h12, h3, (twin384.bias_halves (L := 48) rfl (f := fun c => point E384 (SixthRoot.MAP E384 c))
    fun ⟨t, u⟩ => (twin384.sixth _ rfl h12 h3 t u).2).trans_le HashToGroup.Proof.tv_bytes_sixth_384⟩

theorem swu_collisions (Z : GF p) (sqrt : GF p → GF p) (c : SSWU E.a E.b Z) (s : IsSqrt sqrt) :
    collisions (map_to_curve_simple_swu sqrt E.a E.b Z) ≤ 4 * p + 21 :=
  (oddTwin E).swu_collisions (OddOrder.a_eq (E := E)) c s

/-- The total branch plus the map of the suites of RFC 9380. -/
theorem swu_numbers :
    (∀ u, E384.OnCurve (P384_XMD_SHA384_SSWU_RO.f u)) ∧ (∀ u, E521.OnCurve (P521_XMD_SHA512_SSWU_RO.f u)) ∧
    bias (fun X : Vector Byte (2 * 48) =>
      totalBranch E384 (halves 48 X).1 + toPoint E384 (P384_XMD_SHA384_SSWU_RO.f (halves 48 X).2)) ≤ 2 ^ (-191.207 : ℝ) ∧
    bias (fun X : Vector Byte (2 * 66) =>
      totalBranch E521 (halves 66 X).1 + toPoint E521 (P521_XMD_SHA512_SSWU_RO.f (halves 66 X).2)) ≤ 2 ^ (-259.707 : ℝ) := by
  have a384 : E384.a = Rfc9380.P384.A ∧ E384.b = Rfc9380.P384.B := by rw [E384, ← Rfc9380.curves_eq.2.1]; exact ⟨rfl, rfl⟩
  have a521 : E521.a = Rfc9380.P521.A ∧ E521.b = Rfc9380.P521.B := by rw [E521, ← Rfc9380.curves_eq.2.2.1]; exact ⟨rfl, rfl⟩
  have c384 : SSWU E384.a E384.b Rfc9380.P384.Z := by rw [a384.1, a384.2]; exact Rfc9380.P384.recommended.criteria
  have c521 : SSWU E521.a E521.b Rfc9380.P521.Z := by rw [a521.1, a521.2]; exact Rfc9380.P521.recommended.criteria
  have e384 : P384_XMD_SHA384_SSWU_RO.f = fun u => some (map_to_curve_simple_swu
      (Rfc9380.sqrt_ts_ct Rfc9380.P384.Z ·) E384.a E384.b Rfc9380.P384.Z u) := by
    rw [a384.1, a384.2]; rfl
  have e521 : P521_XMD_SHA512_SSWU_RO.f = fun u => some (map_to_curve_simple_swu
      (Rfc9380.sqrt_ts_ct Rfc9380.P521.Z ·) E521.a E521.b Rfc9380.P521.Z u) := by
    rw [a521.1, a521.2]; rfl
  rw [e384, e521]
  exact ⟨Rfc9380.sswu_onCurve c384 (Rfc9380.isSqrt_ts_ct _), Rfc9380.sswu_onCurve c521 (Rfc9380.isSqrt_ts_ct _),
    twin384.bias_swu _ (L := 48) rfl rfl c384 (Rfc9380.isSqrt_ts_ct _) HashToGroup.Proof.tv_bytes_add_384,
    twin521.bias_swu _ (L := 66) rfl rfl c521 (Rfc9380.isSqrt_ts_ct _) HashToGroup.Proof.tv_bytes_add_521⟩

end Sums

/-! ## The fourth-root map for every p ≡ 3 mod 4 -/
namespace AnyPrime
open HashToGroup.FourthRoot.AnyPrime

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [OddOrder E]

theorem power (h : p % 4 = 3) (k : ℕ) (hk : 0 < k ∧ 4 * k ≡ 1 [MOD (p - 1) / 2]) :
    IsRoot (POWER (p := p) k) := by
  intro s q hs hq
  refine ⟨?_, rfl⟩
  have hc : s * q ^ 2 ≠ 0 := mul_ne_zero hs (pow_ne_zero 2 hq)
  obtain ⟨j, hj⟩ : (p - 1) / 2 ∣ 4 * (k - 1) + 3 := by
    have := (Nat.modEq_iff_dvd' (by omega)).1 hk.2.symm
    rwa [show 4 * k - 1 = 4 * (k - 1) + 3 by omega] at this
  have key : (POWER k s q).1 ^ 2 = s * ((s * q ^ 2) ^ ((p - 1) / 2)) ^ j := by
    rw [← pow_mul, ← hj, POWER]; ring
  have one : ((s * q ^ 2) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = Fintype.card (GF p) - 1 by rw [GF.card]; omega,
      FiniteField.pow_card_sub_one_eq_one _ hc]
  rw [key]
  rcases sq_eq_one_iff.1 one with e | e <;> rw [e]
  · simp
  · rcases neg_one_pow_eq_or (GF p) j with e | e <;> simp [e]

theorem exponents : (p % 8 = 7 → 4 * ((p + 1) / 8) ≡ 1 [MOD (p - 1) / 2]) ∧
    (p % 8 = 3 → 4 * ((3 * p - 1) / 8) ≡ 1 [MOD (p - 1) / 2]) :=
  ⟨fun h => ((Nat.modEq_iff_dvd' (by omega)).2 ⟨1, by omega⟩).symm,
   fun h => ((Nat.modEq_iff_dvd' (by omega)).2 ⟨3, by omega⟩).symm⟩

omit [OddOrder E] in
theorem printed (h : p % 8 = 7) : MAP E (POWER ((p + 1) / 8)) = FourthRoot.MAP E := by
  funext ⟨u, v⟩
  simp only [MAP, points, FourthRoot.MAP, FourthRoot.points, FourthRoot.second, POWER, FourthRoot.ROOT, σ, h, if_true,
    mul_one, one_mul, show (p + 1) / 8 - 1 = (p - 7) / 8 by omega]

theorem total (ROOT) (h : IsRoot ROOT) (uv : GF p × GF p) :
    let P1 := (points E ROOT uv).1
    let P2 := (points E ROOT uv).2
    Represents E P1 (point E P1) ∧ Represents E P2 (point E P2) ∧
      Represents E (MAP E ROOT uv) (point E P1 + point E P2) := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  obtain ⟨u, v⟩ := uv
  obtain ⟨e1, e2⟩ := T.any_points_eq k ROOT u v
  obtain ⟨r1, r2⟩ := k.toAny.parts_reps (T.isNestedRoot h) (T.φ u) (T.φ v)
  obtain ⟨a1, a2⟩ := T.ψ_point (e1 ▸ r1)
  obtain ⟨b1, b2⟩ := T.ψ_point (e2 ▸ r2)
  refine ⟨a2, b2, (T.reps_iff _ (point E (points E ROOT (u, v)).1 + point E (points E ROOT (u, v)).2)).2 ?_⟩
  rw [map_add, a1, b1, e1, e2, T.any_MAP_eq k]
  exact k.toAny.code_reps (T.isNestedRoot h) (T.φ u) (T.φ v)

theorem bias_onPairs (ROOT) (h : IsRoot ROOT) :
    bias (fun uv => point E (MAP E ROOT uv))
      ≤ ((√p + 2) * √(4 * N E * (p - 1) - (p - 1) ^ 2) + (√p + 1) * √(8 * N E * (p - 1) - (p - 1) ^ 2)) / (2 * p ^ 2)
        + (2 * p - 1) / p ^ 2 := by
  let T := oddTwin E
  let k := Consts.byRule (oddCurve E)
  rw [bias_congr T.φ₂ T.ψ.toEquiv (f' := k.toAny.map (T.root₂ ROOT)) fun ⟨u, v⟩ =>
    (T.ψ_point (T.any_MAP_eq k ROOT u v ▸ k.toAny.code_reps (T.isNestedRoot h) ..)).1]
  exact k.toAny.tv_map_le (T.isNestedRoot h)

end AnyPrime

/-! ## The fourth-root map: relations and the mean success rate -/
namespace FourthRoot
open HashToGroup.FourthRoot

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E]

omit [Admissible E] in
theorem v_zero (u : GF p) : MAP E (u, 0) = MAP E (u, 1) := by
  simp [MAP, points, Rfc9380.CMOV]

theorem neg (h16 : p % 16 = 15) (u v : GF p) (hu : u ≠ 0) (hv : v ≠ 0) :
    let sq := IS_SQUARE (g E (X0 E + ETA E * u ^ 2))
    FourthRoot.onPairs E (-u, CNEG v sq) = -FourthRoot.onPairs E (u, v) ∧
      point E (points E (-u, CNEG v (!sq))).1 = point E (points E (u, v)).1 ∧
      point E (points E (-u, CNEG v (!sq))).2 = -point E (points E (u, v)).2 := by
  have := Admissible.oddOrder E
  let T := oddTwin E
  let k := ConstsFourth.byRule (oddCurve E) h16
  have h2 : IsSquare k.sqrt2 := HashToGroup.Proof.isSquare_root (by rw [T.p_eq]; omega) _
  have hu' := (map_ne_zero T.φ).2 hu
  have hv' := (map_ne_zero T.φ).2 hv
  have pt (u v) : T.ψ (point E (points E (u, v)).1) = toPt (k.parts (T.φ u) (T.φ v)).1 ∧
      T.ψ (point E (points E (u, v)).2) = toPt (k.parts (T.φ u) (T.φ v)).2 :=
    ⟨(T.ψ_point ((T.points_eq k h2 u v).1 ▸ (k.parts_reps ..).1)).1,
     (T.ψ_point ((T.points_eq k h2 u v).2 ▸ (k.parts_reps ..).2)).1⟩
  have a := k.mapFourth_neg hu' hv'
  have b := k.parts_neg hu' hv'
  simp only [← T.ψ.apply_eq_iff_eq, map_neg, T.ψ_fourthRoot k h2, pt]
  twin T k.toConsts [ite_not]
  exact ⟨by convert a, by convert b.1, by convert b.2⟩

/-- The coins are all pairs (s, bit); those with s = 0 fail. -/
theorem mean_success (h16 : p % 16 = 15) :
    (∑ P : E.Point, success (FourthRoot.TRY E P.1)) / N E = (p - 1) / (2 * N E) := by
  have := Admissible.oddOrder E
  let T := oddTwin E
  let k := ConstsFourth.byRule (oddCurve E) h16
  have h2 : IsSquare k.sqrt2 := HashToGroup.Proof.isSquare_root (by rw [T.p_eq]; omega) _
  have e (P : E.Point) := success_congr (T.φ.toEquiv.prodCongr (.refl Bool)) (a := FourthRoot.TRY E P.1)
    (a' := k.sampleFourth (T.ψ P)) fun ⟨s, b⟩ => by
      rw [← Option.isSome_map (f := T.φ₂), T.fourthRoot_TRY_eq k h2]; rfl
  have s := k.sum_card_sampleFourth
  rw [← T.ψ.toEquiv.sum_comp] at s
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [e, ← Finset.sum_div, ← Nat.cast_sum]
  erw [s]
  rw [Fintype.card_prod, HashToGroup.Proof.card_F, Fintype.card_bool, T.p_eq, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast; field_simp

end FourthRoot

end HashToGroup.Claim
