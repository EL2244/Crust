import Proof.Claims.Bytes
import Proof.Claims.Count
import Proof.Derive.FurtherCounts
import Proof.Sharp.DeriveBytes
import Proof.Tiling

/-! # Lines, special inputs, attained counts and decimal exponents -/
namespace HashToGroup
open Standards hiding Pt IsAff coords Bytes
open Sp800186 HashToGroup.Game
open Sec1 (clog2)
open HashToGroup.Proof (Consts k384 k521 fibre tv toField pads excess derive toBytes)
open scoped Classical

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

theorem halves_append (L : ℕ) (A X : Vector Byte L) (Y : Vector Byte (2 * L)) (h : Y.toList = A.toList ++ X.toList) :
    halves (p := p) L Y = (half A.toList, half X.toList) := by
  simp only [halves, h, List.take_left', List.drop_left', Vector.length_toList]

theorem onBytes_append (E : Weierstrass (GF p)) (L : ℕ) (A X : Vector Byte L) (Y : Vector Byte (2 * L))
    (h : Y.toList = A.toList ++ X.toList) : onBytes E L Y = onPairs E (half A.toList, half X.toList) := by
  rw [← halves_append L A X Y h]; rfl

/-- A half as a vector of bytes and as a function. -/
def halfEquiv (C : HashToGroup.Proof.Curve) [C.Layout] : Vector Byte C.bytes ≃ HashToGroup.Proof.Bytes C where
  toFun X i := X[i.val].toFin
  invFun b := .ofFn fun i => .ofFin (b i)
  left_inv X := by ext; simp
  right_inv b := by ext; simp

namespace Twin
variable {E : Weierstrass (GF p)} [E.Smooth] {C : HashToGroup.Proof.Curve} (T : Twin E C)

theorem ψ_eq_base (k : Consts C) (P : E.Point) : T.ψ P = k.base ↔ P.1 = some (P0 E) := by
  rw [← T.isP0_iff k]
  refine ⟨fun e => ⟨e ▸ (k.isP0_iff k.base_ne_zero).2 rfl, fun z => k.base_ne_zero (by rw [← e, z, map_zero])⟩, fun e => ?_⟩
  exact (k.isP0_iff ((map_ne_zero_iff _ T.ψ.injective).2 e.2)).1 e.1

theorem affine_eq_P0 (k : Consts C) (st) : affine (formB E st) = some (P0 E) ↔ k.mapCore (T.φ₂ st) = k.base := by
  obtain ⟨e, r⟩ := T.ψ_formB k st
  rw [r.affine_eq, ← e, ψ_eq_base]

include T in
theorem exists_count (k : Consts C) {n : ℕ} (h : ∃ P, P ≠ 0 ∧ ¬k.IsP0 P ∧ fibre k.mapMixed P = n) :
    ∃ P : E.Point, P.1 ≠ some (P0 E) ∧ preimages (onPairs E) P = n := by
  obtain ⟨P, -, hP0, e⟩ := h
  obtain ⟨P, rfl⟩ := T.ψ.surjective P
  exact ⟨P, fun h => hP0 ((T.isP0_iff k P).2 h).1, (T.preimages_onPairs k P).trans e⟩

variable [C.Layout]

theorem φ_half (X : Vector Byte C.bytes) : T.φ (half X.toList) = toField (halfEquiv C X) := by
  rw [half, toField, T.bits_eq, OS2IP_eq _ Vector.length_toList (halfEquiv C X) fun i => by simp [halfEquiv]]
  exact map_natCast T.φ _

variable {L : ℕ} (hL : C.bytes = L)
include T hL

theorem preimages_half (f : GF p → E.Point) (P : E.Point) {m : ℕ} (h : preimages f P ≤ m) :
    preimages (fun X : Vector Byte L => f (half X.toList)) P ≤ pads C * (m + min m (excess C)) := by
  subst hL
  rw [preimages_congr T.φ.toEquiv T.ψ.toEquiv (f' := fun x => T.ψ (f (T.φ.symm x))) (fun x => by simp)] at h
  rw [preimages_congr (halfEquiv C) T.ψ.toEquiv (f' := fun b => T.ψ (f (T.φ.symm (toField b)))) fun X => by
    simp [← T.φ_half]]
  exact HashToGroup.Proof.fibre_bytes_le _ _ h

theorem half_not (hp : C.p + 1 = 2 ^ C.bits) (X : Vector Byte L) :
    half (p := p) (X.map (~~~·)).toList = -half X.toList := by
  subst hL
  refine T.φ.injective ?_
  rw [map_neg, φ_half, φ_half, ← HashToGroup.Proof.toField_rev hp]
  congr 1; funext i; simp [halfEquiv]

theorem preimages_onBytes (k : Consts C) (P : E.Point) : preimages (onBytes E L) P = fibre (derive k) (T.ψ P) := by
  subst hL; exact preimages_congr (inputEquiv C) T.ψ.toEquiv (T.ψ_onBytes k) P

theorem bias_pair : bias (halves (p := p) L) =
    tv fun b : HashToGroup.Proof.Bytes C × HashToGroup.Proof.Bytes C => (toField b.1, toField b.2) := by
  subst hL
  exact bias_congr ((inputEquiv C).trans (.ofBijective _ HashToGroup.Proof.halves_bijective)) T.φ₂ T.halves_eq

theorem jointDist_bits (k : Consts C) (m) :
    jointDist (onBytes E L) (fun P coins => (INVERT_BYTES E L m P.1 coins).getD 0) =
      jointDist (derive k) (toBytes k.attemptBytes m) := by
  subst hL
  refine jointDist_congr _ T.ψ.toEquiv (T.coinsEquiv ((Equiv.refl Bool).prodCongr (halfEquiv C)) m)
    (T.ψ_onBytes k) fun P c => ?_
  rw [k.toBytes_attemptBytes]
  refine (getD_eq (T.INVERT_eq k m P _)).trans ((toBytes_eq ..).symm.trans (congrArg _ ?_))
  exact Prod.ext (funext fun i => Prod.ext rfl (T.φ_half _)) rfl

end Twin

namespace Claim
variable (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

theorem cubic : Irreducible (Polynomial.X ^ 3 - 3 * Polynomial.X + Polynomial.C E.b) ∧
    ∀ (K : Type) [Field K] (φ : GF p →+* K) (x : K),
      let turn (x : K) := φ (X1 E) - φ (ETA E) ^ 2 / (x - φ (X0 E))
      (x ≠ φ (X0 E) → x ≠ φ (X1 E) → turn (turn (turn x)) = x) ∧
        (x ^ 3 - 3 * x + φ E.b = 0 → turn x ^ 3 - 3 * turn x + φ E.b = 0 ∧ turn x ≠ x) := by
  let T := twin E
  let k := Consts.byRule (curve E)
  refine ⟨?_, fun K _ φ x => ?_⟩
  · refine (MulEquiv.irreducible_iff (Polynomial.mapEquiv T.φ)).1 ?_
    have := HashToGroup.Proof.irreducible_cubic (curve E)
    unfold HashToGroup.Proof.cubic at this
    convert this
    simp [T.φ_b]
  · have e := And.intro (k.turn_turn_turn (φ.comp T.φ.symm) (x := x)) (k.turn_root (φ.comp T.φ.symm) (x := x))
    simpa only [Consts.turn, ← T.φ_ETA k, ← T.φ_X0 k, ← T.φ_X1 k, ← T.φ_b, RingHom.comp_apply, RingHom.coe_coe,
      RingEquiv.symm_apply_apply] using e

theorem first_abscissa : {t | IsSquare (g E (X0 E + ETA E * t ^ 2))}.ncard = (p - 1) / 2 :=
  let k := Consts.byRule (curve E)
  (ncard_congr (twin E).φ.toEquiv fun t => by
    simp [(twin E).isSquare_iff, (twin E).φ_ETA k, (twin E).φ_X0 k]).trans k.card_total_sq

theorem on_line (h0 h1 d0 d1 : GF p) (hs : d0 + d1 ≠ 0) (ht : d0 + 2 * d1 ≠ 0) (P : E.Point) :
    preimages (fun j => onPairs E (h0 + j * d0, h1 + j * d1)) P ≤ if P.1 = some (P0 E) then 3 else 2 := by
  let T := twin E
  let k := Consts.byRule (curve E)
  rw [preimages_congr T.φ.toEquiv T.ψ.toEquiv (f' := fun j => k.mapMixed (T.φ h0 + j * T.φ d0, T.φ h1 + j * T.φ d1))
    fun j => by simp [T.ψ_onPairs k]]
  have h := k.fibre_direction (T.φ h0) (T.φ h1) (d := T.φ d0) (e := T.φ d1)
    (by simpa using (map_ne_zero T.φ).2 hs) (by simpa using (map_ne_zero T.φ).2 ht) (T.ψ P)
  by_cases z : P = 0
  · have : ∀ h, k.mapMixed h ≠ 0 := fun _ => k.mapCore_ne_zero _ _
    simp [z, fibre, this]
  · rwa [if_congr (Iff.symm ((and_iff_left z).symm.trans (T.isP0_iff k P))) rfl rfl]

theorem fixed_s (s t : GF p) (good : IS_SQUARE (g E (X0 E - ETA E * s ^ 2))) :
    point E (formB E (s, t)) = if odd t then -point E (formB E (s, 0)) else point E (formB E (s, 0)) := by
  let T := twin E
  let k := Consts.byRule (curve E)
  refine T.ψ.injective ?_
  rw [apply_ite T.ψ, map_neg, (T.ψ_formB k _).1, (T.ψ_formB k _).1, T.φ₂_mk, T.φ₂_mk, map_zero,
    k.mapCore_good ((T.good_iff k s).1 good), if_congr (T.odd_iff t) rfl rfl]

theorem fixed_t (s s' t : GF p) (h : ¬IS_SQUARE (g E (X0 E - ETA E * s ^ 2)))
    (h' : ¬IS_SQUARE (g E (X0 E - ETA E * s' ^ 2))) : formB E (s, t) = formB E (s', t) := by
  simp only [formB, lines, eq_false_of_ne_true h, eq_false_of_ne_true h', Bool.false_and, Rfc9380.CMOV, if_true]

theorem t_zero (s : GF p) :
    affine (formB E (s, 0)) = some (P0 E) ↔ s = 0 ∨ ¬IS_SQUARE (g E (X0 E - ETA E * s ^ 2)) := by
  let k := Consts.byRule (curve E)
  rw [(twin E).affine_eq_P0 k, Twin.φ₂_mk, map_zero, k.mapCore_t_zero, (twin E).good_iff k, map_eq_zero]

theorem through_origin (P : E.Point) (hP0 : P.1 = some (P0 E)) :
    preimages (fun h => onPairs E (h, -h)) P = (p + 1) / 2 ∧ preimages (fun h => onPairs E (h, -h)) (-P) = (p - 1) / 2 ∧
      (2 * preimages (fun h => onPairs E (-2 * h, h)) P : ℤ) = p + 1 + 2 * τ E := by
  let T := twin E
  let k := Consts.byRule (curve E)
  have e {f f'} (h P) := preimages_congr T.φ.toEquiv T.ψ.toEquiv (f := f) (f' := f') h P
  have e1 := e (f := fun h => onPairs E (h, -h)) (f' := fun h => k.mapMixed (h, -h)) fun h => by simp [T.ψ_onPairs k]
  have e2 := e (f := fun h => onPairs E (-2 * h, h)) (f' := fun h => k.mapMixed (-2 * h, h)) fun h => by
    simp [T.ψ_onPairs k]
  have b : T.ψ.toEquiv P = k.base := (T.ψ_eq_base k P).2 hP0
  have b' : T.ψ.toEquiv (-P) = -k.base := b ▸ map_neg T.ψ P
  rw [e1, e1, e2, b, b', k.fibre_neg_two, ← T.trace_eq]
  refine ⟨k.fibre_neg.1, k.fibre_neg.2, ?_⟩
  have : _ = (p : ℤ) - 1 + _ := k.bad_eq
  omega

theorem zero_input : affine (DERIVE E L 0) = some (P0 E) := by
  have h (n : ℕ) : half (p := p) (List.replicate n 0) = 0 := by simp [half, Rfc8017.OS2IP, natOfBytesBE_eq]; rfl
  have : mix (halves (p := p) L 0) = (0, 0) := by
    have : (0 : Vector Byte (2 * L)).toList = List.replicate (2 * L) 0 := Vector.toList_replicate
    simp only [halves, this, List.take_replicate, List.drop_replicate, h, mix, add_zero]
  rw [DERIVE, this, t_zero]; exact .inl rfl

theorem complement_521 (X : Vector Byte 66) :
    (mix (halves (p := P521.p) 66 (X ++ X.map (~~~·)))).1 = 0 ∧
      (affine (DERIVE E521 66 (X ++ X.map (~~~·)))).map (·.1) = some (X0 E521) := by
  have h := twin521.half_not (L := 66) rfl (by decide +kernel) X
  have e : mix (halves (p := P521.p) 66 (X ++ X.map (~~~·))) = (0, -half X.toList) := by
    rw [halves_append 66 _ _ _ Vector.toList_append, h]; simp [mix]
  refine ⟨by rw [e], ?_⟩
  have := admissible.2
  rw [DERIVE, e, abscissa]
  have : IS_SQUARE (g E521 (X0 E521 - ETA E521 * 0 ^ 2)) := (twin521.good_iff k521.toConsts 0).2 (by
    rw [map_zero]; exact Consts.good_zero _)
  simp only [this, if_true, show odd (0 : GF P521.p) = false by decide +kernel]
  simp

private theorem add_not : ∀ X : List Byte, natOfBytesLE X + natOfBytesLE (X.map (~~~·)) + 1 = 256 ^ X.length
  | [] => rfl
  | x :: X => by
    have := add_not X
    have := x.isLt
    simp only [natOfBytesLE, List.map, List.foldr, List.length, BitVec.toNat_not, pow_succ] at *
    omega

/-- On P-384 it fixes s at a good value, so that the output is one of two opposite points, other than ±P0. -/
theorem complement_384 (X : Vector Byte 48) :
    let s : GF P384.p := .ofNat _ (2 ^ 384 - 1)
    let Q := point E384 (formB E384 (s, 0))
    IS_SQUARE (g E384 (X0 E384 - ETA E384 * s ^ 2)) ∧ Q.1.map (·.1) ≠ some (X0 E384) ∧
      (mix (halves (p := P384.p) 48 (X ++ X.map (~~~·)))).1 = s ∧
      (onBytes E384 48 (X ++ X.map (~~~·)) = Q ∨ onBytes E384 48 (X ++ X.map (~~~·)) = -Q) := by
  intro s Q
  have e : (mix (halves (p := P384.p) 48 (X ++ X.map (~~~·)))).1 = s := by
    have := add_not X.toList.reverse
    rw [List.map_reverse, List.length_reverse, Vector.length_toList] at this
    rw [halves_append 48 _ _ _ Vector.toList_append, mix, half, half, order.2.2.1, Vector.toList_map,
      Rfc8017.OS2IP, Rfc8017.OS2IP, natOfBytesBE, natOfBytesBE, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact (Nat.cast_add ..).symm.trans (congrArg _ (by omega))
  have := admissible.1
  have h := fixed_s E384 s (mix (halves (p := P384.p) 48 (X ++ X.map (~~~·)))).2 (by decide +kernel)
  refine ⟨by decide +kernel, ?_, e, ?_⟩
  · rw [← (twin384.ψ_formB k384.toConsts (s, 0)).2.affine_eq]; decide +kernel
  rw [onBytes, DERIVE, ← Prod.mk.eta (p := mix _), e, h]
  split <;> simp [Q]

theorem count_neg_P0 (P : E.Point) (hP0 : P.1 = some (P0 E)) : preimages (onPairs E) (-P) = p - 1 + τ E := by
  let k := Consts.byRule (curve E)
  rw [(twin E).preimages_onPairs k, map_neg, ((twin E).ψ_eq_base k P).2 hP0, k.fibre_neg_base, ← (twin E).trace_eq]
  have := k.bad_eq; have := (curve E).p_mod_four
  change (((p - 1) / 2 + k.bad : ℕ) : ℤ) = _
  change _ = (p : ℤ) - 1 + _ at *
  omega

theorem success_P0 : success (TRY E (P0 E)) = (p + τ E) / (2 * p) := by
  let k := Consts.byRule (curve E)
  obtain ⟨⟨P, h⟩, e⟩ := (twin E).ψ.surjective k.base
  obtain rfl : P = some (P0 E) := ((twin E).ψ_eq_base k _).1 e
  rw [(twin E).success_TRY k (Admissible.p_mod E) _ h, e, ← (twin E).trace_eq]
  congr 1; exact_mod_cast k.card_sampleMixed_base

theorem bias_onPairs_lt (h : 0 < τ E) : bias (onPairs E) < (2 * τ E + 3) / (4 * p) := by
  rw [← (twin E).trace_eq] at h ⊢
  rw [(twin E).bias_onPairs (.byRule _)]
  exact Consts.tv_mapMixed_lt _ h

theorem count_attained :
    (∀ n ∈ [(P384.p : ℤ) - 1, P384.p - 1 + 2 * τ E384], ∃ P : E384.Point,
      P.1 ≠ some (P0 E384) ∧ preimages (onPairs E384) P = n) ∧
    ∀ n ∈ [(P521.p : ℤ) - 1, P521.p - 1 + 2 * τ E521], ∃ P : E521.Point,
      P.1 ≠ some (P0 E521) ∧ preimages (onPairs E521) P = n := by
  obtain ⟨P, h, e⟩ := twin384.exists_count _ HashToGroup.Proof.exists_min_384
  obtain ⟨Q, h', e'⟩ := twin384.exists_count _ HashToGroup.Proof.exists_max_384
  obtain ⟨R, g, f⟩ := twin521.exists_count _ HashToGroup.Proof.exists_min_521
  obtain ⟨S, g', f'⟩ := twin521.exists_count _ HashToGroup.Proof.exists_max_521
  have a := k384.toConsts.bad_eq; have b := k521.toConsts.bad_eq
  have := HashToGroup.Proof.P384.three_lt_p; have := HashToGroup.Proof.P521.three_lt_p
  simp only [twin384.p_eq, twin521.p_eq, twin384.trace_eq, twin521.trace_eq] at *
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨⟨P, h, by omega⟩, Q, h', by omega⟩, ⟨R, g, by omega⟩, S, g', by omega⟩

theorem bias_halves (E : Weierstrass (GF p)) [Admissible E] (hL : clog2 p ≤ 8 * L)
    (h : (2 ^ clog2 p) ^ 2 ≤ 2 * p ^ 2) :
    bias (halves (p := p) L) = (2 * p - 2 ^ clog2 p) ^ 2 * (1 / p ^ 2 - 1 / (2 ^ clog2 p) ^ 2) := by
  let _ : (curve E).Layout := ⟨L, hL⟩
  rw [(twin E).bias_pair (L := L) rfl, HashToGroup.Proof.tv_toField_pair (C := curve E) h, Nat.cast_sub (curve E).p_upper.le]
  push_cast
  change (p - (2 ^ clog2 p - p) : ℝ) ^ 2 * _ = _
  congr 2; ring

theorem on_lines_384 (A : Vector Byte 48) (P : E384.Point) :
    ∀ f ∈ [fun X => onBytes E384 48 (A ++ X), fun X => onBytes E384 48 (X ++ A), fun X => onBytes E384 48 (X ++ X)],
      preimages (α := Vector Byte 48) f P ≤ if P.1 = some (P0 E384) then 6 else 4 := by
  have e (m : ℕ) {f} (h : preimages f P ≤ m) := twin384.preimages_half (L := 48) rfl f P h
  have := admissible.1
  have := on_lines E384 (half A.toList) P
  have a (A X : Vector Byte 48) := onBytes_append E384 48 A X (A ++ X) Vector.toList_append
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, a] at this ⊢
  refine ⟨(e _ this.1).trans ?_, (e _ this.2.1).trans ?_, (e _ this.2.2).trans ?_⟩ <;> split <;> decide +kernel

theorem exponents_384 :
    (τ E384 : ℝ) ∈ Set.Icc (2 ^ (189.823 : ℝ)) (2 ^ (189.824 : ℝ)) ∧
    (τ E384 : ℝ) / P384.p ∈ Set.Icc (2 ^ (-194.177 : ℝ)) (2 ^ (-194.176 : ℝ)) ∧
    bias (halves (p := P384.p) 48) ∈ Set.Icc (2 ^ (-255 : ℝ)) (2 ^ (-254.999 : ℝ)) := by
  rw [← twin384.trace_eq, twin384.bias_pair (L := 48) rfl]
  exact ⟨HashToGroup.Proof.trace_384, by simpa only [twin384.p_eq] using HashToGroup.Proof.trace_div_384, HashToGroup.Proof.bias_384⟩

theorem pointwise_decimal_384 (P) (h : E384.OnCurve (some P)) (hP0 : P ≠ P0 E384) :
    |(preimages (onPairs E384) ⟨_, h⟩ : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 2 ^ (-194.176 : ℝ) ∧
    |(preimages (onBytes E384 48) ⟨_, h⟩ : ℝ) / 256 ^ 96 * P384.n - 1| ≤ 2 ^ (-194.176 : ℝ) ∧
    |success (TRY E384 P) - 1 / 2| ≤ 2 ^ (-194.176 : ℝ) := by
  obtain ⟨h0, hP0⟩ := twin384.not_isP0 k384.toConsts (P := ⟨some P, h⟩) nofun (by simpa using hP0)
  have e : (256 : ℝ) ^ 96 = Fintype.card (HashToGroup.Proof.Input HashToGroup.Proof.P384) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]; rfl
  rw [twin384.preimages_onPairs k384.toConsts, twin384.preimages_onBytes (L := 48) rfl k384.toConsts,
    twin384.success_TRY k384.toConsts admissible.1.p_mod P h, ← order.1, ← twin384.n_eq,
    div_mul_eq_mul_div, div_mul_eq_mul_div, e]
  exact ⟨by simpa only [twin384.p_eq, Nat.cast_pow] using HashToGroup.Proof.pointwise_field_384 h0 hP0,
    HashToGroup.Proof.pointwise_bytes_384 h0 hP0, HashToGroup.Proof.success_decimal_384 h0 hP0⟩

theorem on_lines_521 (A : Vector Byte 66) (P : E521.Point) :
    ∀ f ∈ [fun X => onBytes E521 66 (A ++ X), fun X => onBytes E521 66 (X ++ A), fun X => onBytes E521 66 (X ++ X)],
      preimages (α := Vector Byte 66) f P ≤ if P.1 = some (P0 E521) then 512 else 384 := by
  have e (m : ℕ) {f} (h : preimages f P ≤ m) := twin521.preimages_half (L := 66) rfl f P h
  have := admissible.2
  have := on_lines E521 (half A.toList) P
  have a (A X : Vector Byte 66) := onBytes_append E521 66 A X (A ++ X) Vector.toList_append
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, a] at this ⊢
  refine ⟨(e _ this.1).trans ?_, (e _ this.2.1).trans ?_, (e _ this.2.2).trans ?_⟩ <;> split <;> decide +kernel

theorem exponents_521 :
    (τ E521 : ℝ) ∈ Set.Icc (2 ^ (258.506 : ℝ)) (2 ^ (258.507 : ℝ)) ∧
    (τ E521 : ℝ) / P521.p ∈ Set.Icc (2 ^ (-262.494 : ℝ)) (2 ^ (-262.493 : ℝ)) ∧
    bias (halves (p := P521.p) 66) ∈ Set.Icc (2 ^ (-520.001 : ℝ)) (2 ^ (-520 : ℝ)) := by
  rw [← twin521.trace_eq, twin521.bias_pair (L := 66) rfl]
  exact ⟨HashToGroup.Proof.trace_521, by simpa only [twin521.p_eq] using HashToGroup.Proof.trace_div_521, HashToGroup.Proof.bias_521⟩

theorem pointwise_decimal_521 (P) (h : E521.OnCurve (some P)) (hP0 : P ≠ P0 E521) :
    |(preimages (onPairs E521) ⟨_, h⟩ : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 2 ^ (-262.493 : ℝ) ∧
    |(preimages (onBytes E521 66) ⟨_, h⟩ : ℝ) / 256 ^ 132 * P521.n - 1| ≤ 2 ^ (-262.493 : ℝ) ∧
    |success (TRY E521 P) - 1 / 2| ≤ 2 ^ (-262.493 : ℝ) := by
  obtain ⟨h0, hP0⟩ := twin521.not_isP0 k521.toConsts (P := ⟨some P, h⟩) nofun (by simpa using hP0)
  have e : (256 : ℝ) ^ 132 = Fintype.card (HashToGroup.Proof.Input HashToGroup.Proof.P521) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]; rfl
  rw [twin521.preimages_onPairs k521.toConsts, twin521.preimages_onBytes (L := 66) rfl k521.toConsts,
    twin521.success_TRY k521.toConsts admissible.2.p_mod P h, ← order.2.1, ← twin521.n_eq,
    div_mul_eq_mul_div, div_mul_eq_mul_div, e]
  exact ⟨by simpa only [twin521.p_eq, Nat.cast_pow] using HashToGroup.Proof.pointwise_field_521 h0 hP0,
    HashToGroup.Proof.pointwise_bytes_521 h0 hP0, HashToGroup.Proof.success_decimal_521 h0 hP0⟩

theorem indifferentiable_bits (M : Type) [DecidableEq M] :
    Indifferentiable (M := M) (onBytes E384 48)
      (samplerSim fun P coins => (INVERT_BYTES E384 48 256 P.1 coins).getD 0) (2 ^ (-196.176 : ℝ)) ∧
    Indifferentiable (M := M) (onBytes E521 66)
      (samplerSim fun P coins => (INVERT_BYTES E521 66 320 P.1 coins).getD 0) (2 ^ (-264.493 : ℝ)) :=
  ⟨indifferentiable_of_sampler _ _ ((twin384.jointDist_bits (L := 48) rfl _ 256).trans_le
      HashToGroup.Proof.jointDist_bytes_sharp_384),
   indifferentiable_of_sampler _ _ ((twin521.jointDist_bits (L := 66) rfl _ 320).trans_le
      HashToGroup.Proof.jointDist_bytes_sharp_521)⟩

end Claim
end HashToGroup
