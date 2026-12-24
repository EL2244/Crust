import Theorems.Curve.Chord
import Theorems.Rfc9380Second.Roots

/-! Isogenies, rational maps, encodings and the search for `Z`. -/
namespace Standards.Rfc9380Second
open Entries Spec Polynomial WeierstrassCurve

variable {F : Type} [Field F] [DecidableEq F] {A B A' B' J K a d s t v w x y : F}

omit [DecidableEq F] in
theorem eval_polynomial (k : List F) (x : F) : (polynomial k).eval x = evaluate k x := by
  induction k with
  | nil => simp [polynomial, evaluate]
  | cons c k ih =>
    simp only [polynomial, eval_finsetSum, eval_monomial, evaluate, List.foldr_cons] at *
    simp [Fin.sum_univ_succ, ← ih, Finset.mul_sum, pow_succ, mul_comm, mul_assoc]

/-- 6.6.3. -/
theorem Isogeny.map_iff (φ : Isogeny F) (P : (short A' B').Point) (Q : (short A B).Point) :
    φ.map (coords 1 P) = coords 1 Q ↔
      IsoMap (polynomial φ.xNum) (polynomial φ.xDen) (polynomial φ.yNum) (polynomial φ.yDen) P Q := by
  constructor
  · rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩ <;> simp only [coords, map, div_one, one_pow] <;>
      intro e
    · exact .identity
    · cases e
    · exact .exception (by simpa [eval_polynomial, or_iff_not_imp_left] using e)
    · split_ifs at e with z
      obtain ⟨rfl, rfl⟩ := e
      have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 z)
      exact .finite (by simpa [eval_polynomial] using z) (by simp [eval_polynomial, *]) (by simp [eval_polynomial, *])
  · rintro (_ | z | ⟨z, e₁, e₂⟩) 
    · rfl
    · exact if_yes (by simpa [eval_polynomial] using z) ..
    · simp only [IsRoot, eval_mul, eval_polynomial] at z e₁ e₂
      have ⟨n₁, n₂⟩ := not_or.1 (mt mul_eq_zero.2 z)
      simp [coords, map, ← e₁, ← e₂, n₁, n₂]

/-- 6.8.1. -/
theorem Ratios.edwards_iff (R : Ratios F) : R.edwards = (v, w) ↔ RationalMap R.xn R.xd R.yn R.yd v w := by
  unfold edwards RationalMap; split_ifs with z
  · simp [z, eq_comm]
  · have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 z)
    simp [div_eq_iff, eq_comm (b := R.xn), eq_comm (b := R.yn), *]

/-- 8.5, 8.6: the maps are those of RFC 7748. -/
theorem birational_affine (P) : (birational Rfc7748.sqrtMinus486664 P).affine = Rfc7748.curve25519.toEdwards P := rfl

omit [DecidableEq F] in
theorem fourIsogeny_eq : fourIsogeny (s, t) = ⟨4 * t * (s ^ 2 - 1), s ^ 4 - 2 * s ^ 2 + 4 * t ^ 2 + 1,
    -(s ^ 5 - 2 * s ^ 3 - 4 * s * t ^ 2 + s), s ^ 5 - 2 * s ^ 2 * t ^ 2 - 2 * s ^ 3 - 2 * t ^ 2 + s⟩ := by
  rw [fourIsogeny]; congr 1 <;> ring

/-- D.1. -/
theorem Lawful.montyToEdw_eq [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F] {β} (h : Lawful (F := F) β) (P : F × F) :
    montyToEdw P = (birational 1 P).edwards := by
  obtain ⟨s, t⟩ := P
  simp only [montyToEdw, birational, Ratios.edwards, h.inv0_eq, mul_comm t, inv_eq_zero]
  split_ifs with z
  · simp [z]
  · have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 z)
    refine Prod.ext ?_ ?_ <;> field_simp

private theorem onCurve_edwards {R : Ratios F}
    (h : a * (R.xn * R.yd) ^ 2 + (R.yn * R.xd) ^ 2 = (R.xd * R.yd) ^ 2 + d * (R.xn * R.yn) ^ 2) :
    Edwards.OnCurve ⟨a, d⟩ R.edwards := by
  unfold Ratios.edwards; split_ifs with z
  · simp [Edwards.OnCurve]
  · have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 z)
    simp only [Edwards.OnCurve]; field_simp; linear_combination h

/-- 6.8.1, D.1: the birational map lands on the twisted Edwards curve. -/
theorem onCurve_birational {c : F} (ha : c ^ 2 * a * K = J + 2) (hd : c ^ 2 * d * K = J - 2) (hK : K ≠ 0)
    (h : OnMontgomery J K s t) : Edwards.OnCurve ⟨a, d⟩ (birational c (s, t)).edwards :=
  onCurve_edwards <| mul_left_cancel₀ hK <| by
    simp only [birational, OnMontgomery] at *
    linear_combination s ^ 2 * (s + 1) ^ 2 * ha - s ^ 2 * (s - 1) ^ 2 * hd - 4 * s * h

/-- 8.6: so does the 4-isogeny. -/
theorem onCurve_fourIsogeny (hd : J = 2 - 4 * d) (h : OnMontgomery J 1 s t) :
    Edwards.OnCurve ⟨1, d⟩ (fourIsogeny (s, t)).edwards :=
  onCurve_edwards <| by simp only [fourIsogeny, OnMontgomery] at *; grind

omit [DecidableEq F] in
/-- D.1: the two conversions of coefficients are inverse. -/
theorem edwardsOfMontgomery_montgomeryOfEdwards (two : (2 : F) ≠ 0) (h : a ≠ d) :
    edwardsOfMontgomery (montgomeryOfEdwards a d).1 (montgomeryOfEdwards a d).2 = (a, d) := by
  have := sub_ne_zero.2 h
  have : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
  refine Prod.ext ?_ ?_ <;> simp only [edwardsOfMontgomery, montgomeryOfEdwards] <;> field_simp <;> ring

/-- D.1: the inverse map. -/
theorem edwToMonty_birational (two : (2 : F) ≠ 0) (hs : s ≠ 0) (ht : t * (s + 1) ≠ 0) :
    edwToMonty (birational 1 (s, t)).edwards = some (s, t) := by
  have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 ht)
  have e : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by field_simp; ring
  have : (s - 1) / (s + 1) ≠ 1 := fun z => by rw [z, sub_self, eq_comm] at e; simp [*] at e
  simp only [birational, Ratios.edwards, edwToMonty, ht, ite_false, e]
  rw [if_no (by simp [*])]; congr 2 <;> field_simp <;> ring

omit [DecidableEq F] in
/-- D.2. -/
theorem weierstrass_iff (three : (3 : F) ≠ 0) (hK : K ≠ 0) :
    weierstrassToMonty J K (montyToWeierstrass J K (s, t)) = (s, t) ∧
    montyToWeierstrass J K (weierstrassToMonty J K (x, y)) = (x, y) ∧
    (OnMontgomery J K s t ↔ Weierstrass.OnCurve ⟨(weierstrassOfMontgomery J K).1, (weierstrassOfMontgomery J K).2⟩
      (some (montyToWeierstrass J K (s, t)))) := by
  simp only [weierstrassToMonty, montyToWeierstrass, weierstrassOfMontgomery, Weierstrass.OnCurve, OnMontgomery, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  exacts [by simp, by simp, ⟨fun h => by linear_combination 3 ^ 3 * h,
    fun h => mul_left_cancel₀ (pow_ne_zero 3 three) (by linear_combination h)⟩]

omit [DecidableEq F] in
/-- G.1. -/
theorem projective (R : Ratios F) (hx : R.xd ≠ 0) (hy : R.yd ≠ 0) (P : F × F) :
    affineOfHomogeneous R.homogeneous = R.affine ∧ affineOfJacobian R.jacobian = R.affine ∧
    affineOfHomogeneous (projectiveOfAffine P) = P ∧ affineOfJacobian (projectiveOfAffine P) = P := by
  simp only [affineOfHomogeneous, affineOfJacobian, projectiveOfAffine, Ratios.homogeneous, Ratios.jacobian, Ratios.affine,
    Prod.mk.injEq]
  field_simp; simp

/-- 3, 7: `ι` gives the coordinates of the elements of a group `G`. -/
theorem Suite.encode_iff [Entries F] (S : Suite F) {G : Type} [AddCommGroup G] {ι : G → S.E.Point} (inj : ι.Injective)
    (add : ∀ P Q, S.E.add (ι P) (ι Q) = ι (P + Q)) (mul : ∀ k P, S.E.mul k (ι P) = ι (k • P))
    {sqrt} {Maps : F → G → Prop} (maps : ∀ u Q, S.f.map sqrt u = ι Q ↔ Maps u Q) (total : ∀ u, ∃ Q, Maps u Q)
    {e DST msg P} : S.encode sqrt e DST msg = .ok (ι P) ↔
      ∃ u, S.hash DST msg e.count = .ok u ∧ Encodes Maps S.hEff (fun i : Fin e.count => u[i]) P := by
  choose Q hQ using total
  have e₁ (u) : S.f.map sqrt u = ι (Q u) := (maps ..).2 (hQ u)
  have e₂ (u R) : Maps u R ↔ R = Q u := by rw [← maps, e₁, inj.eq_iff, eq_comm]
  unfold encode
  cases S.hash DST msg e.count <;> simp only [Except.map, reduceCtorEq, Except.ok.injEq, false_and, exists_false,
    exists_eq_left', Encodes, e₂, ← funext_iff, exists_eq_left]
  cases e <;> simp [clearCofactor, e₁, add, mul, inj.eq_iff, eq_comm]

section
variable [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F] (β : Module.Basis (Fin (m F)) (ZMod (p F)) F)

/-- 6.2: the relation between inputs and points for each mapping. -/
def Mapping.Sends : {E : Curve F} → Mapping E → F → E.Point → Prop
  | .weierstrass A B, svdw Z, u, Q => ∃ x y, Svdw β A B Z u x y ∧ Q = some (x, y)
  | .weierstrass A B, sswu Z, u, Q => ∃ x y, Sswu β A B Z u x y ∧ Q = some (x, y)
  | .weierstrass A B, sswuIsogenous Z A' B' φ, u, Q => ∃ x y h, ∃ R : (short A B).Point, Sswu β A' B' Z u x y ∧
      IsoMap (W' := short A' B') (polynomial φ.xNum) (polynomial φ.xDen) (polynomial φ.yNum) (polynomial φ.yDen)
        (.some x y h) R ∧ Q = coords 1 R
  | .montgomery J K, elligator2 Z, u, Q => ∃ s t, Elligator2 β J K Z u s t ∧ Q = some (s, t)
  | .edwards .., elligator2Edwards Z J K R, u, Q => ∃ s t, Elligator2 β J K Z u s t ∧
      RationalMap (R (s, t)).xn (R (s, t)).xd (R (s, t)).yn (R (s, t)).yd Q.1 Q.2

/-- 6.6.1 to 6.8.2: the preconditions and the criteria for `Z`. -/
def Mapping.Valid : {E : Curve F} → Mapping E → Prop
  | .weierstrass A B, svdw Z => Spec.SvdwZ A B Z
  | .weierstrass A B, sswu Z => (A ≠ 0 ∧ B ≠ 0) ∧ Spec.SswuZ A B Z
  | .weierstrass A B, sswuIsogenous Z A' B' φ => ((A' ≠ 0 ∧ B' ≠ 0) ∧ Spec.SswuZ A' B' Z) ∧
      Weierstrass.Smooth ⟨A, B⟩ ∧ Weierstrass.Smooth ⟨A', B'⟩ ∧
      ∀ P, Weierstrass.OnCurve ⟨A', B'⟩ (some P) → Weierstrass.OnCurve ⟨A, B⟩ (φ.map (some P))
  | .montgomery J K, elligator2 Z => Elligator2Curve J K Z
  | .edwards a d, elligator2Edwards Z J K R => Elligator2Curve J K Z ∧
      ∀ s t, OnMontgomery J K s t → Edwards.OnCurve ⟨a, d⟩ (R (s, t)).edwards

/-- 2.1. -/
def Curve.On : (E : Curve F) → E.Point → Prop
  | weierstrass A B => Weierstrass.OnCurve ⟨A, B⟩
  | montgomery J K => Montgomery.OnCurve ⟨J, K⟩
  | edwards a d => Edwards.OnCurve ⟨a, d⟩

variable {β} (h : Lawful β) {sqrt : F → F} (hs : IsSqrt sqrt) {E : Curve F} {f : Mapping E} (hf : f.Valid)
include h hs hf

/-- 6.2: each mapping lands on its curve, at the one point that the relation allows. -/
theorem Mapping.map_iff (u : F) : E.On (f.map sqrt u) ∧ ∀ Q, f.map sqrt u = Q ↔ f.Sends β u Q := by
  have eq {A B x y : F} (e : (short A B).Equation x y) : Weierstrass.OnCurve ⟨A, B⟩ (some (x, y)) := by
    simpa [Affine.equation_iff, short, Weierstrass.OnCurve] using e
  have one {P : F × F} {R : F → F → Prop} (e : ∀ x y, P = (x, y) ↔ R x y) (Q) : some P = Q ↔ ∃ x y, R x y ∧ Q = some (x, y) := by
    simp only [← e]; exact ⟨by rintro rfl; exact ⟨_, _, rfl, rfl⟩, by rintro ⟨_, _, rfl, rfl⟩; rfl⟩
  cases f with
  | svdw Z =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ := (h.svdw_iff (u := u) hs hf).1 rfl
    exact ⟨eq e, one fun _ _ => h.svdw_iff hs hf⟩
  | sswu Z =>
    obtain ⟨_, _, _, _, e, _⟩ := (h.sswu_iff (u := u) hs hf.1.1 hf.2.one hf.2.four).1 rfl
    exact ⟨eq e, one fun _ _ => h.sswu_iff hs hf.1.1 hf.2.one hf.2.four⟩
  | sswuIsogenous Z A' B' φ =>
    obtain ⟨⟨⟨hA, -⟩, hZ⟩, _, _, on⟩ := hf
    have s {x y} := h.sswu_iff (u := u) (x := x) (y := y) hs hA hZ.one hZ.four
    obtain ⟨_, _, _, _, e, _⟩ := s.1 rfl
    refine ⟨on _ (eq e), fun Q => ⟨?_, ?_⟩⟩
    · rintro rfl
      obtain ⟨R, hR⟩ := (Weierstrass.onCurve_iff ..).1 (on _ (eq e))
      obtain ⟨_ | ⟨x, y, n⟩, hP⟩ := (Weierstrass.onCurve_iff ..).1 (eq e)
      · cases hP
      · exact ⟨x, y, n, R, s.1 (Option.some.inj (hP.symm.trans (by simp [coords]))), (φ.map_iff ..).1 (hP ▸ hR.symm), hR.symm⟩
    · rintro ⟨x, y, n, R, e, i, rfl⟩
      simpa [coords, map, s.2 e] using (φ.map_iff ..).2 i
  | elligator2 Z =>
    obtain ⟨_, _, _, _, e, _⟩ := (h.elligator2_iff (u := u) hs hf.K_ne hf.Z).1 rfl
    exact ⟨e, one fun _ _ => h.elligator2_iff hs hf.K_ne hf.Z⟩
  | elligator2Edwards Z J K R =>
    have s {x y} := h.elligator2_iff (J := J) (u := u) (x := x) (y := y) hs hf.1.K_ne hf.1.Z
    obtain ⟨_, _, _, _, e, _⟩ := s.1 rfl
    refine ⟨hf.2 _ _ e, fun Q => ⟨by rintro rfl; exact ⟨_, _, s.1 rfl, (Ratios.edwards_iff _).1 rfl⟩, ?_⟩⟩
    rintro ⟨x, y, e, i⟩
    rw [map, s.2 e]; exact (Ratios.edwards_iff _).2 i

omit h hs hf

/-- 8: the suite, run with the roots of I.4, computes the relations in the group `G` of its points. -/
def Suite.Specified (S : Suite F) (Z : F) (G : Type) [AddCommGroup G] (ι : G → S.E.Point) : Prop :=
  S.Lengths ∧ (∀ e, (S.id e).Valid) ∧ S.f.Valid ∧ ∃ β, Lawful β ∧ ∀ e DST msg P,
    S.encode (tonelliShanks Z) e DST msg = .ok (ι P) ↔ ∃ u, S.hash DST msg e.count = .ok u ∧
      Encodes (fun u Q => S.f.Sends β u (ι Q)) S.hEff (fun i : Fin e.count => u[i]) P

theorem Suite.specified {S : Suite F} {Z : F} {_ : AddCommGroup {P // S.E.On P}} (law : ∃ β, Lawful (F := F) β)
    (hZ : ¬IsSquare Z) (add : ∀ P Q : {P // S.E.On P}, (P + Q).1 = S.E.add P.1 Q.1)
    (mul : ∀ (k : ℕ) (P : {P // S.E.On P}), (k • P).1 = S.E.mul k P.1) (valid : S.f.Valid)
    (names : S.Lengths ∧ (S.id .nonuniform).Valid ∧ (S.id .uniform).Valid) : S.Specified Z {P // S.E.On P} (·.1) :=
  let ⟨β, h⟩ := law
  have m u := Mapping.map_iff h (h.tonelliShanks_isSqrt hZ) valid u
  ⟨names.1, fun | .nonuniform => names.2.1 | .uniform => names.2.2, valid, β, h, fun _ _ _ _ =>
    S.encode_iff Subtype.val_injective (fun _ _ => (add ..).symm) (fun _ _ => (mul ..).symm) (fun u _ => (m u).2 _)
      fun u => ⟨⟨_, (m u).1⟩, ((m u).2 _).1 rfl⟩⟩

end

omit [DecidableEq F] in
/-- H. -/
theorem recommended_iff {C : F → Prop} {start Z : F} : Recommended C start Z ↔ Spec.Recommended C start Z := by
  have (n : ℕ) : candidate start n = (-1) ^ n * (start + (n / 2 : ℕ)) := by
    rw [candidate, iterate_induction (fun k (y : F) => y = k) (by simp) (by simp) (by simp +contextual) (n / 2)]
    split
    · simp [Even.neg_one_pow (Nat.even_iff.2 ‹_›)]
    · simp [Odd.neg_one_pow (Nat.odd_iff.2 (by omega : n % 2 = 1))]
  simp only [Recommended, Spec.Recommended, First, this]

end Standards.Rfc9380Second
