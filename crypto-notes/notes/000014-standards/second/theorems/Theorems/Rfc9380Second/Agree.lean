import Theorems.Rfc9380.Scripts
import Theorems.Rfc9380.Field
import Theorems.Rfc9380Second.Fields
import Theorems.Rfc9380Second.Groups
import Theorems.Rfc9380Second.Roots

/-! The two texts of RFC 9380 define the same functions on any field. Each theorem has the name of the second text's
definition, and has the first text on the left. -/
namespace Standards.Rfc9380Second.Agree
open Rfc9380 (Basis toVector ofVector CMOV)

variable {p m : ℕ} [NeZero p] {F : Type}

/-- The basis of the first text in the form of the second. -/
abbrev entries [Basis F p m] : Entries F := { p, m, entry x i := (toVector x)[i], element e := ofVector (.ofFn e) }

theorem entries_prime : entries (F := GF p) = (inferInstance : Entries (GF p)) := by
  unfold entries; congr; funext x (i : Fin 1); fin_cases i; rfl

/-- The order and the sign, through which the mappings depend on the basis. -/
class Same (F : Type) {p m : ℕ} [NeZero p] [Basis F p m] [Entries F] : Prop where
  q : Rfc9380.q F = q F
  sgn0 : ∀ x : F, Rfc9380.sgn0 x = sgn0 x

theorem same [Basis F p m] : @Same F p m _ _ entries :=
  let _ := entries (F := F)
  ⟨rfl, fun x => by
    rw [Rfc9380.sgn0_eq, Rfc9380Second.sgn0]; congr 2; exact List.ext_getElem (by simp [Entries.m]) (by simp [Entries.entry])⟩

instance : Same (GF p) := by have := same (F := GF p); rwa [entries_prime] at this

theorem Lawful [GF.OddPrime p] [Field F] [Basis F p m] [h : Basis.Lawful F] : let _ := entries (F := F)
    have : Fact (Entries.p F).Prime := ⟨GF.OddPrime.prime⟩
    have := Rfc9380.charP (F := F); let _ : Algebra (ZMod (Entries.p F)) F := ZMod.algebra F p
    ∃ β, Lawful (F := F) β := by
  intro _ _ _ _
  have : GF.OddPrime (Entries.p F) := ‹_›
  exact exists_lawful h.three_lt h.add (fun x => (congrArg ofVector (by ext; simp; rfl)).trans (h.left_inv x))
    fun e i => show (toVector (ofVector (.ofFn e) : F))[i] = _ by simp [h.right_inv]

omit [NeZero p] in
theorem sgn0Prime : @Rfc9380.sgn0_m_eq_1 p = sgn0Prime := rfl

theorem CMOV_eq {α : Type} (a b : α) (c : Bool) : CMOV a b c = if c then b else a := by cases c <;> rfl

variable [Field F] [DecidableEq F] [Basis F p m] [Entries F] [s : Same F] (sqrt : F → F) (A B Z J K a d u v x : F)

theorem isSquare : Rfc9380.is_square x = isSquare x := by simp [Rfc9380.is_square, Rfc9380Second.isSquare, s.q]

omit [DecidableEq F] in
theorem inv0 : Rfc9380.inv0 x = inv0 x := by simp [Rfc9380.inv0, Rfc9380Second.inv0, s.q]

omit [DecidableEq F] in
theorem signed (b : Bool) : Rfc9380.sqrtWithSign sqrt x b = signed b (sqrt x) := by
  simp [Rfc9380.sqrtWithSign, Rfc9380Second.signed, s.sgn0]

section
omit [DecidableEq F]

/-! The ways in which the text fixes a sign. -/

private theorem sign₁ (y : F) : (if Rfc9380.sgn0 u ≠ Rfc9380.sgn0 y then -y else y) = Rfc9380Second.signed (sgn0 u) y := by
  simp only [s.sgn0, Rfc9380Second.signed]; cases sgn0 u <;> cases sgn0 y <;> rfl
private theorem sign₂ (y : F) : CMOV (-y) y (Rfc9380.sgn0 u = Rfc9380.sgn0 y) = Rfc9380Second.signed (sgn0 u) y := by
  simp only [s.sgn0, Rfc9380Second.signed]; cases sgn0 u <;> cases sgn0 y <;> rfl
private theorem sign₃ (y : F) (b : Bool) : CMOV y (-y) (b ^^ (Rfc9380.sgn0 y = 1)) = Rfc9380Second.signed b y := by
  simp only [s.sgn0, Rfc9380Second.signed]; cases b <;> cases sgn0 y <;> rfl
private theorem sign₄ (y : F) : (if Rfc9380.sgn0 y = 1 then -y else y) = Rfc9380Second.signed false y := by
  simp only [s.sgn0, Rfc9380Second.signed]; cases sgn0 y <;> rfl

end

omit [NeZero p] [Basis F p m] [Entries F] s [DecidableEq F] in
theorem g : Rfc9380.g A B x = g A B x := rfl

theorem SvdwZ : Rfc9380.SvdW A B Z ↔ SvdwZ A B Z := by
  simp only [Rfc9380Second.SvdwZ, SvdwCriteria, ← isSquare (p := p)]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

theorem svdwStraight : Rfc9380.F1.map_to_curve_svdw sqrt A B Z u =
    svdwStraight sqrt A B Z (Rfc9380Second.signed false (sqrt (-Rfc9380Second.g A B Z * (3 * Z ^ 2 + 4 * A)))) u := by
  have (x : F) : (x ^ 2 + A) * x + B = Rfc9380Second.g A B x := by simp only [Rfc9380Second.g]; ring
  simp only [Rfc9380.F1.map_to_curve_svdw, Rfc9380Second.svdwStraight, this, sign₂, isSquare, inv0, signed, g, bit_zero]
  simp only [CMOV_eq]; split_ifs <;> simp_all

theorem sswuStraight (ratio) : Rfc9380.F2.map_to_curve_simple_swu ratio A B Z u = sswuStraight ratio A B Z u := by
  simp only [Rfc9380.F2.map_to_curve_simple_swu, Rfc9380Second.sswuStraight, sign₂]
  rw [show CMOV Z (-((Z * u ^ 2) ^ 2 + Z * u ^ 2)) _ = if (Z * u ^ 2) ^ 2 + Z * u ^ 2 = 0 then Z else -((Z * u ^ 2) ^ 2 + Z * u ^ 2) by
    simp [CMOV]]
  generalize A * (if (Z * u ^ 2) ^ 2 + Z * u ^ 2 = 0 then Z else _) = d, B * (_ + 1) = n
  rw [show (n ^ 2 + A * d ^ 2) * n + B * (d ^ 2 * d) = n ^ 3 + A * n * d ^ 2 + B * d ^ 3 by ring, ← pow_succ]
  rcases ratio _ _ with ⟨_ | _, y⟩ <;> rfl

theorem elligator2Straight : Rfc9380.F3.map_to_curve_elligator2 sqrt J K Z u = elligator2Straight sqrt J K Z u := by
  have (x : F) : ((x + J / K) * x + 1 / K ^ 2) * x = x ^ 3 + J / K * x ^ 2 + 1 / K ^ 2 * x := by ring
  simp only [Rfc9380.F3.map_to_curve_elligator2, Rfc9380Second.elligator2Straight, sign₃, isSquare, inv0, this]
  simp only [CMOV_eq, decide_eq_true_eq]
  split_ifs <;> simp_all

omit s [Entries F] in
private theorem loop {α : Type} {n n' : ℕ} (hn : n = n') (R : α → F → F → F → Prop) (π : α → F) (hπ : ∀ s z t c, R s z t c → π s = z)
    (f : α → {i // 2 ≤ i ∧ i ≤ n} → α)
    (step : ∀ s i z t c, R s z t c → R (f s i) (if t ^ 2 ^ (i.val - 2) = 1 then z else z * c)
      (if t ^ 2 ^ (i.val - 2) = 1 then t else t * c ^ 2) (c ^ 2)) {s z t c} (start : R s z t c) :
    π ((between 2 n).reverse.foldl f s) = descend n' z t c := by
  subst hn
  have (k : ℕ) (l : List {i // 2 ≤ i ∧ i ≤ n}) (hl : l.map (·.val) = (List.range' 2 k).reverse) {s z t c} (start : R s z t c) :
      π (l.foldl f s) = descend (k + 1) z t c := by
    induction k generalizing l s z t c with
    | zero => obtain rfl : l = [] := List.map_eq_nil_iff.1 hl
              exact hπ _ _ _ _ start
    | succ k ih =>
      rw [List.range'_concat, List.reverse_concat] at hl
      obtain ⟨i, l, rfl, hi, hl⟩ := List.map_eq_cons_iff.1 hl
      have := ih l hl (step s i z t c start)
      rw [show i.val - 2 = k by omega] at this
      rw [descend]; split <;> simp_all
  rcases n with _ | n
  · exact hπ _ _ _ _ start
  · exact this n _ (List.ext_getElem (by simp [between]) fun i h _ => by simp [between]) start

theorem twos (n : ℕ) : (Sp800186.factorTwos n).2 = twos n := by
  fun_induction Rfc9380Second.twos n <;> rw [Sp800186.factorTwos] <;> grind

theorem sqrtRatio : Rfc9380.sqrt_ratio Z u v = sqrtRatio Z u v := by
  simp only [Rfc9380.sqrt_ratio, Rfc9380Second.sqrtRatio, s.q, twos, List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure,
    show ∀ k, (v ^ k) ^ 2 * v = v ^ (2 * k + 1) from fun k => by ring, ← oddPart.eq_def]
  generalize (u * v ^ _) ^ _ * v ^ _ = w
  rw [show w * u * (w * v) = w ^ 2 * u * v by ring]
  split_ifs with e <;> simp only [e, decide_true, decide_false, CMOV_eq, ite_true, Bool.false_eq_true, ite_false] <;>
    refine congrArg _ (loop (by rw [twos, s.q]) (fun (s : F × F × F) z t c => s = (c, z, t)) (·.2.1) (by rintro _ _ _ _ rfl; rfl) _ ?_ rfl) <;>
    rintro _ i z t c rfl <;> simp [sq]

theorem tonelliShanks (h) : Rfc9380.sqrt_ts_ct Z x h = tonelliShanks Z x := by
  simp only [Rfc9380.sqrt_ts_ct, Rfc9380Second.tonelliShanks, s.q, twos, List.forIn_pure_yield_eq_foldl,
    Id.run_pure, ← oddPart.eq_def, bind_pure_comp, map_pure, ← sq]
  refine loop (by rw [twos, s.q]) (fun (s : F × F × F × F) z t c => s = (t, z, t, c)) (·.2.1) (by rintro _ _ _ _ rfl; rfl) _ ?_ rfl
  rintro _ i z t c rfl
  have : (between 1 (i.val - 2)).foldl (fun b _ => b ^ 2) t = t ^ 2 ^ (i.val - 2) :=
    foldl_between (fun k b => b = t ^ 2 ^ (k - 1)) _ (by omega) (by simp) fun k hk b e => by
      rw [e, ← pow_mul, ← pow_succ, show k - 1 + 1 = k + 1 - 1 by omega]
  simp [this, CMOV_eq]

omit [DecidableEq F] in
theorem sqrt3mod4 (h) : Rfc9380.sqrt_3mod4 x h = sqrt3mod4 x := by simp [Rfc9380.sqrt_3mod4, Rfc9380Second.sqrt3mod4, s.q]

theorem sqrt5mod8 (h) : Rfc9380.sqrt_5mod8 sqrt x h = sqrt5mod8 (sqrt (-1)) x := by
  simp [Rfc9380.sqrt_5mod8, Rfc9380Second.sqrt5mod8, s.q, CMOV_eq]

theorem sqrt9mod16 (h) : Rfc9380.sqrt_9mod16 sqrt x h = sqrt9mod16 (sqrt (-1)) (sqrt (sqrt (-1))) (sqrt (-sqrt (-1))) x := by
  simp only [Rfc9380.sqrt_9mod16, Rfc9380Second.sqrt9mod16, s.q, CMOV_eq, decide_eq_true_eq]
  split_ifs <;> simp_all

omit [DecidableEq F] in
private theorem root3 (n : F) : (d ^ 2 * (n * d)) ^ ((Rfc9380.q F - 3) / 4) * (n * d) = root3 n d := by
  rw [Rfc9380Second.root3, s.q]; ring

omit [DecidableEq F] in
private theorem root5 (n : F) :
    ((d ^ 2) ^ 2 * (d ^ 2 * d * n)) ^ ((Rfc9380.q F - 5) / 8) * (d ^ 2 * d * n) = root5 n d := by
  rw [Rfc9380Second.root5, s.q]; ring

theorem sqrtRatio3mod4 (h) : Rfc9380.sqrt_ratio_3mod4 sqrt Z u v h = sqrtRatio3mod4 (sqrt (-Z)) u v := by
  simp only [Rfc9380.sqrt_ratio_3mod4, Rfc9380Second.sqrtRatio3mod4, root3, CMOV_eq, decide_eq_true_eq]
  split_ifs <;> simp_all

theorem sqrtRatio5mod8 (h) :
    Rfc9380.sqrt_ratio_5mod8 sqrt Z u v h = sqrtRatio5mod8 Z (sqrt (-1)) (sqrt (Z / sqrt (-1))) u v := by
  simp only [Rfc9380.sqrt_ratio_5mod8, Rfc9380Second.sqrtRatio5mod8, root5, CMOV_eq, decide_eq_true_eq]
  split_ifs <;> simp_all

/-- G.1: the ratios as the first text writes them. -/
def tuple (R : Ratios F) : Rfc9380.Ratios F := (R.xn, R.xd, R.yn, R.yd)

omit [NeZero p] [Basis F p m] [Entries F] s [DecidableEq F] in
theorem projective (R : Ratios F) (P : F × F × F) (Q : F × F) :
    (tuple R).toAffine = R.affine ∧ (tuple R).toHomogeneous = R.homogeneous ∧ (tuple R).toJacobian = R.jacobian ∧
    Rfc9380.Homogeneous.toAffine P = affineOfHomogeneous P ∧ Rfc9380.Jacobian.toAffine P = affineOfJacobian P ∧
    Rfc9380.ofAffine Q = projectiveOfAffine Q := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [NeZero p] [Basis F p m] [Entries F] s [DecidableEq F] in
private theorem numerator : (-J * K * (-J * K + x * J) + x ^ 2) * -J = numerator J K x := by
  rw [Rfc9380Second.numerator]; ring

theorem elligator2_3mod4 (h) : Rfc9380.map_to_curve_elligator2_3mod4 J K u h = tuple (elligator2_3mod4 J K u) := by
  simp only [Rfc9380.map_to_curve_elligator2_3mod4, Rfc9380Second.elligator2_3mod4, choose3, root3, numerator, sign₃,
    ← pow_succ, tuple]
  simp only [CMOV_eq, decide_eq_true_eq]
  split_ifs <;> simp_all

theorem elligator2_5mod8 (h) :
    Rfc9380.map_to_curve_elligator2_5mod8 sqrt J K u h = tuple (elligator2_5mod8 (sqrt (-1)) J K u) := by
  simp only [Rfc9380.map_to_curve_elligator2_5mod8, root5, numerator, sign₃]
  simp only [Rfc9380Second.elligator2_5mod8, choose5, CMOV_eq, decide_eq_true_eq, ← pow_succ, tuple, s.q]
  split_ifs <;> simp_all

theorem elligator2Curve448 (h) : Rfc9380.map_to_curve_elligator2_curve448 J u h = tuple (elligator2Curve448 J u) := by
  have (t : F) : (-J * t * -J + (1 - t) ^ 2) * -J = -J * ((1 - t) ^ 2 + J ^ 2 * t) := by ring
  simp only [Rfc9380.map_to_curve_elligator2_curve448, Rfc9380Second.elligator2Curve448, choose3, root3, this,
    sign₃, ← pow_succ, tuple]
  simp only [CMOV_eq, decide_eq_true_eq]
  split_ifs <;> simp_all

theorem elligator2Curve25519 (h) :
    Rfc9380.map_to_curve_elligator2_curve25519 sqrt J u h = tuple (elligator2Curve25519 (sqrt (-1)) J u) := by
  have (t : F) : (J * t * -J + (t + 1) ^ 2) * -J = -J * ((t + 1) ^ 2 - J ^ 2 * t) := by ring
  simp only [Rfc9380.map_to_curve_elligator2_curve25519, root5, this, sign₃]
  simp only [Rfc9380Second.elligator2Curve25519, choose5, CMOV_eq, decide_eq_true_eq, ← pow_succ, tuple, s.q]
  split_ifs <;> simp_all

/-- E: the leading coefficients of the denominators are written out. -/
def isogeny (k : Rfc9380.IsogenyMap F) : Isogeny F := ⟨k.k1, k.k2 ++ [1], k.k3, k.k4 ++ [1]⟩

omit [NeZero p] [Basis F p m] [Entries F] s in
theorem Isogeny.map (k : Rfc9380.IsogenyMap F) (P) : k.iso_map P = (isogeny k).map (some P) := by
  simp only [Rfc9380.IsogenyMap.iso_map, Rfc9380Second.Isogeny.map, mul_eq_zero]; rfl

theorem montyToEdw : Rfc9380.monty_to_edw_generic u v = montyToEdw (u, v) := by
  simp [Rfc9380.monty_to_edw_generic, Rfc9380Second.montyToEdw, inv0, CMOV_eq]

omit [NeZero p] [Basis F p m] [Entries F] s in
theorem birational (P) : Rfc9380.montgomeryToEdwards P = (birational (1 : F) P).edwards := by
  simp [Rfc9380.montgomeryToEdwards, Rfc9380Second.birational, Ratios.edwards, add_eq_zero_iff_eq_neg]

omit [NeZero p] [Basis F p m] [Entries F] s in
theorem conversions (P : F × F) :
    Rfc9380.montgomeryOf ⟨a, d⟩ = ⟨(montgomeryOfEdwards a d).1, (montgomeryOfEdwards a d).2⟩ ∧
    Rfc9380.edwardsOf ⟨J, K⟩ = ⟨(edwardsOfMontgomery J K).1, (edwardsOfMontgomery J K).2⟩ ∧
    Rfc9380.edwardsToMontgomery P = edwToMonty P := ⟨rfl, rfl, rfl⟩

omit [NeZero p] [Basis F p m] [Entries F] s [DecidableEq F] in
theorem weierstrass (three : (3 : F) ≠ 0) (P : F × F) :
    Rfc9380.weierstrassOf ⟨J, K⟩ = ⟨(weierstrassOfMontgomery J K).1, (weierstrassOfMontgomery J K).2⟩ ∧
    Rfc9380.montgomeryToWeierstrass ⟨J, K⟩ P = montyToWeierstrass J K P ∧
    Rfc9380.weierstrassToMontgomery ⟨J, K⟩ P = weierstrassToMonty J K P := by
  simp only [Rfc9380.weierstrassOf, weierstrassOfMontgomery, Rfc9380.montgomeryToWeierstrass, montyToWeierstrass,
    Rfc9380.weierstrassToMontgomery, weierstrassToMonty, add_div, mul_div_mul_left _ _ three, sub_div, mul_assoc,
    mul_div_cancel_left₀ _ three, mul_comm K P.2]
  refine ⟨congrArg _ ?_, trivial, trivial⟩
  ring

omit [NeZero p] [Basis F p m] [Entries F] s [DecidableEq F] in
theorem Recommended (C : F → Prop) : Rfc9380.IsFirst C u Z ↔ Recommended C u Z := by
  have even (i : ℕ) : (-1) ^ (2 * i) * (u + (2 * i / 2 : ℕ)) = u + i := by simp
  have odd (i : ℕ) : (-1) ^ (2 * i + 1) * (u + ((2 * i + 1) / 2 : ℕ)) = -(u + i) := by
    simp [pow_succ, show (2 * i + 1) / 2 = i by omega]
  rw [recommended_iff]
  constructor
  · rintro ⟨n, before, hZ, rfl | ⟨hn, rfl⟩⟩
    · refine ⟨2 * n, even n, hZ, fun k hk => ?_⟩
      obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;> simp only [even, odd, before i (by omega), not_false_eq_true]
    · refine ⟨2 * n + 1, odd n, hZ, fun k hk => ?_⟩
      obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;> simp only [even, odd]
      exacts [(Nat.lt_or_eq_of_le (by omega : i ≤ n)).elim (fun h => (before i h).1) (· ▸ hn), (before i (by omega)).2]
  · rintro ⟨n, rfl, hZ, before⟩
    obtain ⟨i, rfl | rfl⟩ := n.even_or_odd' <;>
      refine ⟨i, fun j _ => ⟨even j ▸ before (2 * j) (by omega), odd j ▸ before (2 * j + 1) (by omega)⟩, hZ, ?_⟩
    exacts [.inl (even i), .inr ⟨even i ▸ before (2 * i) (by omega), odd i⟩]

theorem find_svdw : Rfc9380.IsFirst (Rfc9380.SvdW A B) u Z ↔ Rfc9380Second.Recommended (Rfc9380Second.SvdwZ A B) u Z := by
  rw [Recommended, show Rfc9380.SvdW A B = Rfc9380Second.SvdwZ A B from funext fun Z => propext (SvdwZ A B Z)]

theorem find_ell2 : Rfc9380.IsFirst (¬Rfc9380.is_square ·) u Z ↔ Rfc9380Second.Recommended (¬Rfc9380Second.isSquare ·) u Z := by
  simp only [Recommended, isSquare]

variable [GF.OddPrime p] [Basis.Lawful F]

omit [Entries F] s in
theorem IsSqrt : Rfc9380.IsSqrt sqrt ↔ Spec.IsSqrt sqrt := by simp only [Rfc9380.IsSqrt, Spec.IsSqrt, Rfc9380.is_square_iff]

omit [Entries F] s in
theorem SqrtRatio (hv : v ≠ 0) (b y) : Rfc9380.IsSqrtRatio Z u v (b, y) ↔ Spec.SqrtRatio Z u v b y := by
  simp only [Rfc9380.IsSqrtRatio, Spec.SqrtRatio, ← Rfc9380.is_square_iff (p := p), ← mul_div_assoc, eq_div_iff hv, mul_comm v]
  cases b <;> split_ifs <;> simp_all

omit [Entries F] s in
theorem Elligator2Curve : Rfc9380.Elligator2 J K Z ↔ Spec.Elligator2Curve J K Z :=
  ⟨fun ⟨⟨a, b, _, c⟩, d⟩ => ⟨a, b, mt Rfc9380.is_square_iff.2 c, mt Rfc9380.is_square_iff.2 d⟩,
    fun ⟨a, b, c, d⟩ => ⟨⟨a, b, fun z => c (by simp [z]), mt Rfc9380.is_square_iff.1 c⟩, mt Rfc9380.is_square_iff.1 d⟩⟩

omit [GF.OddPrime p] in
theorem SswuZ : Rfc9380.SSWU A B Z ↔ (A ≠ 0 ∧ B ≠ 0) ∧ SswuZ A B Z := by
  simp only [Rfc9380Second.SswuZ, ← isSquare (p := p), ← sub_ne_zero (b := Z), ← Rfc9380.is_irreducible_iff (p := p)]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

omit [GF.OddPrime p] in
theorem find_sswu (h : A ≠ 0 ∧ B ≠ 0) :
    Rfc9380.IsFirst (Rfc9380.SSWU A B) u Z ↔ Rfc9380Second.Recommended (Rfc9380Second.SswuZ A B) u Z := by
  rw [Recommended, show Rfc9380.SSWU A B = Rfc9380Second.SswuZ A B from funext fun Z => by simp [SswuZ, h]]

theorem svdw : Rfc9380.map_to_curve_svdw sqrt A B Z u = svdw sqrt A B Z u := by
  simp only [Rfc9380.map_to_curve_svdw, Rfc9380Second.svdw, svdwCandidates, Rfc9380.inv0_eq, ↓sign₄, sign₁, isSquare, g]
  generalize Rfc9380Second.signed false (sqrt _) = c, u ^ 2 * Rfc9380Second.g A B Z = t
  by_cases e : (1 + t) * (1 - t) = 0
  · simp only [mul_comm (1 - t), e]; by_cases Rfc9380Second.isSquare (Rfc9380Second.g A B (-Z / 2)) <;> simp_all
  · have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 e)
    rw [show u * (1 - t) * ((1 - t) * (1 + t))⁻¹ * c = u * c / (1 + t) by field_simp,
      show Z + -4 * Rfc9380Second.g A B Z / (3 * Z ^ 2 + 4 * A) * ((1 + t) ^ 2 * ((1 - t) * (1 + t))⁻¹) ^ 2 =
        Z - 4 * Rfc9380Second.g A B Z / (3 * Z ^ 2 + 4 * A) * ((1 + t) / (1 - t)) ^ 2 by field_simp; ring]
    simp only [e]; split_ifs <;> simp_all

theorem sswu : Rfc9380.map_to_curve_simple_swu sqrt A B Z u = sswu sqrt A B Z u := by
  simp only [Rfc9380.map_to_curve_simple_swu, Rfc9380Second.sswu, Rfc9380.inv0_eq, isSquare, inv_eq_zero, one_div,
    show Z ^ 2 * u ^ 4 + Z * u ^ 2 = Z * u ^ 2 * (Z * u ^ 2 + 1) by ring, sign₁, Rfc9380Second.g]
  generalize (if _ = 0 then _ else _) = x
  split_ifs <;> rfl

theorem sswuIsogenous (k : Rfc9380.IsogenyMap F) : Rfc9380.map_to_curve_simple_swu_AB0 sqrt A B Z k.iso_map u =
    (Mapping.sswuIsogenous (A := a) (B := d) Z A B (isogeny k)).map sqrt u := by
  simp only [Rfc9380.map_to_curve_simple_swu_AB0, sswu, Isogeny.map, Mapping.map]

theorem elligator2 (hK : K ≠ 0) : Rfc9380.map_to_curve_elligator2 sqrt J K Z u = elligator2 sqrt J K Z u := by
  have e (s : F) : (s / K) ^ 3 + J / K * (s / K) ^ 2 + s / K / K ^ 2 = (s ^ 3 + J * s ^ 2 + s) / K ^ 3 := by field_simp
  have : (if -(J / K) * (1 + Z * u ^ 2)⁻¹ = 0 then -(J / K) else -(J / K) * (1 + Z * u ^ 2)⁻¹) =
      (if 1 + Z * u ^ 2 = 0 then -J else -J / (1 + Z * u ^ 2)) / K := by
    by_cases 1 + Z * u ^ 2 = 0 <;> by_cases J = 0 <;> simp [*] <;> ring
  simp only [Rfc9380.map_to_curve_elligator2, Rfc9380Second.elligator2, Rfc9380.inv0_eq, isSquare, signed, this]
  generalize (if 1 + Z * u ^ 2 = 0 then -J else _) = s
  rw [show -(s / K) - J / K = (-s - J) / K by ring, e, e]
  split_ifs with c <;> simp [c, hK, mul_comm K]

theorem elligator2Edwards (hK : K ≠ 0) (R : F × F → Ratios F) :
    Rfc9380.map_to_curve_elligator2_edwards sqrt J K Z (fun P => (R P).edwards) u =
      (Mapping.elligator2Edwards (a := a) (d := d) Z J K R).map sqrt u := by
  simp only [Rfc9380.map_to_curve_elligator2_edwards, elligator2 _ _ _ _ _ hK, Mapping.map]

end Standards.Rfc9380Second.Agree
