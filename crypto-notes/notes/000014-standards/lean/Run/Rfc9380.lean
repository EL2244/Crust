import Run.Curve
import Run.Rfc2104
import Standards.Rfc9380.Requirements

/-! An element of `GF(p^m)` is written as `m` numbers, and the point at infinity as `fail`. An operation on any field
has the forms `name-1 p …` and `name-2 p β …`. Its first element is the non-square for `sqrt_ts_ct`, which is also
`Z`. Roots that the text leaves open are given with sign 0. -/
namespace Run.Rfc9380
open Standards Standards.Rfc9380 Run.Field Run.Curve

section
variable {F : Type} {p m : Nat} [NeZero p] [Basis F p m]

def element (x : F) : List Value := (toVector x).toList.map elem
def affine (P : F × F) : List Value := element P.1 ++ element P.2
def orInfinity (P : Option (F × F)) : List Value := P.elim [.fail] affine
def bit (b : Bool) : List Value := [.bits [b]]

def parse (F : Type) [Basis F p m] (args : List Value) : Option (List F) := do
  let xs ← args.mapM fun | .int (.ofNat x) => GF.ofNat? p x | _ => none
  if xs.length % m ≠ 0 then none
  some ((List.finRange _).map fun i => ofVector (block m xs i))

variable [Add F] [Sub F] [Mul F] [Div F] [Neg F] [Pow F Nat] [DecidableEq F]
  [OfNat F 0] [OfNat F 1] [OfNat F 2] [OfNat F 3] [OfNat F 4] [OfNat F 9] [OfNat F 27]

def root (y : F) : List Value := element (sqrtWithSign id y 0)
def ratio (r : Bool × F) : List Value := bit r.1 ++ root r.2

instance (A B Z : F) : Decidable (SvdW A B Z) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
instance (A B Z : F) : Decidable (SSWU A B Z) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
instance (J K Z : F) : Decidable (Elligator2 J K Z) :=
  decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
instance (A B : F) : Decidable (Nonsingular A B) := inferInstanceAs (Decidable (_ ≠ _))
instance (Z u v : F) (r : Bool × F) : Decidable (IsSqrtRatio Z u v r) := by
  unfold IsSqrtRatio; infer_instance

def names : List String := ["field", "utility", "elements", "criteria", "find-svdw", "find-sswu", "find-ell2", "D", "G1",
  "sqrt", "sqrt-3", "sqrt-5", "sqrt-9", "ratio", "ratio-3", "ratio-5", "is-ratio", "svdw", "sswu",
  "sswu-F", "sswu-3", "sswu-5", "ell2", "ell2-3", "ell2-5", "ell2-448", "ell2-25519", "ell2-edwards", "svdw-D", "isogeny",
  "D.1", "F.1", "F.2", "F.2.1.1", "F.2.1.2", "F.2.1.3", "F.3", "G.2.1", "G.2.3", "G.2.5", "G.2.6", "I.1", "I.2", "I.3", "I.4"]

def ratios (R : Ratios F) : List Value := [R.1, R.2.1, R.2.2.1, R.2.2.2].flatMap element

/-- The procedures of the appendices by their numbers, with the results as they are returned. -/
def procedure (name : String) (Z : F) (hZ : ¬is_square Z) (sqrt : F → F) (xs : List F) : Option (List Value) :=
  let raw (r : Bool × F) := bit r.1 ++ element r.2
  match name, xs with
  | "D.1", [s, t] => some (affine (monty_to_edw_generic s t))
  | "F.1", [A, B, Z, u] => some (affine (F1.map_to_curve_svdw sqrt A B Z u))
  | "F.2", [A, B, u] => some (affine (F2.map_to_curve_simple_swu (sqrt_ratio Z) A B Z u))
  | "F.2.1.1", [u, v] => some (raw (sqrt_ratio Z u v))
  | "F.2.1.2", [u, v] => if h : _ then some (raw (sqrt_ratio_3mod4 sqrt Z u v h)) else none
  | "F.2.1.3", [u, v] => if h : _ then some (raw (sqrt_ratio_5mod8 sqrt Z u v h)) else none
  | "F.3", [J, K, u] => some (affine (F3.map_to_curve_elligator2 sqrt J K Z u))
  | "G.2.1", [J, u] => if h : _ then some (ratios (map_to_curve_elligator2_curve25519 sqrt J u h)) else none
  | "G.2.3", [J, u] => if h : _ then some (ratios (map_to_curve_elligator2_curve448 J u h)) else none
  | "G.2.5", [J, K, u] => if h : _ then some (ratios (map_to_curve_elligator2_3mod4 J K u h)) else none
  | "G.2.6", [J, K, u] => if h : _ then some (ratios (map_to_curve_elligator2_5mod8 sqrt J K u h)) else none
  | "I.1", [x] => if h : _ then some (element (sqrt_3mod4 x h)) else none
  | "I.2", [x] => if h : _ then some (element (sqrt_5mod8 sqrt x h)) else none
  | "I.3", [x] => if h : _ then some (element (sqrt_9mod16 sqrt x h)) else none
  | "I.4", [x] => some (element (sqrt_ts_ct Z x hZ))
  | _, _ => none

/-- The first of `start, -start, start + 1, -(start + 1), …` that meets `C`. -/
def firstZ (C : F → Prop) [DecidablePred C] (start : F) : IfEnds F :=
  if C start then some start
  else if C (-start) then some (-start)
  else firstZ C (start + 1)
partial_fixpoint

def generic (name : String) (xs : List F) : Option (List Value) :=
  match name, xs with
  | "field", [x, y] => some ([x + y, x - y, x * y, x / y, -x, x ^ 5, x + 9].flatMap element)
  | "utility", [x, y] => some (bit (is_square x) ++ element (inv0 x) ++ bit (sgn0 x) ++ element (CMOV x y false) ++
    element (CMOV x y true) ++ element (sqrtWithSign id x 0) ++ element (sqrtWithSign id x 1))
  | "elements", [] => some ((elements F).flatMap element)
  | "criteria", [A, B, Z] =>
    some [truth (Nonsingular A B), truth (SvdW A B Z), truth (SSWU A B Z), truth (Elligator2 A B Z)]
  | "find-svdw", [A, B, ctr] => element <$> firstZ (SvdW A B) ctr
  | "find-sswu", [A, B, ctr] => element <$> firstZ (SSWU A B) ctr
  | "find-ell2", [ctr] => element <$> firstZ (¬is_square ·) ctr
  | "D", [a, b, x, y] =>
    let (M, E, W) := (montgomeryOf ⟨a, b⟩, edwardsOf ⟨a, b⟩, weierstrassOf ⟨a, b⟩)
    some ([(M.A, M.B), (E.a, E.d), (W.a, W.b), montgomeryToEdwards (x, y), monty_to_edw_generic x y,
      montgomeryToWeierstrass ⟨a, b⟩ (x, y), weierstrassToMontgomery ⟨a, b⟩ (x, y)].flatMap affine ++
      orInfinity (edwardsToMontgomery (x, y)))
  | "G1", [a, b, c, d] =>
    let triple (P : F × F × F) := element P.1 ++ affine P.2
    let r : Ratios F := (a, b, c, d)
    some ([r.toAffine, Homogeneous.toAffine (a, b, c), Jacobian.toAffine (a, b, c)].flatMap affine ++
      [ofAffine (a, b), r.toHomogeneous, r.toJacobian].flatMap triple)
  | "is-ratio", [Z, u, v, b, y] => some [truth (IsSqrtRatio Z u v (b = 1, y))]
  | "isogeny", [a, b, c, d, e, f, x, y] => some (orInfinity (IsogenyMap.iso_map ⟨[a, b], [c], [d, e], [f]⟩ (x, y)))
  | "sqrt-3", [x] => if h : _ then some (root (sqrt_3mod4 x h)) else none
  | "ell2-3", [J, K, u] => if h : _ then some (affine (map_to_curve_elligator2_3mod4 J K u h).toAffine) else none
  | "ell2-448", [J, u] => if h : _ then some (affine (map_to_curve_elligator2_curve448 J u h).toAffine) else none
  | _, Z :: xs =>
    if hZ : is_square Z then some [.fail] else
    let sqrt (x : F) := if is_square x then sqrt_ts_ct Z x hZ else 0
    match name, xs with
    | "sqrt", [x] => some (root (sqrt x))
    | "sqrt-5", [x] => if h : _ then some (root (sqrt_5mod8 sqrt x h)) else none
    | "sqrt-9", [x] => if h : _ then some (root (sqrt_9mod16 sqrt x h)) else none
    | "ratio", [u, v] => some (ratio (sqrt_ratio Z u v))
    | "ratio-3", [u, v] => if h : _ then some (ratio (sqrt_ratio_3mod4 sqrt Z u v h)) else none
    | "ratio-5", [u, v] => if h : _ then some (ratio (sqrt_ratio_5mod8 sqrt Z u v h)) else none
    | "svdw", [A, B, Z, u] => some (affine (map_to_curve_svdw sqrt A B Z u) ++ affine (F1.map_to_curve_svdw sqrt A B Z u))
    | "sswu", [A, B, u] => some (affine (map_to_curve_simple_swu sqrt A B Z u))
    | "sswu-F", [A, B, u] => some (affine (F2.map_to_curve_simple_swu (sqrt_ratio Z) A B Z u))
    | "sswu-3", [A, B, u] =>
      if h : _ then some (affine (F2.map_to_curve_simple_swu (sqrt_ratio_3mod4 sqrt Z · · h) A B Z u)) else none
    | "sswu-5", [A, B, u] =>
      if h : _ then some (affine (F2.map_to_curve_simple_swu (sqrt_ratio_5mod8 sqrt Z · · h) A B Z u)) else none
    | "ell2", [J, K, u] =>
      some (affine (map_to_curve_elligator2 sqrt J K Z u) ++ affine (F3.map_to_curve_elligator2 sqrt J K Z u))
    | "ell2-5", [J, K, u] => if h : _ then some (affine (map_to_curve_elligator2_5mod8 sqrt J K u h).toAffine) else none
    | "ell2-25519", [J, u] =>
      if h : _ then some (affine (map_to_curve_elligator2_curve25519 sqrt J u h).toAffine) else none
    | "ell2-edwards", [J, K, u] => some (affine (map_to_curve_elligator2_edwards sqrt J K Z montgomeryToEdwards u))
    | "svdw-D", [a, b, Z, Z', u] =>
      let svdw (Z : F) (E : Weierstrass F) := map_to_curve_svdw sqrt E.a E.b Z
      some (affine (mapToMontgomery (svdw Z) ⟨a, b⟩ u) ++ affine (mapToEdwards (svdw Z') ⟨a, b⟩ u))
    | _, _ => procedure name Z hZ (sqrtWithSign sqrt · 0) xs
  | _, _ => none

def text (x : Bytes) : String := String.ofList (x.map fun c => Char.ofNat c.toNat)

/-- The operations of a suite are named after its ID. `more` are other ways to compute its mapping. -/
def suite {Point : Type} (S : Suite F Point) (out : Point → List Value) (more : List (F → Point)) : List Op := [
  (text S.ID, fun | [.bytes DST, .bytes msg] => some ((S.encode DST msg).elim [.fail] out) | _ => none),
  (text S.ID ++ "parameters", fun _ => some [.int p, .int m, .int S.k, .int S.L, .int (L p S.k), .int S.h_eff]),
  (text S.ID ++ "field", fun
    | [.bytes DST, .bytes msg, .int (.ofNat count)] =>
      some ((hash_to_field F DST S.L S.expand_message msg count).elim [.fail] (·.toList.flatMap element))
    | _ => none),
  (text S.ID ++ "map", fun args => do
    let [u] ← parse F args | none
    let Q := out (S.f u)
    let same := more.map fun f => out (f u) == Q
    some (if same.all id then Q else [.bits same])),
  (text S.ID ++ "map-x", fun args => do
    let [u] ← parse F args | none
    some ((out (S.f u)).take m)),
  (text S.ID ++ "map-clear", fun args => do
    let [u] ← parse F args | none
    some (out (clear_cofactor S.E S.h_eff (S.f u))))]

/-- The straight-line forms of a Simplified SWU mapping. -/
def swu (A B Z : F) (iso : F × F → Option (F × F) := some) : List (F → Option (F × F)) :=
  (iso ∘ F2.map_to_curve_simple_swu (sqrt_ratio Z) A B Z) ::
  if h : q F % 4 = 3 then
    [iso ∘ map_to_curve_simple_swu (sqrt_3mod4 · h) A B Z,
     iso ∘ F2.map_to_curve_simple_swu (sqrt_ratio_3mod4 (sqrt_3mod4 · h) Z · · h) A B Z]
  else []

end

def onFields (name : String) : List Op := [
  (name ++ "-1", fun
    | .int (.ofNat (p + 1)) :: args => do generic name (← parse (GF (p + 1)) args)
    | _ => none),
  (name ++ "-2", fun
    | .int (.ofNat (p + 1)) :: .int (.ofNat β) :: args => do
      generic name (← parse (GFp2 (p + 1) (.ofNat _ β)) args)
    | _ => none)]

instance {p m : Nat} : Basis (Vector (GF p) m) p m := ⟨id, id⟩

def SHAKE128 : XOF := fun m d => bytesOfBitsLsb (Fips202.SHAKE128 (bitsOfBytesLsb m) (8 * d))
def xofs : List (String × XOF) := [("SHAKE128", SHAKE128), ("SHAKE256", Rfc8032.SHAKE256)]

def optional {n : Nat} (x : Option (Vector Byte n)) : List Value := [x.elim .fail (.bytes ·)]
def sqrt25519 (x : Rfc7748.F25519) := sqrt_ts_ct 2 x
instance (a b : Bytes) : Decidable (a <:+: b) :=
  decidable_of_iff (∃ i, i < b.length + 1 ∧ a <+: b.drop i) ⟨fun ⟨i, _, h⟩ => h.isInfix.trans (List.drop_suffix i b).isInfix,
    fun ⟨s, t, e⟩ => ⟨s.length, by simp [← e]; omega, by simp [← e]⟩⟩
instance (x) : Decidable (RecommendedTagLength x) := by unfold RecommendedTagLength; infer_instance
instance (a v i x) : Decidable (RecommendedTagParts a v i x) := by unfold RecommendedTagParts; infer_instance
instance (x) : Decidable (PermittedTags x) := by unfold PermittedTags; infer_instance
instance (x) : Decidable (RecommendedTagFormat x) := by unfold RecommendedTagFormat; infer_instance
instance (H k) : Decidable (PermittedHash H k) := by unfold PermittedHash; infer_instance
instance (e : EncodingType) (x) : Decidable (e.RecommendedENC_VAR x) := by
  unfold EncodingType.RecommendedENC_VAR; cases e <;> unfold EncodingType.IsENC_VAR <;> infer_instance
deriving instance DecidableEq for EncodingType
instance (u e) : Decidable (PermittedEncoding u e) := by unfold PermittedEncoding; infer_instance
instance (u e) : Decidable (RecommendedEncoding u e) := by unfold RecommendedEncoding; infer_instance
instance (H x) : Decidable (Hpo.RecommendedTag H x) := by unfold Hpo.RecommendedTag; infer_instance

def checked {n : Nat} (c : Prop) [Decidable c] (f : c → Vector Byte n) : Value := if h : c then .bytes (f h) else .fail

open BLS12381G2 in
def g2 (name : String) (f : Option (F × F) → List (Option (F × F))) : Op :=
  (name, fun args => if args == [.fail] then some ((f none).flatMap orInfinity) else do
    let [x, y] ← parse F args | none
    some ((f (some (x, y))).flatMap orInfinity))

/-- The result in the encoding of RFC 8032. -/
def compressed (S : Suite Rfc7748.F25519 (Rfc7748.F25519 × Rfc7748.F25519)) : List Value → Option (List Value)
  | [.bytes DST, .bytes msg] => do
    let (x, y) ← S.encode DST msg
    some [.bytes (bytesLE (n := 32) (.ofNat _ (y.val + x.val % 2 * 2 ^ 255)))]
  | _ => none

def single : List Op := [
  ("ristretto255", fun
    | [.bytes DST, .bytes msg] => some (optional (Rfc9496.ristretto255.Encode <$>
      hash_to_ristretto255 DST (expand_message_xmd Fips180.SHA512.bytes) msg))
    | _ => none),
  ("decaf448", fun
    | [.bytes DST, .bytes msg] =>
      some (optional (Rfc9496.decaf448.Encode <$> hash_to_decaf448 DST (expand_message_xof Rfc8032.SHAKE256) msg))
    | _ => none),
  -- The coordinate x, and whether y is the larger of y and -y, the part with I compared first.
  ("G2-compressed", fun
    | [.bytes DST, .bytes msg] => do
      let (x, y) ← ← BLS12381G2_XMD_SHA256_SSWU_RO.encode DST msg
      some (element x ++ bit ([(-y).x_2.val, (-y).x_1.val] < [y.x_2.val, y.x_1.val]))
    | _ => none),
  -- Likewise for a multiple of the point.
  ("G1-multiple", fun
    | [.bytes DST, .bytes msg, .int (.ofNat k)] => do
      let S := BLS12381G1_XMD_SHA256_SSWU_RO
      let (x, y) ← S.E.mul k (← S.encode DST msg)
      some (element x ++ bit ((-y).val < y.val))
    | _ => none),
  ("G2-multiple", fun
    | [.bytes DST, .bytes msg, .int (.ofNat k)] => do
      let S := BLS12381G2_XMD_SHA256_SSWU_RO
      let (x, y) ← S.E.mul k (← S.encode DST msg)
      some (element x ++ bit ([(-y).x_2.val, (-y).x_1.val] < [y.x_2.val, y.x_1.val]))
    | _ => none),
  ("edwards25519-compressed-RO", compressed edwards25519_XMD_SHA512_ELL2_RO),
  ("edwards25519-compressed-NU", compressed edwards25519_XMD_SHA512_ELL2_NU),
  ("curves", fun _ => some ([affine (P256.E.a, P256.E.b), affine (P384.E.a, P384.E.b), affine (P521.E.a, P521.E.b),
    affine (secp256k1.E.a, secp256k1.E.b), affine (BLS12381G1.E.a, BLS12381G1.E.b), affine (BLS12381G2.E.a, BLS12381G2.E.b),
    affine (curve25519.E.A, curve25519.E.B), affine (edwards25519.E.a, edwards25519.E.d),
    affine (curve448.E.A, curve448.E.B), affine (edwards448.E.a, edwards448.E.d)].flatten)),
  ("ratios-0", fun _ =>
    let (a, b, c, d) := map_to_curve_elligator2_edwards25519 sqrt25519 0
    let (e, f, g, h) := map_to_curve_elligator2_edwards448 0
    some (affine (a, b) ++ affine (c, d) ++ affine (e, f) ++ affine (g, h))),
  ("G.2.2", fun args => do
    let [u] ← parse Rfc7748.F25519 args | none
    some (ratios (map_to_curve_elligator2_edwards25519 sqrt25519 u))),
  ("G.2.4", fun args => do
    let [u] ← parse Rfc7748.F448 args | none
    some (ratios (map_to_curve_elligator2_edwards448 u))),
  ("G.3", fun args => open BLS12381G2 in do
    let [a, b, c, d] ← parse F args | none
    some (element (frobenius a) ++ ratios (psi (a, b, c, d)) ++ ratios (psi2 (a, b, c, d)))),
  ("k", fun | [.int (.ofNat r)] => some [.int (securityLevel r)] | _ => none),
  ("tags", fun _ => some (([Variant.expand_message_xmd, .expand_message_xof].map (·.EXP_TAG) ++
    [Method.svdw, .simple_swu, .elligator2].map (·.MAP_ID)).map .bytes)),
  -- Whether the power with this exponent is a square root.
  op "is-sqrt" 1 fun {p} _ x =>
    [@truth (IsSqrt fun y : GF p => y ^ x[0].val) (by unfold IsSqrt; exact @Nat.decidableForallFin p _ fun _ : GF p => inferInstance)],
  -- Vectors of any length.
  ("vector", fun
    | .int (.ofNat (p + 1)) :: args => do
      let [x] ← parse (Vector (GF (p + 1)) args.length) args | none
      some (bit (sgn0 x))
    | _ => none),
  ("field", fun
    | [.int (.ofNat (p + 1)), .int (.ofNat m), .bytes DST, .int (.ofNat L), .bytes msg, .int (.ofNat count)] =>
      some ((hash_to_field (Vector (GF (p + 1)) m) DST L (expand_message_xof SHAKE128) msg count).elim [.fail]
        (·.toList.flatMap element))
    | _ => none),
  op "m1" 1 fun x => bit (sgn0_m_eq_1 x[0]),
  op "m2" 3 fun x => let y : GFp2 _ x[0] := ⟨x[1], x[2]⟩; bit (sgn0_m_eq_2 y) ++ bit (I5.is_square y),
  ("L", fun | [.int (.ofNat p), .int (.ofNat k)] => some [.int (ceilLog2 p), .int (L p k)] | _ => none),
  ("substr", fun
    | [.bytes s, .int (.ofNat a), .int (.ofNat n)] => some [checked _ (substr s a n ·)]
    | _ => none),
  ("strxor", fun
    | [.bytes x, .bytes y] => do some [.bytes (strxor (← vector? x.length x) (← vector? x.length y))]
    | _ => none),
  ("rational-25519", fun args => do
    let [s, t] ← parse Rfc7748.F25519 args | none
    some (affine (edwards25519.rational_map (s, t)))),
  ("rational-448", fun args => do
    let [s, t] ← parse Rfc7748.F448 args | none
    some (affine (edwards448.rational_map (s, t)))),
  open BLS12381G2 in g2 "psi" fun P => [BLS12381G2.affine psi P, BLS12381G2.affine psi2 P],
  open BLS12381G2 in g2 "clear-G2" fun P =>
    [clear_cofactor_bls12381_g2 P, clear_cofactor E BLS12381G2_XMD_SHA256_SSWU_RO.h_eff P],
  ("psi-ratios", fun args => open BLS12381G2 in do
    let [a, b, c, d] ← parse F args | none
    some ([psi (a, b, c, d), psi2 (a, b, c, d)].flatMap (Rfc9380.affine ·.toAffine))),
  ("tag", fun
    | [.bytes DST] => some [truth (RecommendedTagLength DST), truth (RecommendedTagFormat DST)]
    | [.bytes a, .bytes v, .bytes ID, .bytes DST] => some [truth (RecommendedTagParts a v ID DST)]
    | _ => none),
  ("PermittedField", fun
    | [.int (.ofNat p), .int (.ofNat m)] =>
      some [@truth (PermittedField p m) (by unfold PermittedField IsPrime; infer_instance)]
    | _ => none),
  op "PermittedCurves" 4 fun x =>
    [@truth (PermittedCurves x[0] x[1] x[2] x[3]) (by unfold PermittedCurves; infer_instance)],
  ("PermittedTags", fun x => do some [truth (PermittedTags (← x.mapM fun | .bytes x => some x | _ => none))]),
  ("RecommendedENC_VAR", fun
    | [.bytes a] => some ([EncodingType.hash_to_curve, .encode_to_curve].map fun e => truth (e.RecommendedENC_VAR a))
    | _ => none),
  ("ID", fun
    | [.bytes a, .bytes b, .bytes c, .bytes d] =>
      some [.bytes (suiteID a b c d), .bytes (hashID a b), .bytes (ristretto255.ID a), .bytes (decaf448.ID a),
        @truth (IsField a) (by unfold IsField; infer_instance),
        @truth (EncodingType.hash_to_curve.IsENC_VAR a) (inferInstanceAs (Decidable (_ <+: _))),
        @truth (EncodingType.encode_to_curve.IsENC_VAR a) (inferInstanceAs (Decidable (_ <+: _)))]
    | _ => none)]

def requirements : List Op := [
  ("PermittedGroup", fun
    | [.int (.ofNat n), .int (.ofNat r), .int (.ofNat h)] =>
      some [@truth (PermittedGroup n r h) (by unfold PermittedGroup IsPrime; infer_instance)]
    | _ => none),
  ("input", fun
    | [.bytes DST, .bytes x] => some [@truth (PermittedInput DST x) (by unfold PermittedInput; infer_instance),
      @truth (RecommendedInput DST x) (by unfold RecommendedInput; infer_instance)]
    | _ => none),
  ("PermittedEXP_TAGs", fun x => do
    let x ← x.mapM fun | .bytes x => some x | _ => none
    some [@truth (PermittedEXP_TAGs x) (by unfold PermittedEXP_TAGs; infer_instance)]),
  -- The three forms, for performance and for simplicity.
  op "recommendedMethod" 2 fun x => [false, true].flatMap fun s =>
    [Form.montgomery, .edwards, .weierstrass x[0] x[1]].map fun f => .bytes (f.recommendedMethod s).MAP_ID,
  -- Without a standard form, and with one whose map exchanges the coordinates.
  op "recommendedMap" 6 fun x => [none, some (⟨x[2], x[3]⟩, Prod.swap)].flatMap fun s =>
    let (M, f) := recommendedMap ⟨x[0], x[1]⟩ s
    pair (M.A, M.B) ++ pair (f (x[4], x[5])),
  -- The map of RFC 7748 with the given point in place of the base point of edwards25519.
  ("PermittedSign", fun args => open Rfc7748 in do
    let [x, y] ← parse F25519 args | none
    some [@truth (PermittedSign edwards25519.toMontgomery (x, y) curve25519.P) (by unfold PermittedSign; infer_instance)]),
  ("PermittedScalar", fun
    | [.int (.ofNat h), .int (.ofNat h_eff)] => some [@truth (PermittedScalar h none h_eff) (Nat.decEq ..)]
    | [.int (.ofNat h), .int (.ofNat e), .int (.ofNat h_eff)] =>
      some [@truth (PermittedScalar h (some e) h_eff) (Nat.decEq ..)]
    | _ => none),
  -- No bit if the need is not clear.
  ("encoding", fun
    | [.bits uniform] => some ([EncodingType.hash_to_curve, .encode_to_curve].flatMap fun e =>
      [truth (PermittedEncoding uniform.head? e), truth (RecommendedEncoding uniform.head? e)])
    | _ => none),
  ("methods", fun
    | [.bits [xof, hmac]] =>
      some [.bytes (((if xof then Variant.expand_message_xof else .expand_message_xmd).methods hmac).map (.ofNat 8))]
    | _ => none),
  ("encoded", fun | [.bytes DST] => some ([suffixFree DST, prefixFree DST].map (·.elim .fail .bytes)) | _ => none)]

def ops : List Op :=
  single ++ requirements ++ names.flatMap onFields ++
  [P256_XMD_SHA256_SSWU_RO, P256_XMD_SHA256_SSWU_NU].flatMap (open P256 in (suite · orInfinity (swu A B Z))) ++
  [P384_XMD_SHA384_SSWU_RO, P384_XMD_SHA384_SSWU_NU].flatMap (open P384 in (suite · orInfinity (swu A B Z))) ++
  [P521_XMD_SHA512_SSWU_RO, P521_XMD_SHA512_SSWU_NU].flatMap (open P521 in (suite · orInfinity (swu A B Z))) ++
  [curve25519_XMD_SHA512_ELL2_RO, curve25519_XMD_SHA512_ELL2_NU].flatMap (open curve25519 in (suite · orInfinity [
    fun u => F3.map_to_curve_elligator2 sqrt25519 J K Z u,
    fun u => (map_to_curve_elligator2_curve25519 sqrt25519 J u).toAffine,
    fun u => (map_to_curve_elligator2_5mod8 sqrt25519 J K u).toAffine])) ++
  [edwards25519_XMD_SHA512_ELL2_RO, edwards25519_XMD_SHA512_ELL2_NU].flatMap (suite · affine [
    fun u => (map_to_curve_elligator2_edwards25519 sqrt25519 u).toAffine]) ++
  [curve448_XOF_SHAKE256_ELL2_RO, curve448_XOF_SHAKE256_ELL2_NU].flatMap (open curve448 in (suite · orInfinity [
    fun u => F3.map_to_curve_elligator2 (sqrt_3mod4 ·) J K Z u,
    fun u => (map_to_curve_elligator2_curve448 J u).toAffine,
    fun u => (map_to_curve_elligator2_3mod4 J K u).toAffine])) ++
  [edwards448_XOF_SHAKE256_ELL2_RO, edwards448_XOF_SHAKE256_ELL2_NU].flatMap (suite · affine [
    fun u => (map_to_curve_elligator2_edwards448 u).toAffine]) ++
  [secp256k1_XMD_SHA256_SSWU_RO, secp256k1_XMD_SHA256_SSWU_NU].flatMap
    (open secp256k1 in (suite · orInfinity (swu A' B' Z isogeny.iso_map))) ++
  [BLS12381G1_XMD_SHA256_SSWU_RO, BLS12381G1_XMD_SHA256_SSWU_NU].flatMap
    (open BLS12381G1 in (suite · orInfinity (swu A' B' Z isogeny.iso_map))) ++
  [BLS12381G2_XMD_SHA256_SSWU_RO, BLS12381G2_XMD_SHA256_SSWU_NU].flatMap
    (open BLS12381G2 in (suite · orInfinity (swu A' B' Z isogeny.iso_map))) ++
  Rfc2104.family "xmd" (fun H => fun
    | [.bytes msg, .bytes DST, .int (.ofNat n)] => some (optional (expand_message_xmd H msg DST n))
    | _ => none) ++
  -- A suite for any curve of prime order, with L from 5.
  Rfc2104.family "new-suite" (fun H => fun
    | [.int (.ofNat (p + 1)), A, B, Z, .int (.ofNat k), .bits [RO], .bytes DST, .bytes msg] => do
      let [A, B, Z] ← parse (GF (p + 1)) [A, B, Z] | none
      if hZ : is_square Z then none else
      let sqrt x := if is_square x then sqrt_ts_ct Z x hZ else 0
      let S : Suite (GF (p + 1)) _ := ⟨[], if RO then .hash_to_curve else .encode_to_curve, (⟨A, B⟩ : Weierstrass _), k,
        L (p + 1) k, expand_message_xmd H, fun u => some (map_to_curve_simple_swu sqrt A B Z u), 1⟩
      some ((S.encode DST msg).elim [.fail] orInfinity)
    | _ => none) ++
  Rfc2104.family "PermittedHash" (fun H => fun
    | [.int (.ofNat k)] => some [truth (PermittedHash H k)]
    | _ => none) ++
  Rfc2104.family "prefix-tag" (fun H => fun
    | [.bytes DST] => some [truth (Hpo.RecommendedTag H DST)]
    | _ => none) ++
  Rfc2104.family "short-xmd" (fun H => fun
    | [.bytes DST] => some [checked _ (shortDST_xmd H DST ·)]
    | _ => none) ++
  Rfc2104.family "tag-xmd" (fun H => fun
    | [.bytes tag] => some [if h : _ then .bytes (DST_xmd H tag h) else .fail]
    | _ => none) ++
  Rfc2104.family "separated" (fun H => fun
    | [.bytes DST, .bytes msg] =>
      some [checked _ (Hso H DST msg ·), checked _ (Hps H DST msg ·), checked _ (Hpo H DST msg ·), checked _ (Hro H DST msg ·)]
    | [.bytes DST] => some [checked _ (DST_key H DST ·)]
    | _ => none) ++
  xofs.flatMap (fun (name, H) => [
    ("xof-" ++ name, fun
      | [.bytes msg, .bytes DST, .int (.ofNat n)] => some (optional (expand_message_xof H msg DST n))
      | _ => none),
    ("short-xof-" ++ name, fun
      | [.int (.ofNat k), .bytes DST] => some [checked _ (shortDST_xof H k DST ·)]
      | _ => none),
    ("tag-xof-" ++ name, fun
      | [.int (.ofNat k), .bytes tag] => some [if h : _ then .bytes (DST_xof H k tag h) else .fail]
      | _ => none),
    ("separated-" ++ name, fun
      | [.bytes DST, .bytes msg, .int (.ofNat d)] => some [.bytes (H.Hso DST msg d), .bytes (H.Hps DST msg d)]
      | _ => none)])

end Run.Rfc9380
