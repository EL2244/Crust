import Standards.Curve

/-!
# SP 800-186, Recommendations for Discrete Logarithm-based Cryptography: Elliptic Curve Domain Parameters
(February 2023), second text

The point at infinity is `none`. The arithmetic of normal bases (G.3.1) and the group law of binary curves (A.2.1)
come before section 3.3, whose curves need them. A routine that accepts a point gives its coordinates as field
elements, and `none` is REJECT or INVALID.
-/
namespace Standards.Sp800186Second

/-! ## 2 Overview of elliptic curves -/

/-- 2: the trace of a curve with `card` points over GF(q). -/
def trace (q card : Nat) : Int := q + 1 - card

/-- 2: the cardinality of a quadratic twist. -/
def twistCard (q : Nat) (t : Int) : Int := q + 1 + t

/-- J. -/
def IsSquare {F : Type} [Pow F Nat] (x : F) : Prop := ∃ z : F, x = z ^ 2

section
variable {p : Nat} [NeZero p]

/-- 2.1.1: the condition on the coefficients. -/
def IsWeierstrass (W : Weierstrass (GF p)) : Prop := 4 * W.a ^ 3 + 27 * W.b ^ 2 ≠ 0

/-- 2.1.2. -/
def IsMontgomery (M : Montgomery (GF p)) : Prop := M.A ≠ 2 ∧ M.A ≠ -2 ∧ M.B ≠ 0

/-- 2.1.3. -/
def IsTwistedEdwards (E : Edwards (GF p)) : Prop :=
  E.a ≠ 0 ∧ E.d ≠ 0 ∧ E.a ≠ E.d ∧ IsSquare E.a ∧ ¬IsSquare E.d

def IsEdwards (E : Edwards (GF p)) : Prop := IsTwistedEdwards E ∧ E.a = 1

end

/-- 2.2.1. -/
structure BinaryCurve (F : Type) where
  (a b : F)

namespace BinaryCurve
variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Pow F Nat] [DecidableEq F] [OfNat F 0] (E : BinaryCurve F)

/-- 2.2.1. -/
def IsCurve : Prop := E.b ≠ 0

def OnCurve : Option (F × F) → Prop
  | none => True
  | some (x, y) => y ^ 2 + x * y = x ^ 3 + E.a * x ^ 2 + E.b

/-- A.2.1. -/
def neg : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) => some (x, x + y)

def add : Option (F × F) → Option (F × F) → Option (F × F)
  | none, P => P
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if some (x₂, y₂) = neg (some (x₁, y₁)) then none
    else if (x₁, y₁) ≠ (x₂, y₂) then
      let l := (y₂ + y₁) / (x₂ + x₁)
      let x := l ^ 2 + l + E.a - x₁ - x₂
      some (x, l * (x₁ + x) - x - y₁)
    else
      let l := x₁ + y₁ / x₁
      let x := l ^ 2 + l + E.a
      some (x, l * (x₁ + x) - x - y₁)

/-- 2: the multiple `kP`. -/
def mul (k : Nat) (P : Option (F × F)) : Option (F × F) := iterate E.add none P k

end BinaryCurve

/-! ## 3.1 Choices of key lengths, underlying fields, curves and base points -/

/-- 3.1.3: GF(2^m) in the polynomial basis with the field polynomial `t^m + r`. Bit `i` is the coefficient `a_i`. -/
def PolyBasis {m : Nat} (_r : BitVec m) := BitVec m

namespace PolyBasis
variable {m : Nat} {r : BitVec m}

/-- 3.1.3: the bit string `(a_{m-1} … a_1 a_0)`. -/
def bits (a : PolyBasis r) : Vector Bool m := bitsMsb a
def ofBits (X : Vector Bool m) : PolyBasis r := BitVec.ofNat m (natOfBitsMsb X)

/-- 3.1.3: the product of two polynomials over GF(2). -/
def product (a b : BitVec m) : Nat := Id.run do
  let mut c := 0
  for i in List.finRange m do
    if a[i] then c := c ^^^ b.toNat <<< i.val
  return c

/-- 3.1.3: the remainder modulo the field polynomial, of a polynomial of degree below `2m`. -/
def reduce (r : BitVec m) (c : Nat) : BitVec m := Id.run do
  let p := 2 ^ m + r.toNat
  let mut c := c
  for i in (List.finRange m).reverse do
    if c.testBit (m + i) then c := c ^^^ p <<< i.val
  return .ofNat m c

instance : DecidableEq (PolyBasis r) := inferInstanceAs (DecidableEq (BitVec m))
instance : OfNat (PolyBasis r) 0 := ⟨0#m⟩
instance : OfNat (PolyBasis r) 1 := ⟨1#m⟩
instance : Add (PolyBasis r) := ⟨BitVec.xor⟩
instance : Sub (PolyBasis r) := ⟨BitVec.xor⟩
instance : Mul (PolyBasis r) := ⟨fun a b => reduce r (product a b)⟩
instance : Pow (PolyBasis r) Nat := ⟨iterate (· * ·) 1⟩

/-- E.4, for `q = 2^m`. -/
def inverse (x : PolyBasis r) : PolyBasis r := x ^ (2 ^ m - 2)

instance : Div (PolyBasis r) := ⟨fun x y => x * inverse y⟩

/-- 3.3: a field element given in hexadecimal. -/
def hex (x : Nat) (h : x < 2 ^ m := by decide +kernel) : PolyBasis r := BitVec.ofNatLT x h

end PolyBasis

/-- 3.1.3: the polynomial `t^{k₁} + t^{k₂} + …`. -/
def terms (ks : List Nat) : Nat := ks.foldl (fun f k => f ^^^ 2 ^ k) 0

/-- 3.1.3: the choice of the field polynomial, for a test of irreducibility over GF(2). -/
def fieldPolynomial (irreducible : Nat → Bool) (m : Nat) : Option Nat :=
  let trinomials := (between 1 (m - 1)).map fun k => terms [m, k.val, 0]
  let pentanomials := (between 3 (m - 1)).flatMap fun a => (between 2 (a.val - 1)).flatMap fun b =>
    (between 1 (b.val - 1)).map fun c => terms [m, a.val, b.val, c.val, 0]
  trinomials.find? irreducible <|> pentanomials.find? irreducible

/-! ## G.3.1 Normal bases -/

/-- G.3.1: a normal basis of type `T`, with the `u` of step 2. -/
structure NormalBasis (m : Nat) where
  T : Nat
  u : Nat
  parity : m % 2 = 1 ∧ T % 2 = 0
  order : u ^ T % (T * m + 1) = 1 ∧ ∀ j < T, 0 < j → u ^ j % (T * m + 1) ≠ 1

namespace NormalBasis
variable {m : Nat} [NeZero m] (B : NormalBasis m)

/-- G.3.1: the bit strings `(a_0 a_1 … a_{m-1})`. -/
def Element (_B : NormalBasis m) := Vector Bool m

/-- G.3.1: step 1. -/
abbrev p : Nat := B.T * m + 1

/-- G.3.1: the sequence of step 3. -/
def sequence : Vector (Fin m) B.p := Id.run do
  let mut F := Vector.replicate B.p (0 : Fin m)
  -- 3a.
  let mut w : Fin B.p := 1 mod B.p
  -- 3b.
  for _ in List.finRange B.T do
    let mut n := w
    for i in List.finRange m do
      F := F.set n i
      n := (2 * n.val) mod B.p
    w := (B.u * w.val) mod B.p
  return F

/-- G.3.1: the formula of step 4, for the sequence `F`. -/
def formula (F : Vector (Fin m) B.p) (u v : Vector Bool m) : Bool := Id.run do
  let mut sum := 0
  for k in between 1 (B.p - 2) do
    sum := sum ^^ (u[F[k.val + 1]'(by have := k.2; omega)] && v[F[B.p - k.val]'(by have := k.2; omega)])
  return sum

def LeftShift (u : Vector Bool m) : Vector Bool m := .ofFn fun i => u[(i.val + 1) mod m]

/-- G.3.1: multiplication. -/
def multiply (a b : Vector Bool m) : Vector Bool m := Id.run do
  let F := B.sequence
  let mut c := zeros m
  -- 1.
  let mut u := a
  -- 2.
  let mut v := b
  -- 3.
  for k in List.finRange m do
    c := c.set k (B.formula F u v)
    (u, v) := (LeftShift u, LeftShift v)
  -- 4.
  return c

/-- G.3.1: squaring. -/
def square (a : Vector Bool m) : Vector Bool m := .ofFn fun i => a[(i.val - 1) mod m]

variable {B}

instance : DecidableEq B.Element := inferInstanceAs (DecidableEq (Vector Bool m))
instance : OfNat B.Element 0 := ⟨zeros m⟩
instance : OfNat B.Element 1 := ⟨Vector.replicate m 1⟩
instance : Add B.Element := ⟨fun (a b : Vector Bool m) => a ^^^ b⟩
instance : Sub B.Element := ⟨fun (a b : Vector Bool m) => a ^^^ b⟩
instance : Mul B.Element := ⟨B.multiply⟩
instance : Pow B.Element Nat := ⟨iterate (· * ·) 1⟩

/-- E.4, for `q = 2^m`. -/
def Element.inverse (x : B.Element) : B.Element := x ^ (2 ^ m - 2)

instance : Div B.Element := ⟨fun x y => x * y.inverse⟩

/-- 3.3: a bit string given in hexadecimal. -/
def Element.hex (x : Nat) (h : x < 2 ^ m := by decide +kernel) : B.Element := bitsMsb (.ofNatLT x h)

end NormalBasis

/-! ## 3.2 Curves over prime fields -/

/-- 3: the domain parameters of a curve over GF(p). The type of `curve` gives `p` and the Type. -/
structure Domain (Curve : Type → Type) (p : Nat) where
  h : Nat
  n : Nat
  tr : Int
  curve : Curve (GF p)
  G : GF p × GF p

/-- 3.2.1.6. -/
def p25519 : Nat := 2 ^ 255 - 19

instance : NeZero p25519 := ⟨by decide +kernel⟩

def W25519 : Domain Weierstrass p25519 where
  h := 8
  n := 7237005577332262213973186563042994240857116359379907606001950938285454250989
  tr := -221938542218978828286815502327069187962
  curve := {
    a := 19298681539552699237261830834781317975544997444273427339909597334573241639236
    b := 55751746669818908907645289078257140818241103727901012315294400837956729358436 }
  G := (19298681539552699237261830834781317975544997444273427339909597334652188435546,
    43114425171068552920764898935933967039370386198203806730763910166200978582548)

/-- 3.2.1.7. -/
def p448 : Nat := 2 ^ 448 - 2 ^ 224 - 1

instance : NeZero p448 := ⟨by decide +kernel⟩

def W448 : Domain Weierstrass p448 where
  h := 4
  n := 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779
  tr := 28312320572429821613362531907042076847709625476988141958474579766324
  curve := {
    a := 484559149530404593699549205258669689569094240458212040187660132787074885444487181790930922465784363953392589641229091574035657199637535
    b := 269199527516891440944194002921483160871719022476784466770922295992819380802492878772739401369880202196329216467349495319191685664513904 }
  G := (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000cb91,
    355293926785568175264127502063783334808976399387714271831880898435169088786967410002932673765864550910142774147268105838985595290606362)

/-- 3.2.2.1. -/
def Curve25519 : Domain Montgomery p25519 where
  h := 8
  n := 7237005577332262213973186563042994240857116359379907606001950938285454250989
  tr := -221938542218978828286815502327069187962
  curve := { A := 486662, B := 1 }
  G := (9, 43114425171068552920764898935933967039370386198203806730763910166200978582548)

/-- 3.2.2.2. -/
def Curve448 : Domain Montgomery p448 where
  h := 4
  n := 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779
  tr := 28312320572429821613362531907042076847709625476988141958474579766324
  curve := { A := 156326, B := 1 }
  G := (5, 355293926785568175264127502063783334808976399387714271831880898435169088786967410002932673765864550910142774147268105838985595290606362)

/-- 3.2.3.1. -/
def Edwards25519 : Domain Edwards p25519 where
  h := 8
  n := 7237005577332262213973186563042994240857116359379907606001950938285454250989
  tr := -221938542218978828286815502327069187962
  curve := { a := -1, d := -121665 / 121666 }
  G := (15112221349535400772501151409588531511454012693041857206046113283949847762202, 4 / 5)

/-- 3.2.3.2. -/
def Edwards448 : Domain Edwards p448 where
  h := 4
  n := 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779
  tr := 28312320572429821613362531907042076847709625476988141958474579766324
  curve := { a := 1, d := -39081 }
  G := (224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
    298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660)

/-- 3.2.3.3. -/
def E448 : Domain Edwards p448 where
  h := 4
  n := 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779
  tr := 28312320572429821613362531907042076847709625476988141958474579766324
  curve := { a := 1, d := 39082 / 39081 }
  G := (345397493039729516374008604150537410266655260075183290216406970281645695073672344430481787759340633221708391583424041788924124567700732,
    3 / 2)

/-! ## 3.3 Curves over binary fields -/

/-- 3.3: the domain parameters of a curve over GF(2^m), in the polynomial basis with `f(z) = z^m + r` and in the
normal basis `B`. -/
structure BinaryDomain {m : Nat} (r : BitVec m) (B : NormalBasis m) where
  h : Nat
  n : Nat
  tr : Int
  polynomial : BinaryCurve (PolyBasis r)
  G : PolyBasis r × PolyBasis r
  normal : BinaryCurve B.Element
  normalG : B.Element × B.Element
  Seed : Option (Vector Byte 20)

/-- 3.3: the field polynomials, without their leading terms. -/
def f233 : BitVec 233 := .ofNat _ (terms [74, 0])
def f283 : BitVec 283 := .ofNat _ (terms [12, 7, 5, 0])
def f409 : BitVec 409 := .ofNat _ (terms [87, 0])
def f571 : BitVec 571 := .ofNat _ (terms [10, 5, 2, 0])

/-- 3.3: the normal bases. -/
def N233 : NormalBasis 233 := { T := 2, u := 466, parity := by decide, order := by decide +kernel }
def N283 : NormalBasis 283 := { T := 6, u := 398, parity := by decide, order := by decide +kernel }
def N409 : NormalBasis 409 := { T := 4, u := 316, parity := by decide, order := by decide +kernel }
def N571 : NormalBasis 571 := { T := 10, u := 3421, parity := by decide, order := by decide +kernel }

/-- 3.3.1.2. -/
def K233 : BinaryDomain f233 N233 where
  h := 4
  n := 3450873173395281893717377931138512760570940988862252126328087024741343
  tr := -137381546011108235394987299651366779
  polynomial := { a := 0, b := 1 }
  G := (.hex 0x17232ba853a7e731af129f22ff4149563a419c26bf50a4c9d6eefad6126,
    .hex 0x1db537dece819b7f70f555a67c427a8cd9bf18aeb9b56e0c11056fae6a3)
  normal := { a := 0, b := 1 }
  normalG := (.hex 0x0fde76d9dcd26e643ac26f1aa901aa129784b71fc0722b2d05614d650b3,
    .hex 0x0643e317633155c9e0447ba8020a3c43177450ee036d633501434cac978)
  Seed := none

/-- 3.3.1.3. -/
def K283 : BinaryDomain f283 N283 where
  h := 4
  n := 3885337784451458141838923813647037813284811733793061324295874997529815829704422603873
  tr := 7777244870872830999287791970962823977569917
  polynomial := { a := 0, b := 1 }
  G := (.hex 0x503213f78ca44883f1a3b8162f188e553cd265f23c1567a16876913b0c2ac2458492836,
    .hex 0x1ccda380f1c9e318d90f95d07e5426fe87e45c0e8184698e45962364e34116177dd2259)
  normal := { a := 0, b := 1 }
  normalG := (.hex 0x3ab9593f8db09fc188f1d7c4ac9fcc3e57fcd3bdb15024b212c70229de5fcd92eb0ea60,
    .hex 0x2118c4755e7345cd8f603ef93b98b106fe8854ffeb9a3b304634cc83a0e759f0c2686b1)
  Seed := none

/-- 3.3.1.4. -/
def K409 : BinaryDomain f409 N409 where
  h := 4
  n := 330527984395124299475957654016385519914202341482140609642324395022880711289249191050673258457777458014096366590617731358671
  tr := 10457288737315625927447685387048320737638796957687575791173829
  polynomial := { a := 0, b := 1 }
  G := (.hex 0x060f05f658f49c1ad3ab1890f7184210efd0987e307c84c27accfb8f9f67cc2c460189eb5aaaa62ee222eb1b35540cfe9023746,
    .hex 0x1e369050b7c4e42acba1dacbf04299c3460782f918ea427e6325165e9ea10e3da5f6c42e9c55215aa9ca27a5863ec48d8e0286b)
  normal := { a := 0, b := 1 }
  normalG := (.hex 0x1b559c7cba2422e3affe13343e808b55e012d726ca0b7e6a63aeafbc1e3a98e10ca0fcf98350c3b7f89a9754a8e1dc0713cec4a,
    .hex 0x16d8c42052f07e7713e7490eff318ba1abd6fef8a5433c894b24f5c817aeb79852496fbee803a47bc8a203878ebf1c499afd7d6)
  Seed := none

/-- 3.3.1.5. -/
def K571 : BinaryDomain f571 N571 where
  h := 4
  n := 1932268761508629172347675945465993672149463664853217499328617625725759571144780212268133978522706711834706712800825351461273674974066617311929682421617092503555733685276673
  tr := -148380926981691413899619140297051490364542574180493936232912339534208516828973111459843
  polynomial := { a := 0, b := 1 }
  G := (.hex 0x26eb7a859923fbc82189631f8103fe4ac9ca2970012d5d46024804801841ca44370958493b205e647da304db4ceb08cbbd1ba39494776fb988b47174dca88c7e2945283a01c8972,
    .hex 0x349dc807f4fbf374f4aeade3bca95314dd58cec9f307a54ffc61efc006d8a2c9d4979c0ac44aea74fbebbb9f772aedcb620b01a7ba7af1b320430c8591984f601cd4c143ef1c7a3)
  normal := { a := 0, b := 1 }
  normalG := (.hex 0x04bb2dba418d0db107adae003427e5d7cc139acb465e5934f0bea2ab2f3622bc29b3d5b9aa7a1fdfd5d8be66057c1008e71e484bcd98f22bf8476423767367429ef2ec5bc3ebcf7,
    .hex 0x44cbb57de20788d2c952d7b56cf39bd3e89b18984bd124e751ceff4369dd8dac6a59e6e745df44d8220ce22aa2c852cfcbbef49ebaa98bd2483e33180e04286feaa253050caff60)
  Seed := none

/-- 3.3.2.2. -/
def B233 : BinaryDomain f233 N233 where
  h := 2
  n := 6901746346790563787434755862277025555839812737345013555379383634485463
  tr := -206777407530349254000433718821372333
  polynomial := { a := 1, b := .hex 0x066647ede6c332c7f8c0923bb58213b333b20e9ce4281fe115f7d8f90ad }
  G := (.hex 0x0fac9dfcbac8313bb2139f1bb755fef65bc391f8b36f8f8eb7371fd558b,
    .hex 0x1006a08a41903350678e58528bebf8a0beff867a7ca36716f7e01f81052)
  normal := { a := 1, b := .hex 0x1a003e0962d4f9a8e407c904a9538163adb825212600c7752ad52233279 }
  normalG := (.hex 0x18b863524b3cdfefb94f2784e0b116faac54404bc9162a363bab84a14c5,
    .hex 0x04925df77bd8b8ff1a5ff519417822bfedf2bbd752644292c98c7af6e02)
  Seed := some (bytesBE 0x74d59ff07f6b413d0ea14b344b20a2db049b50c3#160)

/-- 3.3.2.3. -/
def B283 : BinaryDomain f283 N283 where
  h := 2
  n := 7770675568902916283677847627294075626569625924376904889109196526770044277787378692871
  tr := 2863663306391796106224371145726066910599667
  polynomial := { a := 1, b := .hex 0x27b680ac8b8596da5a4af8a19a0303fca97fd7645309fa2a581485af6263e313b79a2f5 }
  G := (.hex 0x5f939258db7dd90e1934f8c70b0dfec2eed25b8557eac9c80e2e198f8cdbecd86b12053,
    .hex 0x3676854fe24141cb98fe6d4b20d02b4516ff702350eddb0826779c813f0df45be8112f4)
  normal := { a := 1, b := .hex 0x157261b894739fb5a13503f55f0b3f10c5601166633102201138cc180c0206bdafbc951 }
  normalG := (.hex 0x749468e464ee468634b21f7f61cb700701817e6bc36a2364cb8906e940948eaa463c35d,
    .hex 0x62968bd3b489ac5c9b859da68475c315bafcdc4ccd0dc905b70f62446f49c052f49c08c)
  Seed := some (bytesBE 0x77e2b07370eb0f832a6dd5b62dfc88cd06bb84be#160)

/-- 3.3.2.4. -/
def B409 : BinaryDomain f409 N409 where
  h := 2
  n := 661055968790248598951915308032771039828404682964281219284648798304157774827374805208143723762179110965979867288366567526771
  tr := -6059503967182126918765909026644927652236777310526686418445029
  polynomial := { a := 1, b := .hex 0x021a5c2c8ee9feb5c4b9a753b7b476b7fd6422ef1f3dd674761fa99d6ac27c8a9a197b272822f6cd57a55aa4f50ae317b13545f }
  G := (.hex 0x15d4860d088ddb3496b0c6064756260441cde4af1771d4db01ffe5b34e59703dc255a868a1180515603aeab60794e54bb7996a7,
    .hex 0x061b1cfab6be5f32bbfa78324ed106a7636b9c5a7bd198d0158aa4f5488d08f38514f1fdf4b4f40d2181b3681c364ba0273c706)
  normal := { a := 1, b := .hex 0x124d0651c3d3772f7f5a1fe6e715559e2129bdfa04d52f7b6ac7c532cf0ed06f610072d88ad2fdcc50c6fde72843670f8b3742a }
  normalG := (.hex 0x0ceacbc9f475767d8e69f3b5dfab39813685262bcacf22b84c7b6dd981899e7318c96f0761f77c602c016ced7c548de830d708f,
    .hex 0x199d64ba8f089c6db0e0b61e80bb95934afd0caf2e8be76d1c5e9affc7476df49142691ad30390288aa09bcc59c1573aa3c009a)
  Seed := some (bytesBE 0x4099b5a457f9d69f79213d094c4bcd4d4262210b#160)

/-- 3.3.2.5. -/
def B571 : BinaryDomain f571 N571 where
  h := 2
  n := 3864537523017258344695351890931987344298927329706434998657235251451519142289560424536143999389415773083133881121926944486246872462816813070234528288303332411393191105285703
  tr := 99534385013609758659469819150465382236412396452349171016760770327496674607579419075443
  polynomial := { a := 1, b := .hex 0x2f40e7e2221f295de297117b7f3d62f5c6a97ffcb8ceff1cd6ba8ce4a9a18ad84ffabbd8efa59332be7ad6756a66e294afd185a78ff12aa520e4de739baca0c7ffeff7f2955727a }
  G := (.hex 0x303001d34b856296c16c0d40d3cd7750a93d1d2955fa80aa5f40fc8db7b2abdbde53950f4c0d293cdd711a35b67fb1499ae60038614f1394abfa3b4c850d927e1e7769c8eec2d19,
    .hex 0x37bf27342da639b6dccfffeb73d69d78c6c27a6009cbbca1980f8533921e8a684423e43bab08a576291af8f461bb2a8b3531d2f0485c19b16e2f1516e23dd3c1a4827af1b8ac15b)
  normal := { a := 1, b := .hex 0x3762d0d47116006179da35688eeaccf591a5cdea75000118d9608c59132d43426101a1dfb3774115f586623f75f00001ce611983c1275fa31f5bc9f4be1a0f467f01ca885c74777 }
  normalG := (.hex 0x0735e035def5925cc33173eb2a8ce7767522b466d278b650a2916127dfea9d2d361089f0a7a0247a184e1c70d417866e0fe0feb0ff8f2f3f9176418f97d117e624e2015df1662a8,
    .hex 0x04a36420572616cdf7e606fccadaecfc3b76dab0eb1248dd03fbdfc9cd3242c4726be579855e812de7ec5c500b4576a24628048b6a72d880062eed0dd34b1096d3acbb6b01a4a97)
  Seed := some (bytesBE 0x2aa058f73a0e33ab486b0f610410c53a7f132310#160)

/-! ## B Relationships between curve models -/

section
variable {p : Nat} [NeZero p]

/-- B.1: the parameters of the corresponding curves. -/
def edwardsOf (M : Montgomery (GF p)) : Edwards (GF p) := { a := (M.A + 2) / M.B, d := (M.A - 2) / M.B }
def montgomeryOf (E : Edwards (GF p)) : Montgomery (GF p) :=
  { A := 2 * (E.a + E.d) / (E.a - E.d), B := 4 / (E.a - E.d) }

/-- B.1: a map from a Montgomery curve that sends the points other than ∅ and (0, 0) by `f`. -/
def fromMontgomery (f : GF p → GF p → GF p × GF p) : Option (GF p × GF p) → GF p × GF p
  | none => (0, 1)
  | some (u, v) => if (u, v) = (0, 0) then (0, -1) else f u v

/-- B.1: a map from an Edwards curve that sends the points other than (0, 1) and (0, -1) by `f`. -/
def fromEdwards (f : GF p → GF p → GF p × GF p) : GF p × GF p → Option (GF p × GF p)
  | (x, y) => if (x, y) = (0, 1) then none else if (x, y) = (0, -1) then some (0, 0) else some (f x y)

/-- B.1: the mapping from `M_{A,B}` to `E_{a,d}` and its inverse. -/
def montgomeryToEdwards : Option (GF p × GF p) → GF p × GF p :=
  fromMontgomery fun u v => (u / v, (u - 1) / (u + 1))
def edwardsToMontgomery : GF p × GF p → Option (GF p × GF p) :=
  fromEdwards fun x y => ((1 + y) / (1 - y), (1 + y) / ((1 - y) * x))

/-- B.1: Curve25519 and Edwards25519. -/
def α25519 : GF p25519 := 51042569399160536130206135233146329284152202253034631822681833788666877215207
def Curve25519.toEdwards25519 := fromMontgomery fun u v => (α25519 * u / v, (u - 1) / (u + 1))
def Edwards25519.toCurve25519 := fromEdwards fun x y => ((1 + y) / (1 - y), α25519 * (1 + y) / ((1 - y) * x))

/-- B.1: Curve448 and E448. -/
def α448 : GF p448 :=
  197888467295464439538354009753858038256835152591059802148199779196087404232002515713604263127793030747855424464185691766453844835192428
def Curve448.toE448 := fromMontgomery fun u v => (α448 * u / v, (u + 1) / (u - 1))
def E448.toCurve448 := fromEdwards fun x y => ((y + 1) / (y - 1), α448 * (y + 1) / ((y - 1) * x))

/-- B.2. -/
def weierstrassOf (M : Montgomery (GF p)) : Weierstrass (GF p) :=
  { a := (3 - M.A ^ 2) / (3 * M.B ^ 2), b := (2 * M.A ^ 3 - 9 * M.A) / (27 * M.B ^ 3) }

def montgomeryToWeierstrass (M : Montgomery (GF p)) : Option (GF p × GF p) → Option (GF p × GF p)
  | none => none
  | some (u, v) => some (u / M.B + M.A / (3 * M.B), v / M.B)

def Curve25519.toW25519 : Option (GF p25519 × GF p25519) → Option (GF p25519 × GF p25519)
  | none => none
  | some (u, v) => some (u + Curve25519.curve.A / 3, v)

def Curve448.toW448 : Option (GF p448 × GF p448) → Option (GF p448 × GF p448)
  | none => none
  | some (u, v) => some (u + Curve448.curve.A / 3, v)

/-- B.3. -/
def edwardsToWeierstrass (E : Edwards (GF p)) (P : GF p × GF p) : Option (GF p × GF p) :=
  montgomeryToWeierstrass (montgomeryOf E) (edwardsToMontgomery P)

/-- B.4. -/
def Edwards448.toCurve448 : GF p448 × GF p448 → GF p448 × GF p448
  | (x, y) => (y ^ 2 / x ^ 2, (2 - x ^ 2 - y ^ 2) * y / x ^ 3)

def Curve448.toEdwards448 : GF p448 × GF p448 → GF p448 × GF p448
  | (u, v) =>
    (4 * v * (u ^ 2 - 1) / (u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1),
     -(u ^ 5 - 2 * u ^ 3 - 4 * u * v ^ 2 + u) / (u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u))

def Edwards448.toE448 : GF p448 × GF p448 → GF p448 × GF p448
  | (x, y) =>
    let d := Edwards448.curve.d
    if (x, y) = (0, 1) ∨ (x, y) = (0, -1) then (0, 1)
    else (α448 * x * y / (1 - d * x ^ 2 * y ^ 2), (1 + d * x ^ 2 * y ^ 2) / (y ^ 2 - x ^ 2))

end

/-! ## F Data conversion -/

/-- F.1. -/
def primeToInteger {p : Nat} (a : GF p) : Nat := a.val
def binaryToInteger {m : Nat} {r : BitVec m} (a : PolyBasis r) : Nat := BitVec.toNat a

/-- F.2. -/
def integerToPrime (p : Nat) [NeZero p] (x : Nat) : GF p := x mod p
def integerToBinary {m : Nat} (r : BitVec m) (x : Nat) : PolyBasis r := BitVec.ofFin (x mod 2 ^ m)

/-- F.3. -/
def integerToBits (l x : Nat) (_h : x < 2 ^ l := by bound) : Vector Bool l := .ofFn fun i => x.testBit (l - 1 - i)

/-- F.4. -/
def bitsToInteger (X : Bits) : Nat := natOfBitsMsb X

/-- I: `len(a)`. -/
def len (a : Nat) (_h : 0 < a := by bound) : Nat := a.log2 + 1

/-! ## C Generation details for recommended elliptic curves -/

/-- C.1, for a curve with `card` points over GF(q), a base point of order `order` and a test of primality. -/
def criteria (prime : Nat → Bool) (q card h n order : Nat) : Bool :=
  -- 1.
  (prime q || (q = 2 ^ q.log2 && prime q.log2)) &&
  -- 2.
  (card = h * n && prime n && h.gcd n = 1 && h ≤ 2 ^ 10) &&
  -- 3.
  order = n &&
  -- 4.
  card ≠ q &&
  -- 5.
  (between 1 (2 ^ 10 - 1)).all fun k => q ^ k.val % n ≠ 1

/-- C.3.1: the steps from 2 to 6, which are the same in C.3.2, C.3.3 and C.3.4. -/
def expand (HASH : Hash) (v w : Nat) (s : Vector Byte HASH.L) (hw : w ≤ 8 * HASH.L) :
    Vector Bool (w + v * (8 * HASH.L)) :=
  let hdigest := 8 * HASH.L
  let HASH' (s : Vector Byte HASH.L) : Vector Bool hdigest :=
    first hdigest (bitsOfBytesMsb (HASH s (by have := HASH.sizes; bound)))
  -- 2.
  let H := HASH' s
  -- 3.
  let h₀ := first w (H.toList.drop (hdigest - w))
  -- 4.
  let z := bitsToInteger (bitsOfBytesMsb s)
  -- 5., 5.1., 5.2.
  let h (i : Nat) := HASH' (bytesOfBitsMsb (integerToBits hdigest ((z + i : Nat) mod 2 ^ hdigest) (Fin.isLt _)))
  -- 6.
  h₀ ++ (Vector.ofFn fun i : Fin v => h (i + 1)).flatten

/-- The bound that step 3 needs. -/
theorem rightmost_le (HASH : Hash) (l : Nat) :
    l - 8 * HASH.L * ((l - 1) / (8 * HASH.L)) ≤ 8 * HASH.L := by
  have := HASH.sizes
  have := Nat.div_add_mod (l - 1) (8 * HASH.L)
  have := Nat.mod_lt (l - 1) (show 0 < 8 * HASH.L by omega)
  omega

/-- C.3.1: the integer `c` of step 7. -/
def primeInteger (HASH : Hash) (p : Nat) [NeZero p] (s : Vector Byte HASH.L) : Nat :=
  let l := len p (Nat.pos_of_neZero p)
  let v := (l - 1) / (8 * HASH.L)
  let w := l - 8 * HASH.L * v - 1
  -- 7.
  bitsToInteger (expand HASH v w s (Nat.le_trans (Nat.sub_le ..) (rightmost_le HASH l)))

/-- C.3.1, from draw `i` on. `choose` makes the choice of step 9 or fails to, and `suitable` is the check of step 10. -/
def generatePrime (HASH : Hash) (p : Nat) [NeZero p] (seeds : Nat → RBG HASH.L)
    (choose : (c : GF p) → Option {W : Weierstrass (GF p) // c * W.b ^ 2 = W.a ^ 3})
    (suitable : Weierstrass (GF p) → Bool) (i : Nat := 0) :
    IfEnds (Option (Vector Byte HASH.L × Weierstrass (GF p))) :=
  -- 1.
  match seeds i with
  | none => some none
  | some s =>
    let c := primeInteger HASH p s
    -- 8.
    if c = 0 ∨ (4 * c + 27) % p = 0 then generatePrime HASH p seeds choose suitable (i + 1) else
    -- 9.
    match choose (integerToPrime p c) with
    | none => generatePrime HASH p seeds choose suitable (i + 1)
    -- 10.
    | some E => if suitable E then some (some (s, E)) else generatePrime HASH p seeds choose suitable (i + 1)
partial_fixpoint

/-- C.3.2. -/
def verifyPrime (HASH : Hash) (p : Nat) [NeZero p] (b : GF p) (s : Vector Byte HASH.L) : Bool :=
  -- 1., 2., 3., 4., 5., 6.
  let c := primeInteger HASH p s
  -- 7.
  b ^ 2 * integerToPrime p c = -27

/-- C.3.3: the element `b` of step 7. -/
def binaryElement (HASH : Hash) {m : Nat} [NeZero m] (B : NormalBasis m) (s : Vector Byte HASH.L) : B.Element :=
  let v := (m - 1) / (8 * HASH.L)
  let w := m - 8 * HASH.L * v
  -- 2., 3., 4., 5., 6., 7.
  (expand HASH v w s (rightmost_le HASH m)).cast (by
    have : 8 * HASH.L * v ≤ m - 1 := Nat.mul_div_le ..; rw [Nat.mul_comm v]; omega)

/-- C.3.3, from draw `i` on. -/
def generateBinary (HASH : Hash) {m : Nat} [NeZero m] (B : NormalBasis m) (seeds : Nat → RBG HASH.L)
    (choose : B.Element → B.Element) (suitable : BinaryCurve B.Element → Bool) (i : Nat := 0) :
    IfEnds (Option (Vector Byte HASH.L × BinaryCurve B.Element)) :=
  -- 1.
  match seeds i with
  | none => some none
  | some s =>
    let b := binaryElement HASH B s
    -- 8.
    let a := choose b
    -- 9.
    if suitable { a, b } then some (some (s, { a, b })) else generateBinary HASH B seeds choose suitable (i + 1)
partial_fixpoint

/-- C.3.4. -/
def verifyBinary (HASH : Hash) {m : Nat} [NeZero m] (B : NormalBasis m) (b : B.Element) (s : Vector Byte HASH.L) : Bool :=
  -- 1., 2., 3., 4., 5., 6.
  let c := binaryElement HASH B s
  -- 7.
  c = b

/-! ## E Auxiliary functions -/

section
variable {F : Type} [Add F] [Pow F Nat] [DecidableEq F] [OfNat F 0] [OfNat F 1]

/-- E.1. -/
def binarySqrt (m : Nat) [NeZero m] (x : F) : F := x ^ (2 ^ (m - 1))

/-- E.2: the sum of `w^(2^i)` over the `i < m` that `step` divides. -/
def powerSum (m step : Nat) (w : F) : F := Id.run do
  let mut sum := 0
  let mut power := w
  for i in List.finRange m do
    if step ∣ i then sum := sum + power
    power := power ^ 2
  return sum

def Tr (m : Nat) (w : F) : F := powerSum m 1 w
def Hf (m : Nat) (w : F) : F := powerSum m 2 w

/-- E.2. -/
def solveQuadratic (m : Nat) (w : F) (_h : m % 2 = 1 := by bound) : Option F :=
  -- 1., 2.
  if Tr m w = 1 then none
  -- 3., 4.
  else some (Hf m w)

end

section
variable {p : Nat} [NeZero p]

/-- E.3: `q` and `s` with `n = q 2^s`. -/
def factorTwos (n : Nat) : Nat × Nat :=
  if n ≠ 0 ∧ n % 2 = 0 then let (q, s) := factorTwos (n / 2); (q, s + 1) else (n, 0)
termination_by n
decreasing_by omega

/-- E.3: the first candidate from `z` on whose Legendre symbol is -1. -/
def nonResidue (p : Nat) [NeZero p] (z : Nat := 2) : Option (GF p) :=
  if z < p then
    if GF.ofNat p z ^ ((p - 1) / 2) = -1 then some (.ofNat p z) else nonResidue p (z + 1)
  else none
termination_by p - z

/-- E.3: step 5. It ends because `m` falls. -/
def tonelliShanks.while (x t c : GF p) (m : Nat) : Option (GF p) :=
  if t ≠ 1 then
    -- 5a.
    match (between 1 (m - 1)).find? fun i => t ^ (2 ^ i.val) = 1 with
    | none => none
    -- 5b.
    | some i =>
      let b := c ^ (2 ^ (m - i - 1))
      tonelliShanks.while (x * b) (t * b ^ 2) (b ^ 2) i
  else some x
termination_by m
decreasing_by have := i.2; omega

/-- E.3. -/
def tonelliShanks (n : GF p) : Option (GF p) := do
  if n = 0 then return 0
  let (q, s) := factorTwos (p - 1)
  if n ^ q = 1 then return n ^ ((q + 1) / 2)
  let z ← nonResidue p
  -- 1.
  let x := n ^ ((q + 1) / 2)
  -- 2.
  let t := n ^ q
  -- 3.
  let m := s
  -- 4.
  let c := z ^ q
  -- 5.
  tonelliShanks.while x t c m

/-- E.3: a square root of `u/v`. -/
def sqrtRatio3Mod4 (u v : GF p) (_h : p % 4 = 3 := by decide +kernel) : Option (GF p) :=
  let x := u ^ 3 * v * (u ^ 5 * v ^ 3) ^ ((p - 3) / 4)
  if v * x ^ 2 = u then some x else none

def sqrtRatio5Mod8 (u v : GF p) (_h : p % 8 = 5 := by decide +kernel) : Option (GF p) :=
  let x := u * v ^ 3 * (u * v ^ 7) ^ ((p - 5) / 8)
  -- 1.
  if v * x ^ 2 = u then some x
  -- 2.
  else if v * x ^ 2 = -u then some (x * 2 ^ ((p - 1) / 4))
  -- 3.
  else none

/-- E.3: the choice between the two roots by the bit `x₀`. -/
def chooseRoot (x : GF p) (x₀ : Bool) : Option (GF p) :=
  if x = 0 ∧ x₀ = 1 then none
  else if x.val % 2 = x₀.toNat then some x
  else some (-x)

/-- E.4, for `q = p`. -/
def inverse (x : GF p) : GF p := x ^ (p - 2)

/-- E.4: the inverse by way of a blinded element. -/
def blindedInverse (u l : GF p) : GF p := l * inverse (l * u)

end

/-! ## D Elliptic curve routines -/

section
variable {p : Nat} [NeZero p]

/-- D.1: the check that `x` is in the interval [0, p - 1]. -/
def element? (p : Nat) (x : Int) : Option (GF p) := if 0 ≤ x then GF.ofNat? p x.toNat else none

/-- D.1.1.1. -/
def partialWeierstrass (W : Weierstrass (GF p)) (Q : Option (Int × Int)) : Option (GF p × GF p) := do
  -- 1.
  let (x, y) ← Q
  -- 2.
  let (x, y) := (← element? p x, ← element? p y)
  -- 3.
  if y ^ 2 ≠ x ^ 3 + W.a * x + W.b then none
  -- 4.
  return (x, y)

/-- D.1.1.2. -/
def fullWeierstrass (W : Weierstrass (GF p)) (n : Nat) (Q : Option (Int × Int)) : Option (GF p × GF p) := do
  -- 1.
  let Q ← partialWeierstrass W Q
  -- 2.
  if W.mul n Q ≠ none then none
  -- 3.
  return Q

/-- D.1.2.1. -/
def partialMontgomery (M : Montgomery (GF p)) (Q : Option (Int × Int)) : Option (GF p × GF p) := do
  -- 1.
  let (u, v) ← Q
  -- 2.
  let (u, v) := (← element? p u, ← element? p v)
  -- 3.
  if M.B * v ^ 2 ≠ u * (u ^ 2 + M.A * u + 1) then none
  -- 4.
  return (u, v)

/-- D.1.2.2. -/
def fullMontgomery (M : Montgomery (GF p)) (n : Nat) (Q : Option (Int × Int)) : Option (GF p × GF p) := do
  -- 1.
  let Q ← partialMontgomery M Q
  -- 2.
  if M.mul n Q ≠ none then none
  -- 3.
  return Q

/-- D.1.3.1. -/
def partialEdwards (E : Edwards (GF p)) (Q : Int × Int) : Option (GF p × GF p) := do
  -- 1.
  let (x, y) := (← element? p Q.1, ← element? p Q.2)
  -- 2.
  if E.a * x ^ 2 + y ^ 2 ≠ 1 + E.d * x ^ 2 * y ^ 2 then none
  -- 3.
  return (x, y)

/-- D.1.3.2. -/
def fullEdwards (E : Edwards (GF p)) (n : Nat) (Q : Int × Int) : Option (GF p × GF p) := do
  -- 1.
  let Q ← partialEdwards E Q
  -- 2.
  if Q = (0, 1) then none
  -- 3.
  if E.mul n Q ≠ (0, 1) then none
  -- 4.
  return Q

end

section
variable {F α : Type} [Add F] [Sub F] [Mul F] [Div F] [Pow F Nat] [DecidableEq F] [OfNat F 0]

/-- D.1.4.1. `FR` reads a coordinate in the field representation, if it is an element. -/
def partialBinary (FR : α → Option F) (E : BinaryCurve F) (Q : Option (α × α)) : Option (F × F) := do
  -- 1.
  let (x, y) ← Q
  -- 2.
  let (x, y) := (← FR x, ← FR y)
  -- 3.
  if y ^ 2 + x * y ≠ x ^ 3 + E.a * x ^ 2 + E.b then none
  -- 4.
  return (x, y)

/-- D.1.4.2. -/
def fullBinary (FR : α → Option F) (E : BinaryCurve F) (n : Nat) (Q : Option (α × α)) : Option (F × F) := do
  -- 1.
  let Q ← partialBinary FR E Q
  -- 2.
  if E.mul n Q ≠ none then none
  -- 3.
  return Q

end

/-- D.1.4.1: the two representations, for a polynomial of any degree and a bit string of any length. -/
def PolyBasis.read {m : Nat} (r : BitVec m) (x : Nat) : Option (PolyBasis r) :=
  if h : x < 2 ^ m then some (BitVec.ofNatLT x h) else none
def NormalBasis.read {m : Nat} (B : NormalBasis m) (X : Bits) : Option B.Element :=
  if h : X.length = m then some (first m X) else none

/-- D.2.1: compression. -/
def compressPrime {p : Nat} : Option (GF p × GF p) → Option (GF p × Nat)
  -- 1.
  | none => none
  -- 2., 3.
  | some (x, y) => some (x, y.val % 2)

/-- D.2.1: decompression. -/
def decompressPrime {p : Nat} [NeZero p] (W : Weierstrass (GF p)) :
    Option (Int × Int) → Option (Option (GF p × GF p))
  -- 1.
  | none => some none
  | some (x, t) => do
    -- 2., 3.
    let x ← element? p x
    if t ≠ 0 ∧ t ≠ 1 then none
    -- 2.1.
    let w := x ^ 3 + W.a * x + W.b
    -- 2.2.
    let mut y ← tonelliShanks w
    -- 2.3.
    if y = 0 ∧ t = 1 then none
    -- 2.4.
    if t ≠ y.val % 2 then y := -y
    -- 2.5.
    return some (x, y)

/-- D.2.2: the coefficient `a₀`. -/
def PolyBasis.constant {m : Nat} [NeZero m] {r : BitVec m} (α : PolyBasis r) : Bool :=
  BitVec.getLsb α ⟨0, Nat.pos_of_neZero m⟩

/-- D.2.2: compression. -/
def compressBinary {m : Nat} [NeZero m] {r : BitVec m} :
    Option (PolyBasis r × PolyBasis r) → Option (PolyBasis r × Bool)
  -- 1.
  | none => none
  | some (x, y) =>
    -- 2.
    if x = 0 then some (x, 0) else
    -- 3., 3.1.
    let α := y / x
    -- 3.2., 4.
    some (x, α.constant)

/-- D.2.2: decompression. -/
def decompressBinary {m : Nat} [NeZero m] {r : BitVec m} (E : BinaryCurve (PolyBasis r))
    (P : Option (Nat × Nat)) (h : m % 2 = 1 := by bound) : Option (Option (PolyBasis r × PolyBasis r)) :=
  match P with
  -- 1.
  | none => some none
  | some (x, t) => do
    -- 2., 3.
    let x ← PolyBasis.read r x
    if t ≠ 0 ∧ t ≠ 1 then none
    -- 2.1.
    if x = 0 then
      -- 2.1.1.
      if t = 1 then none
      -- 2.1.2., 2.3.
      return some (x, binarySqrt m E.b)
    -- 2.2., 2.2.1.
    let w := x + E.a + E.b / x ^ 2
    -- 2.2.2.
    let mut α ← solveQuadratic m w h
    -- 2.2.3.
    if t ≠ α.constant.toNat then α := α + 1
    -- 2.2.4., 2.3.
    return some (x, α * x)

/-! ## G.1 Implementation of modular arithmetic -/

/-- G.1: the word `A_i` of `w` bits. -/
def word (w A i : Nat) : Nat := A / 2 ^ (w * i) % 2 ^ w

/-- G.1: the number that a concatenation of words of `w` bits denotes. -/
def concat (w : Nat) (words : List Nat) : Nat := words.foldl (fun x a => x * 2 ^ w + a) 0

/-- G.1.1. -/
abbrev p224 : Nat := 2 ^ 224 - 2 ^ 96 + 1

def reduce224 (A : Nat) (_h : A < p224 ^ 2) : Fin p224 :=
  let A := word 32 A
  let T := concat 32 [A 6, A 5, A 4, A 3, A 2, A 1, A 0]
  let S₁ := concat 32 [A 10, A 9, A 8, A 7, 0, 0, 0]
  let S₂ := concat 32 [0, A 13, A 12, A 11, 0, 0, 0]
  let D₁ := concat 32 [A 13, A 12, A 11, A 10, A 9, A 8, A 7]
  let D₂ := concat 32 [0, 0, 0, 0, A 13, A 12, A 11]
  ((T : Int) + S₁ + S₂ - D₁ - D₂) mod p224

/-- G.1.2. -/
def p256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

instance : NeZero p256 := ⟨by decide +kernel⟩

def reduce256 (A : Nat) (_h : A < p256 ^ 2) : Fin p256 :=
  let A := word 32 A
  let T := concat 32 [A 7, A 6, A 5, A 4, A 3, A 2, A 1, A 0]
  let S₁ := concat 32 [A 15, A 14, A 13, A 12, A 11, 0, 0, 0]
  let S₂ := concat 32 [0, A 15, A 14, A 13, A 12, 0, 0, 0]
  let S₃ := concat 32 [A 15, A 14, 0, 0, 0, A 10, A 9, A 8]
  let S₄ := concat 32 [A 8, A 13, A 15, A 14, A 13, A 11, A 10, A 9]
  let D₁ := concat 32 [A 10, A 8, 0, 0, 0, A 13, A 12, A 11]
  let D₂ := concat 32 [A 11, A 9, 0, 0, A 15, A 14, A 13, A 12]
  let D₃ := concat 32 [A 12, 0, A 10, A 9, A 8, A 15, A 14, A 13]
  let D₄ := concat 32 [A 13, 0, A 11, A 10, A 9, 0, A 15, A 14]
  ((T : Int) + 2 * S₁ + 2 * S₂ + S₃ + S₄ - D₁ - D₂ - D₃ - D₄) mod p256

/-- G.1.3. -/
def p384 : Nat := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

instance : NeZero p384 := ⟨by decide +kernel⟩

def reduce384 (A : Nat) (_h : A < p384 ^ 2) : Fin p384 :=
  let A := word 32 A
  let T := concat 32 [A 11, A 10, A 9, A 8, A 7, A 6, A 5, A 4, A 3, A 2, A 1, A 0]
  let S₁ := concat 32 [0, 0, 0, 0, 0, A 23, A 22, A 21, 0, 0, 0, 0]
  let S₂ := concat 32 [A 23, A 22, A 21, A 20, A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12]
  let S₃ := concat 32 [A 20, A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12, A 23, A 22, A 21]
  let S₄ := concat 32 [A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12, A 20, 0, A 23, 0]
  let S₅ := concat 32 [0, 0, 0, 0, A 23, A 22, A 21, A 20, 0, 0, 0, 0]
  let S₆ := concat 32 [0, 0, 0, 0, 0, 0, A 23, A 22, A 21, 0, 0, A 20]
  let D₁ := concat 32 [A 22, A 21, A 20, A 19, A 18, A 17, A 16, A 15, A 14, A 13, A 12, A 23]
  let D₂ := concat 32 [0, 0, 0, 0, 0, 0, 0, A 23, A 22, A 21, A 20, 0]
  let D₃ := concat 32 [0, 0, 0, 0, 0, 0, 0, A 23, A 23, 0, 0, 0]
  ((T : Int) + 2 * S₁ + S₂ + S₃ + S₄ + S₅ + S₆ - D₁ - D₂ - D₃) mod p384

/-- G.1.4. -/
def p521 : Nat := 2 ^ 521 - 1

instance : NeZero p521 := ⟨by decide +kernel⟩

def reduce521 (A : Nat) (_h : A < p521 ^ 2) : Fin p521 :=
  let A := word 521 A
  (A 0 + A 1) mod p521

/-- G.1.5: the number that the ten words denote. -/
def value25519 (A : Vector (BitVec 64) 10) : Nat :=
  let A := A.map BitVec.toNat
  A[9] * 2 ^ 230 + A[8] * 2 ^ 204 + A[7] * 2 ^ 179 + A[6] * 2 ^ 153 + A[5] * 2 ^ 128 + A[4] * 2 ^ 102 +
    A[3] * 2 ^ 77 + A[2] * 2 ^ 51 + A[1] * 2 ^ 26 + A[0]

/-- G.1.6. -/
def reduce448 (A : Nat) (_h : A < p448 ^ 2) : Fin p448 :=
  let A := word 224 A
  let S₁ := concat 224 [A 1, A 0]
  let S₂ := concat 224 [A 2, A 2]
  let S₃ := concat 224 [A 3, A 3]
  let S₄ := concat 224 [A 3, 0]
  (S₁ + S₂ + S₃ + S₄) mod p448

/-! ## G.2 Scalar multiplication for Koblitz curves -/

namespace Koblitz

/-- G.2. -/
def τ {F : Type} [Pow F Nat] : Option (F × F) → Option (F × F)
  | none => none
  | some (x, y) => some (x ^ 2, y ^ 2)

def μ (a : Fin 2) : Int := (-1) ^ (1 - a.val)

/-- G.2: terms `m` and `m + 1` of the sequence with `x(m) = μ x(m - 1) - 2 x(m - 2) + c`. -/
def terms (μ c x₀ x₁ : Int) : Nat → Int × Int
  | 0 => (x₀, x₁)
  | m + 1 => let (x, y) := terms μ c x₀ x₁ m; (y, μ * y - 2 * x + c)

def s (a i : Fin 2) (m : Nat) : Int := (terms (μ a) ((-1) ^ i.val) 0 (1 - i.val) m).1
def V (a : Fin 2) (m : Nat) : Int := (terms (μ a) 0 2 (μ a) m).1

def Round (x : Rat) : Int := (x + 1 / 2).floor

/-- G.2: the `f_i` and `η_i` of step 1. -/
def approximate (m : Nat) (a : Fin 2) (C k : Nat) (i : Fin 2) : Int × Rat :=
  -- 1.1.
  let k' := ((k : Rat) / 2 ^ (a.val - C + (m - 9) / 2 : Int)).floor
  -- 1.2.
  let g' := s a i m * k'
  -- 1.3.
  let h' := ((g' : Rat) / 2 ^ m).floor
  -- 1.4.
  let j' := V a m * h'
  -- 1.5.
  let l' := Round ((g' + j') / 2 ^ ((m + 5) / 2))
  -- 1.6.
  let l : Rat := l' / 2 ^ C
  -- 1.7.
  let f := Round l
  -- 1.8.
  (f, l - f)

/-- G.2: steps 1 to 8. -/
def reduce (m : Nat) (a : Fin 2) (C k : Nat) : Int × Int := Id.run do
  let μ := μ a
  let (s₀, s₁) := (s a 0 m, s a 1 m)
  -- 1.
  let (f₀, η₀) := approximate m a C k 0
  let (f₁, η₁) := approximate m a C k 1
  -- 1.9.
  let mut (h₀, h₁) : Int × Int := (0, 0)
  -- 2.
  let η := 2 * η₀ + μ * η₁
  -- 3.
  if η ≥ 1 then
    if η₀ - 3 * μ * η₁ < -1 then h₁ := μ else h₀ := 1
  else if η₀ + 4 * μ * η₁ ≥ 2 then h₁ := μ
  -- 4.
  if η < -1 then
    if η₀ - 3 * μ * η₁ ≥ 1 then h₁ := -μ else h₀ := -1
  else if η₀ + 4 * μ * η₁ < -2 then h₁ := -μ
  -- 5.
  let q₀ := f₀ + h₀
  -- 6.
  let q₁ := f₁ + h₁
  -- 7.
  let r₀ := k - (s₀ + μ * s₁) * q₀ - 2 * s₁ * q₁
  -- 8.
  let r₁ := s₁ * q₀ - s₀ * q₁
  return (r₀, r₁)

/-- The measure by which step 11 ends: a multiple of the norm of `r₀ + r₁ τ`. -/
def measure (μ r₀ r₁ : Int) : Nat := ((if r₀ % 2 = 1 then 3 else 2) * ((2 * r₀ + μ * r₁) ^ 2 + 7 * r₁ ^ 2)).toNat

theorem sq_pos (x : Int) : 0 ≤ x ^ 2 ∧ (x ≠ 0 → 1 ≤ x ^ 2) ∧ (x ≠ 0 → x ≠ 1 → x ≠ -1 → 4 ≤ x ^ 2) := by
  have e : x ^ 2 = (x.natAbs * x.natAbs : Nat) := by rw [Int.natAbs_mul_self, Int.pow_succ, Int.pow_one]
  have mono := fun k (h : k ≤ x.natAbs) => Nat.mul_le_mul h h
  have := mono 1; have := mono 2; omega

theorem measure_even (a : Fin 2) {r₀ r₁ : Int} (h : r₀ ≠ 0 ∨ r₁ ≠ 0) (even : ¬r₀ % 2 = 1) :
    measure (μ a) (r₁ + μ a * r₀ / 2) (-r₀ / 2) < measure (μ a) r₀ r₁ := by
  obtain ⟨k, rfl⟩ : ∃ k, r₀ = 2 * k := ⟨r₀ / 2, by omega⟩
  have hμ : μ a = 1 ∨ μ a = -1 := by revert a; decide
  generalize μ a = μ at *
  rw [show μ * (2 * k) / 2 = μ * k by rcases hμ with rfl | rfl <;> omega, show -(2 * k) / 2 = -k by omega]
  have half : (2 * (2 * k) + μ * r₁) ^ 2 + 7 * r₁ ^ 2 = 2 * ((2 * (r₁ + μ * k) + μ * -k) ^ 2 + 7 * (-k) ^ 2) := by
    rcases hμ with rfl | rfl <;> grind
  have := sq_pos (2 * (r₁ + μ * k) + μ * -k)
  have := sq_pos (-k)
  have : k = 0 → 2 * (r₁ + μ * k) + μ * -k ≠ 0 := by grind
  simp only [measure, even, half, ↓reduceIte]; split <;> omega

theorem measure_odd (a : Fin 2) {r₀ r₁ : Int} (odd : r₀ % 2 = 1) :
    let r := r₀ - (2 - (r₀ - 2 * r₁) % 4)
    measure (μ a) (r₁ + μ a * r / 2) (-r / 2) < measure (μ a) r₀ r₁ := by
  intro r
  have hμ : μ a = 1 ∨ μ a = -1 := by revert a; decide
  generalize μ a = μ at *
  obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
  obtain ⟨u, hu, hr⟩ : ∃ u, (u = 1 ∨ u = -1) ∧ r₀ = 2 * k + u := ⟨r₀ - r, by omega, by omega⟩
  have even : ¬(r₁ + μ * k) % 2 = 1 := by rcases hμ with rfl | rfl <;> omega
  rw [hk, show μ * (2 * k) / 2 = μ * k by rcases hμ with rfl | rfl <;> omega, show -(2 * k) / 2 = -k by omega]
  have gap : 3 * ((2 * r₀ + μ * r₁) ^ 2 + 7 * r₁ ^ 2) = 2 * ((2 * (r₁ + μ * k) + μ * -k) ^ 2 + 7 * (-k) ^ 2) +
      (2 * (2 * r₀ + μ * r₁ + u) ^ 2 - 6 + 14 * r₁ ^ 2) := by
    subst hr; rcases hμ with rfl | rfl <;> rcases hu with rfl | rfl <;> grind
  have := sq_pos (2 * (r₁ + μ * k) + μ * -k)
  have := sq_pos (-k)
  have := sq_pos (2 * r₀ + μ * r₁ + u)
  have := sq_pos r₁
  have : r₁ = 0 → 2 * r₀ + μ * r₁ + u ≠ 1 ∧ 2 * r₀ + μ * r₁ + u ≠ -1 ∧ 2 * r₀ + μ * r₁ + u ≠ 0 := by
    rcases hμ with rfl | rfl <;> omega
  simp only [measure, even, odd, ↓reduceIte, gap]; omega

variable {F : Type} [Add F] [Sub F] [Mul F] [Div F] [Pow F Nat] [DecidableEq F] [OfNat F 0] [OfNat F 1]

/-- 3.3: the Koblitz curve `E_a`. -/
def curve (a : Fin 2) : BinaryCurve F := { a := if a = 0 then 0 else 1, b := 1 }

/-- G.2: steps 11 and 12. -/
def «while» (a : Fin 2) (r₀ r₁ : Int) (Q P₀ : Option (F × F)) : Option (F × F) :=
  -- 11.
  if h : r₀ ≠ 0 ∨ r₁ ≠ 0 then
    -- 11.1.
    if odd : r₀ % 2 = 1 then
      -- 11.1.1.
      let u := 2 - (r₀ - 2 * r₁) % 4
      -- 11.1.2.
      let r₀' := r₀ - u
      -- 11.1.3.
      let Q := if u = 1 then (curve a).add Q P₀ else Q
      -- 11.1.4.
      let Q := if u = -1 then (curve a).add Q (BinaryCurve.neg P₀) else Q
      -- 11.2., 11.3.
      «while» a (r₁ + μ a * r₀' / 2) (-r₀' / 2) Q (τ P₀)
    else «while» a (r₁ + μ a * r₀ / 2) (-r₀ / 2) Q (τ P₀)
  -- 12.
  else Q
termination_by measure (μ a) r₀ r₁
decreasing_by exact measure_odd a odd; exact measure_even a h odd

/-- G.2. -/
def mul (m : Nat) (a : Fin 2) (C k : Nat) (P : Option (F × F)) (_h : 5 < C ∧ m % 2 = 1 := by bound) :
    Option (F × F) :=
  let (r₀, r₁) := reduce m a C k
  -- 9., 10.
  «while» a r₀ r₁ none P

end Koblitz

/-! ## G.3.2, G.3.3 Conversion between the bases -/

section
variable {m : Nat} [NeZero m]

/-- G.3.2: the product of a row and a matrix over GF(2). -/
def rowTimes (x : Vector Bool m) (M : Vector (Vector Bool m) m) : Vector Bool m := Id.run do
  let mut y := zeros m
  for i in List.finRange m do
    if x[i] then y := y ^^^ M[i]
  return y

/-- G.3.2: the rows represent `β^(m-1), …, β, 1`. -/
def Γ {B : NormalBasis m} (β : B.Element) : Vector (Vector Bool m) m := Id.run do
  let mut rows := Vector.replicate m (zeros m)
  let mut power : B.Element := 1
  for i in (List.finRange m).reverse do
    rows := rows.set i power
    power := power * β
  return rows

def polynomialToNormal {r : BitVec m} {B : NormalBasis m} (β : B.Element) (p : PolyBasis r) : B.Element :=
  rowTimes p.bits (Γ β)

def Γ233 : N233.Element := .hex 0x0be19b8959528bbc490038f4bc4da8bdfc1ca36bb05853fd0ed0ae200ce
def Γ283 : N283.Element := .hex 0x3347f17521fdabc62ec1551acf156fb0bceb855f174d4c17807511c9f745382add53bc3
def Γ409 : N409.Element :=
  .hex 0x0eb00f2ea95fd6c64024e7f0b68b81f5ff8a467acc2b4c3b93728436265c7ffa06d896cae3a7e31e295ec303eb9f769de78bef5
def Γ571 : N571.Element :=
  .hex 0x7940ffaef9965134d59dcbfe5bf239be4fe4b4105959c5d4d942ffd46ea35f3e3cdb0e104a2aa01cef30a3a49478011196bfb43c55091b61174d7c08d0cdd613bf6748abad972a4

/-- G.3.3: the rows represent `β, β^2, β^(2^2), …`. -/
def Δ {r : BitVec m} (β : PolyBasis r) : Vector (Vector Bool m) m := Id.run do
  let mut rows := Vector.replicate m (zeros m)
  let mut power := β
  for i in List.finRange m do
    rows := rows.set i power.bits
    power := power ^ 2
  return rows

def normalToPolynomial {r : BitVec m} {B : NormalBasis m} (β : PolyBasis r) (n : B.Element) : PolyBasis r :=
  .ofBits (rowTimes n (Δ β))

def Δ233 : PolyBasis f233 := .hex 0x1499e398ac5d79e368559b35ca49bb7305da6c0390bcf9e2300253203c9
def Δ283 : PolyBasis f283 := .hex 0x31e0ed791c3282dc5624a720818049d053e8c7ab8663792bc1d792eba9867fc7b317a99
def Δ409 : PolyBasis f409 :=
  .hex 0x0dfa06be206aa97b7a41fffb9b0c55f8f048062fbe8381b4248adf92912ccc8e3f91a24e1cfb3950532b988971c23042e85708d
def Δ571 : PolyBasis f571 :=
  .hex 0x452186bbf5840a0bcf8c9f02a54efa04e813b43c3d4149606c4d27b487bf107393c8907f79d9778beb35ee87467d3288274caebda6ce05aeb4ca5cf3c3044bd4372232f2c1a27c4

end

end Standards.Sp800186Second
