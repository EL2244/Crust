import Theorems.Sp800186Second.Field
import Theorems.Sp800186Second.Selection

/-! The second text of SP 800-186 agrees with the first. Each theorem has the name of the definition in the second text. -/
namespace Standards.Sp800186Second.Agree
variable {m p : ℕ} {r : BitVec m}
set_option exponentiation.threshold 600

theorem run_ite {c : Prop} {_ : Decidable c} : ((if c then pure true else pure false : Id Bool).run = true) = c := by
  split <;> simp [*]

/-! ## 2, A Curves -/

theorem trace (q h n : ℕ) : trace q (h * n) = Sp800186.tr q h n := by simp [Sp800186Second.trace, Sp800186.tr]

/-- What the second text computes from the operations of the polynomial basis, it computes from those of `GF2`. -/
theorem transfer [IsField r] {β : Sort _} (f : Mul (BitVec m) → Div (BitVec m) → Pow (BitVec m) ℕ → β) :
    f (inferInstanceAs (Mul (PolyBasis r))) (inferInstanceAs (Div (PolyBasis r))) (inferInstanceAs (Pow (PolyBasis r) ℕ)) =
    f (inferInstanceAs (Mul (GF2 m r))) (inferInstanceAs (Div (GF2 m r))) (inferInstanceAs (Pow (GF2 m r) ℕ)) :=
  congr (congr (congrArg f sameMul) sameDiv) samePow

/-- Two operations that agree on a closed set have the same multiples there. -/
theorem iterate_congr {α : Type} {op op' : α → α → α} {e x : α} (S : α → Prop) (he : S e) (hx : S x)
    (h : ∀ a b, S a → S b → op a b = op' a b ∧ S (op' a b)) (k : ℕ) :
    iterate op e x k = iterate op' e x k ∧ S (iterate op' e x k) := by
  induction k using Nat.strong_induction_on with | _ k ih
  rw [iterate.eq_1 op, iterate.eq_1 op']
  split
  · exact ⟨rfl, he⟩
  obtain ⟨e, s⟩ := ih (k / 2) (by omega)
  simp only [e, (h _ _ s s).1]
  split
  exacts [⟨rfl, (h _ _ s s).2⟩, h _ _ (h _ _ s s).2 hx]

theorem onCurve_add [IsField r] {B : BinaryWeierstrass (GF2 m r)} (hb : B.b ≠ 0) {P Q} (hP : B.OnCurve P)
    (hQ : B.OnCurve Q) : B.OnCurve (B.add P Q) :=
  have : B.Smooth := ⟨hb⟩
  ((⟨P, hP⟩ : B.Point) + ⟨Q, hQ⟩).2

/-- The curve with the same coefficients. -/
abbrev curve (B : BinaryWeierstrass (GF2 m r)) : BinaryCurve (PolyBasis r) := ⟨B.a, B.b⟩

theorem BinaryCurve.OnCurve (B : BinaryWeierstrass (GF2 m r)) (P) : (curve B).OnCurve P ↔ B.OnCurve P := by
  rcases P with _ | ⟨x, y⟩
  · rfl
  · exact iff_of_eq (congrArg₂ (fun i j => @Sp800186Second.BinaryCurve.OnCurve (GF2 m r) _ i j ⟨B.a, B.b⟩ (some (x, y))) sameMul samePow)

theorem BinaryCurve.neg (P) : BinaryCurve.neg (F := PolyBasis r) P = BinaryWeierstrass.neg (F := GF2 m r) P := by
  cases P <;> rfl

theorem BinaryCurve.add [IsField r] (B : BinaryWeierstrass (GF2 m r)) {P Q} (hP : B.OnCurve P) (hQ : B.OnCurve Q) :
    (curve B).add P Q = B.add P Q := by
  refine (transfer fun a b c => @Sp800186Second.BinaryCurve.add (GF2 m r) _ _ a b c _ ⟨B.a, B.b⟩ P Q).trans ?_
  change Sp800186Second.BinaryCurve.add (F := GF2 m r) ⟨B.a, B.b⟩ P Q = _
  rcases P with _ | ⟨x₁, y₁⟩ <;> rcases Q with _ | ⟨x₂, y₂⟩ <;> try rfl
  simp only [BinaryWeierstrass.OnCurve] at hP hQ
  simp only [Sp800186Second.BinaryCurve.add, BinaryWeierstrass.add, Sp800186Second.BinaryCurve.neg, Option.some.injEq,
    Prod.mk.injEq, ne_eq, @eq_comm _ x₂ x₁]
  by_cases hx : x₁ = x₂
  · subst hx
    have : (y₁ + y₂) * (y₂ + (x₁ + y₁)) = 0 := by grind
    by_cases hy : y₁ = y₂
    · subst hy; simp only [and_self, not_true, ↓reduceIte]; split
      · rfl
      · congr 2 <;> grind
    · rw [if_yes (by grind), if_yes (by grind)]
  · simp [hx]

theorem BinaryCurve.mul [IsField r] (B : BinaryWeierstrass (GF2 m r)) (hb : B.b ≠ 0) {P} (hP : B.OnCurve P) (k : ℕ) :
    (curve B).mul k P = B.mul k P :=
  (iterate_congr (e := none) B.OnCurve trivial hP (fun _ _ ha hb' => ⟨BinaryCurve.add B ha hb', onCurve_add hb ha hb'⟩) k).1

/-! ## 3 Recommended curves -/

theorem primes : p25519 = Rfc7748.p25519 ∧ p448 = Rfc7748.p448 ∧ p224 = Sp800186.P224.p ∧ p256 = Sp800186.P256.p ∧
    p384 = Sp800186.P384.p ∧ p521 = Sp800186.P521.p := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same coefficients, base point, order and cofactor, and the trace that follows from them. -/
def Same {C : Type → Type} (D : Domain C p) (curve : C (GF p)) (G : GF p × GF p) (n h : ℕ) : Prop :=
  D.curve = curve ∧ D.G = G ∧ D.n = n ∧ D.h = h ∧ D.tr = Sp800186.tr p h n

local macro "same" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, rfl, ?_⟩; congr 1; all_goals first | rfl | decide +kernel))

theorem W25519 : let D := Sp800186.W25519; Same W25519 D.weierstrass D.G D.n D.h := by same
theorem W448 : let D := Sp800186.W448; Same W448 D.weierstrass D.G D.n D.h := by same
theorem Curve25519 : let D := Sp800186.Curve25519; Same Curve25519 D.toMontgomery D.G D.n D.h := by same
theorem Curve448 : let D := Sp800186.Curve448; Same Curve448 D.toMontgomery D.G D.n D.h := by same
theorem Edwards25519 : let D := Sp800186.Edwards25519; Same Edwards25519 D.toEdwards D.G D.n D.h := by same
theorem Edwards448 : let D := Sp800186.Edwards448; Same Edwards448 D.toEdwards D.G D.n D.h := by same
theorem E448 : let D := Sp800186.E448; Same E448 D.toEdwards D.G D.n D.h := by same

theorem polynomials : Fq.binary 233 f233 = Sp800186.F233 ∧ Fq.binary 283 f283 = Sp800186.F283 ∧
    Fq.binary 409 f409 = Sp800186.F409 ∧ Fq.binary 571 f571 = Sp800186.F571 := by
  have e {m} {r r' : BitVec m} {odd} (h : r = r') : Fq.binary m r odd = .binary m r' odd := by subst h; rfl
  exact ⟨e (by decide +kernel), e (by decide +kernel), e (by decide +kernel), e (by decide +kernel)⟩

theorem isField : IsField f233 ∧ IsField f283 ∧ IsField f409 ∧ IsField f571 := by
  have e {m} {r r' : BitVec m} (i : Fact (Irreducible (modulus r'))) (h : r = r' ∧ m % 2 = 1 ∧ 1 < m) : IsField r :=
    ⟨h.1 ▸ i.out, h.2.1, h.2.2⟩
  exact ⟨e irreducible233 (by decide +kernel), e irreducible283 (by decide +kernel), e irreducible409 (by decide +kernel),
    e irreducible571 (by decide +kernel)⟩

/-- The normal basis with the same `T` and `u`. -/
def basis (B : Sp800186.NormalBasis m) : NormalBasis m where
  T := B.T
  u := B.u
  parity := B.parity
  order := ⟨B.order.1, fun j hj h => B.order.2 ⟨j, by omega⟩ (List.mem_map.2 ⟨⟨j - 1, by omega⟩, List.mem_finRange _,
    Subtype.ext (by simp; omega)⟩)⟩

theorem basis_surjective : Function.Surjective (basis (m := m)) := fun B =>
  ⟨⟨B.T, B.u, B.parity, B.order.1, fun t _ => B.order.2 t (by have := t.2; omega) t.2.1⟩, rfl⟩

theorem bases : N233 = basis Sp800186.F233.normalBasis ∧ N283 = basis Sp800186.F283.normalBasis ∧
    N409 = basis Sp800186.F409.normalBasis ∧ N571 = basis Sp800186.F571.normalBasis := ⟨rfl, rfl, rfl, rfl⟩

/-- The same parameters in both bases. -/
def SameBinary [NeZero m] {B r' odd} (D : BinaryDomain r B) (D' : Standards.Domain (.binary m r' odd))
    (b : Vector Bool m) (G : Vector Bool m × Vector Bool m) (Seed : Option (Vector Bool 160)) : Prop :=
  ((D.polynomial.a, D.polynomial.b, D.G) : BitVec m × BitVec m × BitVec m × BitVec m) = (D'.a, D'.b, D'.G) ∧
  (D.n, D.h, D.tr) = (D'.n, D'.h, Sp800186.tr (2 ^ m) D'.h D'.n) ∧
  D.normal.a = .replicate m (D'.a = 1) ∧ D.normal.b = b ∧ D.normalG = G ∧
  D.Seed.map (bitsOfBytesMsb ·) = Seed.map (·.toList)

local macro "same_binary" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩; all_goals first | decide +kernel | rfl))

theorem K233 : SameBinary K233 Sp800186.K233 (.replicate _ 1) Sp800186.K233.normalG none := by
  same_binary
theorem K283 : SameBinary K283 Sp800186.K283 (.replicate _ 1) Sp800186.K283.normalG none := by
  same_binary
theorem K409 : SameBinary K409 Sp800186.K409 (.replicate _ 1) Sp800186.K409.normalG none := by
  same_binary
theorem K571 : SameBinary K571 Sp800186.K571 (.replicate _ 1) Sp800186.K571.normalG none := by
  same_binary
theorem B233 : SameBinary B233 Sp800186.B233 Sp800186.B233.normalb Sp800186.B233.normalG Sp800186.B233.Seed := by
  same_binary
theorem B283 : SameBinary B283 Sp800186.B283 Sp800186.B283.normalb Sp800186.B283.normalG Sp800186.B283.Seed := by
  same_binary
theorem B409 : SameBinary B409 Sp800186.B409 Sp800186.B409.normalb Sp800186.B409.normalG Sp800186.B409.Seed := by
  same_binary
theorem B571 : SameBinary B571 Sp800186.B571 Sp800186.B571.normalb Sp800186.B571.normalG Sp800186.B571.Seed := by
  same_binary

/-! ## B Relationships between curve models -/

section
variable [NeZero p]

theorem parameters : @edwardsOf = @Sp800186.edwardsOf ∧ @montgomeryOf = @Sp800186.montgomeryOf ∧
    @weierstrassOf = @Sp800186.weierstrassOf := ⟨rfl, rfl, rfl⟩

theorem fromMontgomery (f : GF p × GF p → GF p × GF p) :
    fromMontgomery (fun u v => f (u, v)) = Sp800186.toEdwardsBy f := by funext P; cases P <;> rfl

theorem fromEdwards (f : GF p × GF p → GF p × GF p) :
    fromEdwards (fun x y => f (x, y)) = Sp800186.toMontgomeryBy f := rfl

theorem montgomeryToEdwards : montgomeryToEdwards (p := p) = Sp800186.montgomeryToEdwards := by
  funext P; cases P <;> rfl
theorem edwardsToMontgomery : edwardsToMontgomery (p := p) = Sp800186.edwardsToMontgomery := rfl
theorem α : α25519 = Sp800186.Curve25519.α ∧ α448 = Sp800186.Curve448.α := ⟨rfl, rfl⟩
theorem toEdwards : Curve25519.toEdwards25519 = Sp800186.Curve25519.toEdwards25519 ∧
    Curve448.toE448 = Sp800186.Curve448.toE448 := by
  constructor <;> funext P <;> cases P <;> rfl
theorem toMontgomery : Edwards25519.toCurve25519 = Sp800186.Edwards25519.toCurve25519 ∧
    E448.toCurve448 = Sp800186.E448.toCurve448 := ⟨rfl, rfl⟩

theorem montgomeryToWeierstrass (M : Montgomery (GF p)) :
    montgomeryToWeierstrass M = Sp800186.montgomeryToWeierstrass M := by funext P; cases P <;> rfl

private theorem div_one (x : GF p) : x / 1 = x := by
  have one (k : ℕ) : (1 : GF p) ^ k = 1 := GF.ext (by rw [GF.val_pow]; simp [show (1 : GF p).val = 1 % p from rfl, ← Nat.pow_mod])
  refine GF.ext ?_
  rw [show x / 1 = x * 1 ^ (p - 2) from rfl, one, GF.val_mul, show (1 : GF p).val = 1 % p from rfl]
  simp [Nat.mod_eq_of_lt x.val_lt]

theorem toWeierstrass :
    Curve25519.toW25519 = Sp800186.montgomeryToWeierstrass Sp800186.Curve25519.toMontgomery ∧
    Curve448.toW448 = Sp800186.montgomeryToWeierstrass Sp800186.Curve448.toMontgomery := by
  constructor <;> funext P <;> rcases P with _ | ⟨u, v⟩ <;> try rfl
  all_goals exact congrArg some (Prod.ext (congrArg₂ (· + ·) (div_one u).symm (GF.ext (by decide +kernel))) (div_one v).symm)

theorem edwardsToWeierstrass (E : Edwards (GF p)) : edwardsToWeierstrass E = Sp800186.edwardsToWeierstrass E :=
  funext fun _ => congrFun (montgomeryToWeierstrass _) _

theorem isogenies : Edwards448.toCurve448 = Rfc7748.edwards448.toMontgomery ∧
    Curve448.toEdwards448 = Rfc7748.curve448.toEdwards448 ∧ Edwards448.toE448 = Sp800186.Edwards448.toE448 :=
  ⟨rfl, rfl, rfl⟩

end

/-! ## F Data conversion -/

theorem toInteger [NeZero p] {odd} (a : GF p) (b : GF2 m r) :
    primeToInteger a = Sp800186.fieldElementToInteger (K := .prime p) a ∧
    binaryToInteger (r := r) b = Sp800186.fieldElementToInteger (K := .binary m r odd) b := ⟨rfl, rfl⟩

theorem fromInteger [NeZero p] {odd} (x : ℕ) :
    integerToPrime p x = Sp800186.integerToFieldElement (.prime p) x ∧
    integerToBinary r x = Sp800186.integerToFieldElement (.binary m r odd) x := ⟨rfl, rfl⟩

theorem integerToBits (l x : ℕ) (h) : integerToBits l x h = Sp800186.integerToBitString l x h := by
  ext i hi; simp [Sp800186Second.integerToBits, Sp800186.integerToBitString, BitVec.getElem_eq_testBit_toNat]

theorem bitsToInteger : bitsToInteger = Sp800186.bitStringToInteger := rfl

/-! ## C Generation details -/

private theorem pow_ne_one {n : ℕ} [NeZero n] (q k : ℕ) (h : n ≠ 1) : GF.ofNat n q ^ k ≠ 1 ↔ q ^ k % n ≠ 1 := by
  have := NeZero.ne n
  rw [Ne, Ne, ← Nat.mod_eq_of_lt (show 1 < n by omega)]
  exact not_congr ⟨fun e => by have := congrArg GF.val e; rwa [GF.val_pow, GF.val_ofNat, ← Nat.pow_mod] at this,
    fun e => GF.ext (by rwa [GF.val_pow, GF.val_ofNat, ← Nat.pow_mod])⟩

/-- The first text leaves criterion 3 to the theorems. -/
theorem criteria (prime : ℕ → Bool) (one : prime 1 = false) (q card h n order : ℕ) [NeZero n] :
    criteria prime q card h n order = (Sp800186.criteria prime q card h n && order = n) := by
  by_cases e : n = 1
  · subst e; simp [Sp800186Second.criteria, Sp800186.criteria, one]
  rw [Bool.eq_iff_iff]
  simp only [Sp800186Second.criteria, Sp800186.criteria, pow_ne_one _ _ e]
  simp; tauto

instance (H : Hash) : NeZero (8 * H.L) := ⟨by have := H.sizes; omega⟩

/-- Bytes as bits. -/
abbrev bits {n : ℕ} (s : Vector Byte n) : Vector Bool (8 * n) := first _ (bitsOfBytesMsb s)

/-- A hash function on bytes, on strings of bits of the length of its output. -/
abbrev onBits (H : Hash) : Sp800186.HASH (8 * H.L) := Standards.onBits fun s => H s (by have := H.sizes; simp; omega)

theorem SHA1 : onBits Fips180.SHA1.bytes = Sp800186.SHA1 := by
  funext s; apply Vector.toList_inj.1
  simp [Standards.onBits, Sp800186.SHA1, bitsOfBytesMsb_bytesOfBitsMsb]

private theorem bytes_bits {n : ℕ} (s : Vector Byte n) : bytesOfBitsMsb (bits s) = s :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj (by simp [bitsOfBytesMsb_bytesOfBitsMsb, List.take_of_length_le]))

theorem expand (H : Hash) (v w s hw) : expand H v w s hw = Sp800186.expandSeed (onBits H) (bits s) v w hw := by
  simp [Sp800186Second.expand, Sp800186.expandSeed, Standards.onBits, bytes_bits, integerToBits, bitsToInteger, LSB,
    List.take_of_length_le]

theorem primeInteger [NeZero p] (H : Hash) (s) : primeInteger H p s = Sp800186.primeC p (onBits H) (bits s) := by
  simp only [Sp800186Second.primeInteger, expand]; rfl

private theorem ofNat [NeZero p] (c : ℕ) : integerToPrime p c = .ofNat p c := rfl

theorem verifyPrime [NeZero p] (H : Hash) (b s) : verifyPrime H p b s = Sp800186.verifyPrime (onBits H) b (bits s) := by
  simp only [Sp800186Second.verifyPrime, primeInteger]; rfl

theorem binaryElement [NeZero m] (H : Hash) (B : NormalBasis m) (s) :
    binaryElement H B s = Sp800186.binaryH m (onBits H) (bits s) := by
  simp only [Sp800186Second.binaryElement, expand]; rfl

theorem verifyBinary [NeZero m] (H : Hash) (B : NormalBasis m) (b s) :
    verifyBinary H B b s = Sp800186.verifyBinary (onBits H) b (bits s) :=
  congrArg (fun c : B.Element => decide (c = b)) (binaryElement H B s)

/-- Two loops that try `i, i + 1, …` agree if their attempts do. `G ⊥ i` is attempt `i` of the second loop. -/
theorem loops {α β γ : Type} {f : ℕ → Option α} {g : ℕ → Option β} (φ : α → γ) (ψ : β → γ)
    {F : (ℕ → Option α) → ℕ → Option α} {G : (ℕ → Option β) → ℕ → Option β}
    (pf : ∀ motive : ℕ → α → Prop, (∀ n, (∀ i r, n i = some r → motive i r) → ∀ i r, F n i = some r → motive i r) →
      ∀ i r, f i = some r → motive i r)
    (pg : ∀ motive : ℕ → β → Prop, (∀ n, (∀ i r, n i = some r → motive i r) → ∀ i r, G n i = some r → motive i r) →
      ∀ i r, g i = some r → motive i r)
    (hf : ∀ i, f i = F f i) (hg : ∀ i, g i = G g i)
    (step : ∀ i, (∀ n n', F n i = n (i + 1) ∧ G n' i = n' (i + 1)) ∨
      ∃ a b, φ a = ψ b ∧ ∀ n n', F n i = some a ∧ G n' i = some b) (i : ℕ) :
    (f i).map φ = (g i).map ψ := by
  refine Option.ext fun c => ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  · refine pf (fun i r => (g i).map ψ = some (φ r)) (fun n ih i r h => ?_) i r hr
    rw [hg]; rcases step i with s | ⟨a, b, e, s⟩
    · rw [(s n g).2]; exact ih _ _ ((s n g).1 ▸ h)
    · rw [(s n g).1] at h; cases h; rw [(s n g).2, e]; rfl
  · refine pg (fun i r => (f i).map φ = some (ψ r)) (fun n ih i r h => ?_) i r hr
    rw [hf]; rcases step i with s | ⟨a, b, e, s⟩
    · rw [(s f n).1]; exact ih _ _ ((s f n).2 ▸ h)
    · rw [(s f n).2] at h; cases h; rw [(s f n).1, ← e]; rfl

/-- For a generator that does not fail. -/
theorem generatePrime [NeZero p] (H : Hash) (seeds : ℕ → Vector Byte H.L)
    (choose : (c : GF p) → Option {E : Curve (.prime p) // c * E.b ^ 2 = E.a ^ 3}) (suitable : Curve (.prime p) → Bool) (i) :
    (generatePrime H p (some <| seeds ·) (fun c => (choose c).map fun E => ⟨E.1.weierstrass, E.2⟩)
      (fun W => suitable ⟨W.a, W.b⟩) i).map (·.map fun (s, W) => (bits s, ⟨W.a, W.b⟩)) =
    (Sp800186.generatePrime (onBits H) (bits <| seeds ·) choose suitable i).map some := by
  refine loops _ _ (generatePrime.partial_correctness _ _ _ _ _) (Sp800186.generatePrime.partial_correctness _ _ _ _)
    (fun i => by rw [Sp800186Second.generatePrime]) (fun i => by rw [Sp800186.generatePrime]) (fun i => ?_) i
  have e (c : ℕ) : (4 * c + 27) mod p = 0 ↔ (4 * c + 27) % p = 0 := by
    rw [Fin.ext_iff, val_mod, Fin.val_zero]; norm_cast
  dsimp only; rw [← primeInteger]
  simp only [e, ← ofNat]
  generalize Sp800186Second.primeInteger H p (seeds i) = c
  split
  · simp
  cases choose (integerToPrime p c)
  · simp
  · simp only [Option.map_some]; split <;> simp

/-- For a generator that does not fail, and a fixed `a`. -/
theorem generateBinary [NeZero m] (H : Hash) (B : NormalBasis m) (seeds : ℕ → Vector Byte H.L) (a : Vector Bool m)
    (suitable : (a b : Vector Bool m) → Bool) (i) :
    (generateBinary H B (some <| seeds ·) (fun _ => a) (fun E => suitable E.a E.b) i).map
      (·.map fun (s, E) => (bits s, E.a, E.b)) =
    (Sp800186.generateBinary (onBits H) (bits <| seeds ·) (fun _ => a) suitable i).map some := by
  refine loops _ _ (generateBinary.partial_correctness _ _ _ _ _) (Sp800186.generateBinary.partial_correctness _ _ _ _)
    (fun i => Sp800186Second.generateBinary.eq_1 ..) (fun i => by rw [Sp800186.generateBinary]) (fun i => ?_) i
  simp only [binaryElement]
  split <;> simp

/-! ## E Auxiliary functions -/

theorem binarySqrt [NeZero m] (x : GF2 m r) : binarySqrt (F := PolyBasis r) m x = Sp800186.binarySqrt x :=
  congrArg (fun i : Pow (BitVec m) ℕ => i.pow x (2 ^ (m - 1))) samePow

private theorem ite_prod {α β : Type} (c : Prop) [Decidable c] (a a' : α) (b : β) :
    (if c then a else a', b) = if c then (a, b) else (a', b) := by split <;> rfl

theorem powerSum [NeZero m] (step : ℕ) (w : GF2 m r) : powerSum (F := PolyBasis r) m step w =
    (Sp800186.conjugates w).zipIdx.foldl (fun (s : GF2 m r) (x, i) => if step ∣ i then s + x else s) 0 := by
  refine (congrArg (fun i => @Sp800186Second.powerSum (GF2 m r) _ i _ m step w) samePow).trans ?_
  have key (k j : ℕ) (s w : GF2 m r) :
      ((List.range' j (k + 1)).foldl (fun (a : GF2 m r × GF2 m r) i => (if step ∣ i then a.1 + a.2 else a.1, a.2 ^ 2)) (s, w)).1 =
      (((List.range' j k).scanl (fun x _ => x ^ 2) w).zipIdx j).foldl (fun s (x, i) => if step ∣ i then s + x else s) s := by
    induction k generalizing j s w with
    | zero => simp
    | succ k ih => rw [List.range'_succ, List.foldl_cons, ih]; simp [List.range'_succ]
  have := key (m - 1) 0 0 w
  rw [Nat.sub_add_cancel (Nat.pos_of_neZero m), ← List.range_eq_range', ← List.range_eq_range',
    ← List.map_coe_finRange_eq_range (n := m), List.foldl_map] at this
  refine Eq.trans ?_ this
  simp [Sp800186Second.powerSum, ite_pure_yield, ← ite_prod]

theorem Tr [NeZero m] (w : GF2 m r) : Tr (F := PolyBasis r) m w = Sp800186.Tr w := by
  refine (powerSum 1 w).trans ?_
  rw [Sp800186.Tr]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (Sp800186.conjugates w), List.foldl_map]
  simp only [one_dvd, ↓reduceIte]; rfl

theorem Hf [NeZero m] (w : GF2 m r) : Hf (F := PolyBasis r) m w = Sp800186.Hf w := by
  refine (powerSum 2 w).trans ?_
  simp only [Nat.dvd_iff_mod_eq_zero]; rfl

theorem solveQuadratic (odd : m % 2 = 1) (w : PolyBasis r) :
    solveQuadratic (F := PolyBasis r) m w odd = Sp800186.solveQuadratic (r := r) w odd := by
  have : NeZero m := ⟨by omega⟩
  exact congrArg₂ (fun (t h : GF2 m r) => if t = 1 then none else some h) (Tr w) (Hf w)

theorem factorTwos (n : ℕ) : factorTwos n = Sp800186.factorTwos n := by
  fun_induction Sp800186Second.factorTwos n <;> rw [Sp800186.factorTwos] <;> simp_all

section
variable [NeZero p]

theorem nonResidue (z : ℕ) : nonResidue p z = Sp800186.nonResidue p z := by
  fun_induction Sp800186Second.nonResidue p z <;> rw [Sp800186.nonResidue] <;> simp_all [Sp800186.legendre]

theorem tonelliShanks.while (x t c : GF p) (m : ℕ) : tonelliShanks.while x t c m = Sp800186.sqrt.while x t c m := by
  fun_induction Sp800186Second.tonelliShanks.while x t c m <;> rw [Sp800186.sqrt.while]
  · simp only [*, ↓reduceIte]
  · simp +zetaDelta only [*, ↓reduceIte]
  · simp_all

theorem tonelliShanks (n : GF p) : tonelliShanks n = Sp800186.sqrt n := by
  simp only [Sp800186Second.tonelliShanks, Sp800186.sqrt, factorTwos, nonResidue, tonelliShanks.while]

theorem sqrtRatio : @sqrtRatio3Mod4 = @Sp800186.sqrtRatio3Mod4 ∧ @sqrtRatio5Mod8 = @Sp800186.sqrtRatio5Mod8 := ⟨rfl, rfl⟩

private theorem mod_two (x : ℕ) (t : Fin 2) : x mod 2 = t ↔ x % 2 = t := by rw [Fin.ext_iff, val_mod]; omega

theorem chooseRoot (x : GF p) (x₀ : Fin 2) : chooseRoot x (x₀ = 1) = Sp800186.selectRoot x x₀ := by
  simp only [Sp800186Second.chooseRoot, Sp800186.selectRoot, mod_two]
  fin_cases x₀ <;> simp

theorem inverse (x : GF p) : inverse x = Sp800186.inverse (K := .prime p) x := rfl

theorem blindedInverse [GF.OddPrime p] (x r : GF p) (h : r ≠ 0) : blindedInverse x r = Sp800186Second.inverse x := by
  change r * (r * x)⁻¹ = x⁻¹
  rw [mul_inv, mul_inv_cancel_left₀ h]

/-! ## D Elliptic curve routines -/

/-- Natural numbers as integers. A negative coordinate is refused. -/
abbrev int (Q : ℕ × ℕ) : ℤ × ℤ := (Q.1, Q.2)

omit [NeZero p] in
theorem element? (x : ℕ) : element? p x = GF.ofNat? p x ∧ element? p (.negSucc x) = none := ⟨rfl, rfl⟩

private theorem read (K : Fq) (x : ℕ) : K.ofNat? x = none ∨ ∃ a : K, x = Fq.val a := by
  rcases h : K.ofNat? x with _ | a
  exacts [.inl rfl, .inr ⟨a, Fq.ofNat?_eq_some.1 h⟩]

omit [NeZero p] in
private theorem ofNat?_val (a : GF p) : GF.ofNat? p a.val = some a := GF.ofNat?_eq_some.2 rfl

/-- The point with these coordinates, if it is accepted. -/
def accepted {F : Type} (f : ℕ → F) (valid : Option (ℕ × ℕ) → Bool) (Q : Option (ℕ × ℕ)) : Option (F × F) :=
  (Q.filter (valid <| some ·)).map fun (x, y) => (f x, f y)

local macro "validation" Q:ident "[" ds:ident,* "]" : tactic => `(tactic| (
  rcases $Q:ident with _ | ⟨x, y⟩
  · rfl
  rcases read (.prime p) x with hx | ⟨a, rfl⟩ <;> rcases read (.prime p) y with hy | ⟨b, rfl⟩ <;>
    simp only [Fq.ofNat?, Fq.val] at * <;>
    simp [$[$ds:ident],*, accepted, (element? _).1, ofNat?_val, GF.ofNat_val, Fq.ofNat?, Option.filter, run_ite, *] <;>
    (repeat' split) <;> simp_all))

theorem partialWeierstrass (E : Curve (.prime p)) (Q) :
    partialWeierstrass E.weierstrass (Q.map int) = accepted (.ofNat p) (Sp800186.partialValidation E) Q := by
  validation Q [Sp800186Second.partialWeierstrass, Sp800186.partialValidation, Curve.OnCurve, Weierstrass.OnCurve]

theorem fullWeierstrass (D : Standards.Domain (.prime p)) (Q) :
    fullWeierstrass D.weierstrass D.n (Q.map int) = accepted (.ofNat p) (Sp800186.fullValidation D) Q := by
  have e (k P) : D.weierstrass.mul k P = D.mul k P := rfl
  have e' (x : ℕ) : Sp800186.integerToFieldElement (.prime p) x = .ofNat p x := rfl
  validation Q [Sp800186Second.partialWeierstrass, Sp800186.partialValidation, Curve.OnCurve, Weierstrass.OnCurve,
    Sp800186Second.fullWeierstrass, Sp800186.fullValidation]
  generalize D.mul _ _ = P; cases P <;> rfl

theorem partialMontgomery (M : Montgomery (GF p)) (Q) :
    partialMontgomery M (Q.map int) = accepted (.ofNat p) (Sp800186.partialValidationMontgomery M) Q := by
  validation Q [Sp800186Second.partialMontgomery, Sp800186.partialValidationMontgomery]

theorem fullMontgomery (D : Sp800186.MontgomeryDomain p) (Q) :
    fullMontgomery D.toMontgomery D.n (Q.map int) = accepted (.ofNat p) (Sp800186.fullValidationMontgomery D) Q := by
  validation Q [Sp800186Second.fullMontgomery, Sp800186.fullValidationMontgomery, Sp800186Second.partialMontgomery,
    Sp800186.partialValidationMontgomery]

theorem partialEdwards (E : Edwards (GF p)) (Q : Option (ℕ × ℕ)) :
    (Q.map int).bind (partialEdwards E) = accepted (.ofNat p) (·.any (Sp800186.partialValidationEdwards E)) Q := by
  validation Q [Sp800186Second.partialEdwards, Sp800186.partialValidationEdwards]

theorem fullEdwards (D : Sp800186.EdwardsDomain p) (hp : 1 < p) (Q : Option (ℕ × ℕ)) :
    (Q.map int).bind (fullEdwards D.toEdwards D.n) =
      accepted (.ofNat p) (·.any (Sp800186.fullValidationEdwards D)) Q := by
  have (a : GF p) : a.val = 0 ↔ a = 0 := ⟨fun h => GF.ext (by rw [h]; exact (Nat.zero_mod p).symm), by rintro rfl; exact Nat.zero_mod p⟩
  have (a : GF p) : a.val = 1 ↔ a = 1 :=
    ⟨fun h => GF.ext (by rw [h]; exact (Nat.mod_eq_of_lt hp).symm), by rintro rfl; exact Nat.mod_eq_of_lt hp⟩
  validation Q [Sp800186Second.partialEdwards, Sp800186.partialValidationEdwards, Sp800186Second.fullEdwards,
    Sp800186.fullValidationEdwards]

omit [NeZero p] in
theorem compressPrime (P : Option (GF p × GF p)) :
    compressPrime P = (Sp800186.compressPrime P).map fun (x, t) => (x, t.val) := by
  rcases P with _ | ⟨x, y⟩ <;> simp [Sp800186Second.compressPrime, Sp800186.compressPrime]; omega

theorem decompressPrime_refuses (W : Weierstrass (GF p)) (x t : ℤ) (h : Sp800186Second.element? p x = none ∨ t ≠ 0 ∧ t ≠ 1) :
    decompressPrime W (some (x, t)) = none := by
  rcases h with h | h <;> simp [Sp800186Second.decompressPrime, h]

/-- On the objects of the first text's type. -/
theorem decompressPrime (W : Weierstrass (GF p)) (C : Sp800186.Compressed (GF p)) :
    decompressPrime W (C.map fun (x, t) => (x.val, t.val)) = Sp800186.decompressPrime W C := by
  rcases C with _ | ⟨x, t⟩
  · rfl
  have (y : ℕ) : ((t.val : ℤ) = y % 2) = (t = y mod 2) := by rw [eq_iff_iff, Fin.ext_iff, val_mod]; omega
  have : (t.val : ℤ) = 1 ↔ t = 1 := by omega
  have : ¬((t.val : ℤ) ≠ 0 ∧ t ≠ 1) := by omega
  simp only [Sp800186Second.decompressPrime, Sp800186.decompressPrime, Option.map_some, (element? _).1, ofNat?_val,
    tonelliShanks, ne_eq, *] at *
  simp [*]

end

theorem PolyBasis.read : PolyBasis.read r = GF2.ofNat? r := rfl

theorem PolyBasis.constant [NeZero m] (α : PolyBasis r) : α.constant = decide (GF2.val (r := r) α mod 2 = 1) := by
  change (GF2.val (r := r) α).testBit 0 = _
  rw [Nat.testBit_zero, decide_eq_decide, Fin.ext_iff, val_mod]; omega

private theorem ofNat?_val' (a : GF2 m r) : GF2.ofNat? r a.val = some a := GF2.ofNat?_eq_some.2 rfl

private theorem integerToBinary_val (a : GF2 m r) : integerToBinary r a.val = a :=
  BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt a))

theorem partialBinary {odd} (E : Curve (.binary m r odd)) (Q) :
    partialBinary (Sp800186Second.PolyBasis.read r) (curve E.binaryWeierstrass) Q =
      accepted (integerToBinary r) (Sp800186.partialValidation E) Q := by
  refine (congrArg₂ (fun i j => @Sp800186Second.partialBinary (GF2 m r) _ _ i j _ (GF2.ofNat? r) ⟨E.a, E.b⟩ Q)
    sameMul samePow).trans ?_
  have := @integerToBinary_val m r
  rcases Q with _ | ⟨x, y⟩
  · rfl
  rcases read (.binary m r odd) x with hx | ⟨a, rfl⟩ <;> rcases read (.binary m r odd) y with hy | ⟨b, rfl⟩ <;>
    simp only [Fq.ofNat?, Fq.val] at * <;>
    simp [Sp800186Second.partialBinary, Sp800186.partialValidation, accepted, ofNat?_val', Fq.ofNat?, Option.filter,
      Curve.OnCurve, BinaryWeierstrass.OnCurve, *] <;>
    first | rfl | (split <;> simp_all <;> rfl)

theorem fullBinary [IsField r] {odd} (D : Standards.Domain (.binary m r odd)) (hb : D.b ≠ 0) (Q) :
    fullBinary (Sp800186Second.PolyBasis.read r) (curve D.binaryWeierstrass) D.n Q =
      accepted (integerToBinary r) (Sp800186.fullValidation D) Q := by
  rcases Q with _ | ⟨x, y⟩
  · rfl
  rw [Sp800186Second.fullBinary, partialBinary]
  by_cases h : Sp800186.partialValidation D.toCurve (some (x, y))
  · have on : D.binaryWeierstrass.OnCurve (some (integerToBinary r x, integerToBinary r y)) := by
      rcases read (.binary m r odd) x with hx | ⟨a, rfl⟩ <;> rcases read (.binary m r odd) y with hy | ⟨b, rfl⟩ <;>
        simp [Sp800186.partialValidation, Fq.ofNat?_val, run_ite, *] at h
      simp only [Fq.val, integerToBinary_val]
      exact h
    have : (curve D.binaryWeierstrass).mul D.n (some (integerToBinary r x, integerToBinary r y)) = D.mul D.n
      (some (Sp800186.integerToFieldElement _ x, Sp800186.integerToFieldElement _ y)) := BinaryCurve.mul _ hb on D.n
    simp [accepted, Sp800186.fullValidation, Option.filter, h, run_ite]
    exact congrArg (fun P => if P = none then some (integerToBinary r x, integerToBinary r y) else none) this
  · simp [accepted, Sp800186.fullValidation, Option.filter, h]

theorem compressBinary [NeZero m] [IsField r] (P : Option (GF2 m r × GF2 m r)) :
    compressBinary (r := r) P = (Sp800186.compressBinary P).map fun (x, t) => (x, decide (t = 1)) := by
  rcases P with _ | ⟨x, y⟩
  · rfl
  simp only [Sp800186Second.compressBinary, Sp800186.compressBinary]
  split
  · rw [if_yes (by assumption)]; rfl
  · rw [if_no (by assumption)]
    exact (congrArg (some <| Prod.mk x ·) (PolyBasis.constant _)).trans
      (congrArg (fun i : Div (GF2 m r) => some (x, decide ((i.div y x).val mod 2 = 1))) sameDiv)

theorem decompressBinary_refuses [NeZero m] (E : BinaryCurve (PolyBasis r)) (x t : ℕ) (odd)
    (h : Sp800186Second.PolyBasis.read r x = none ∨ t ≠ 0 ∧ t ≠ 1) : decompressBinary E (some (x, t)) odd = none := by
  rcases h with h | h <;> simp [Sp800186Second.decompressBinary, h]

/-- On the objects of the first text's type. -/
theorem decompressBinary [NeZero m] [IsField r] (B : BinaryWeierstrass (GF2 m r)) (C : Sp800186.Compressed (GF2 m r)) (odd) :
    decompressBinary (curve B) (C.map fun (x, t) => (x.val, t.val)) odd = Sp800186.decompressBinary B C odd := by
  rcases C with _ | ⟨x, t⟩
  · rfl
  have (α : PolyBasis r) : (t.val = α.constant.toNat) = (t = GF2.val (r := r) α mod 2) := by
    rw [PolyBasis.constant]; generalize GF2.val (r := r) α mod 2 = u; revert t u; decide
  have (x : PolyBasis r) := div_eq (curve B).b (x ^ 2)
  have : t.val = 1 ↔ t = 1 := by omega
  have : ¬(t.val ≠ 0 ∧ t ≠ 1) := by omega
  simp only [Sp800186Second.decompressBinary, Sp800186.decompressBinary, Option.map_some, PolyBasis.read, ofNat?_val',
    binarySqrt, solveQuadratic, ne_eq, mul_eq, ↓reduceIte, *] at *
  simp only [pow_eq]; rfl

/-! ## G Implementation aspects -/

theorem word : word = Sp800186.word := rfl

theorem concat (w l) : (concat w l : ℤ) = Sp800186.concat w l := by
  rw [Sp800186Second.concat, Sp800186.concat, ← Nat.cast_zero (R := ℤ)]
  generalize 0 = a
  induction l generalizing a <;> simp_all

theorem reduce : (∀ A h, reduce224 A h = Sp800186.P224.reduce ⟨A, h⟩) ∧ (∀ A h, reduce256 A h = Sp800186.P256.reduce ⟨A, h⟩) ∧
    (∀ A h, reduce384 A h = Sp800186.P384.reduce ⟨A, h⟩) ∧ (∀ A h, reduce521 A h = Sp800186.P521.reduce ⟨A, h⟩) ∧
    (∀ A h, reduce448 A h = Sp800186.Curve448.reduce ⟨A, h⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro A h <;>
    simp only [reduce224, reduce256, reduce384, reduce521, reduce448, concat] <;> rfl

namespace Koblitz

theorem τ (P : Option (GF2 m r × GF2 m r)) : Sp800186Second.Koblitz.τ (F := PolyBasis r) P = Sp800186.Koblitz.τ P := by
  refine (congrArg (fun i => @Sp800186Second.Koblitz.τ (GF2 m r) i P) samePow).trans ?_
  cases P <;> rfl

theorem μ : Sp800186Second.Koblitz.μ = Sp800186.Koblitz.μ := rfl

theorem terms (a c x₀ x₁ m) : Sp800186Second.Koblitz.terms (Sp800186Second.Koblitz.μ a) c x₀ x₁ m = Sp800186.Koblitz.sequence a x₀ x₁ c m := by
  induction m <;> simp [Sp800186Second.Koblitz.terms, Sp800186.Koblitz.sequence, μ, *] at *

theorem s : Sp800186Second.Koblitz.s = Sp800186.Koblitz.s := by funext a i m; exact congrArg Prod.fst (terms ..)
theorem V : Sp800186Second.Koblitz.V = Sp800186.Koblitz.V := by funext a m; exact congrArg Prod.fst (terms ..)
theorem Round : Sp800186Second.Koblitz.Round = Sp800186.Koblitz.Round := rfl

theorem approximate (m a C k i) : Sp800186Second.Koblitz.approximate m a C k i = Sp800186.Koblitz.approximate a m C k i := by
  simp only [Sp800186Second.Koblitz.approximate, s, V]; rfl

theorem reduce (m a C k) : Sp800186Second.Koblitz.reduce m a C k = Sp800186.Koblitz.reduce a m C k := by
  simp only [Sp800186Second.Koblitz.reduce, approximate, s]; rfl

theorem curve (a : Fin 2) : Sp800186Second.Koblitz.curve a = Agree.curve (Sp800186.Koblitz.curve (r := r) a) := by
  fin_cases a <;> rfl

theorem «while» [IsField r] (a : Fin 2) (r₀ r₁) (Q P : Option (GF2 m r × GF2 m r))
    (hQ : (Sp800186.Koblitz.curve a).OnCurve Q) (hP : (Sp800186.Koblitz.curve a).OnCurve P) :
    Sp800186Second.Koblitz.while (F := PolyBasis r) a r₀ r₁ Q P = Sp800186.Koblitz.mul.while a r₀ r₁ Q P := by
  set E := Sp800186.Koblitz.curve (r := r) a with hE
  have add {P Q} := onCurve_add (B := E) one_ne_zero (P := P) (Q := Q)
  have frob {P} (h : E.OnCurve P) : E.OnCurve (Sp800186.Koblitz.τ P) := by
    rcases P with _ | ⟨x, y⟩
    · trivial
    have : E.a ^ 2 = E.a ∧ E.b = 1 := by fin_cases a <;> simp [hE, Sp800186.Koblitz.curve]
    simp only [BinaryWeierstrass.OnCurve, Sp800186.Koblitz.τ] at *
    have := congrArg (· ^ 2) h
    grind
  have neg {P} (h : E.OnCurve P) : E.OnCurve (BinaryWeierstrass.neg P) := by
    rcases P with _ | ⟨x, y⟩
    · trivial
    simp only [BinaryWeierstrass.OnCurve, BinaryWeierstrass.neg] at *; grind
  fun_induction Sp800186.Koblitz.mul.while a r₀ r₁ Q P with
  | case1 r₀ r₁ Q P h u r Q₁ Q₂ ih =>
    have h₁ : E.OnCurve Q₁ := by unfold Q₁; split; exacts [add hQ hP, hQ]
    have h₂ : E.OnCurve Q₂ := by unfold Q₂; split; exacts [add h₁ (neg hP), h₁]
    rw [← ih h₂ (frob hP)]
    refine (Sp800186Second.Koblitz.while.eq_1 ..).trans ((dif_yes h ..).trans ?_)
    split
    · rename_i odd
      have e₁ := BinaryCurve.add E hQ hP
      have e₂ := BinaryCurve.add E h₁ (neg hP)
      simp only [Q₂, Q₁, r, u, odd, ↓reduceIte, dite_eq_ite] at e₂ ⊢
      rw [← τ, ← e₂, ← e₁, curve]; rfl
    · rename_i even
      simp only [Q₂, Q₁, r, u, even, dite_false, sub_zero, ← τ]; rfl
  | case2 r₀ r₁ Q P h => exact (Sp800186Second.Koblitz.while.eq_1 ..).trans (dif_no h ..)

theorem mul [IsField r] (a : Fin 2) (C k) (P : Option (GF2 m r × GF2 m r)) (hP : (Sp800186.Koblitz.curve a).OnCurve P) (h) :
    Sp800186Second.Koblitz.mul (F := PolyBasis r) m a C k P h = Sp800186.Koblitz.mul a C k P h := by
  simp only [Sp800186Second.Koblitz.mul, reduce]; exact «while» a _ _ none P trivial hP

end Koblitz

namespace NormalBasis
variable [NeZero m] (B : Sp800186.NormalBasis m)

theorem sequence : (basis B).sequence = B.F := rfl

omit [NeZero m] in
theorem formula (F u v) : (basis B).formula F u v = B.formula F u v := by
  simp [Sp800186Second.NormalBasis.formula, Sp800186.NormalBasis.formula]; rfl

theorem LeftShift : @Sp800186Second.NormalBasis.LeftShift = @Sp800186.NormalBasis.LeftShift := rfl
theorem square : @Sp800186Second.NormalBasis.square = @Sp800186.NormalBasis.square := rfl
omit [NeZero m] in
theorem add (a b : (basis B).Element) : a + b = Sp800186.NormalBasis.add a b := rfl

theorem multiply (a b) : (basis B).multiply a b = B.mul a b := by
  simp only [Sp800186Second.NormalBasis.multiply, formula]; rfl

omit [NeZero m] in
private theorem formula_comm (F u v) : B.formula F u v = B.formula F v u := by
  have e : (between 1 (B.p - 2)).reverse = (between 1 (B.p - 2)).map fun k => ⟨B.p - 1 - k, by have := k.2; omega⟩ :=
    List.ext_getElem (by simp) fun i h _ => Subtype.ext (by
      have : i < B.p - 2 := by simpa [between] using h
      simp only [between, List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange, Fin.val_cast]; omega)
  have : RightCommutative fun (c : Bool) (k : {i // 1 ≤ i ∧ i ≤ B.p - 2}) =>
      c ^^ (u[F[k.val + 1]'(by have := k.2; omega)] && v[F[B.p - k.val]'(by have := k.2; omega)]) :=
    ⟨fun _ _ _ => Bool.xor_right_comm ..⟩
  refine ((List.reverse_perm _).foldl_eq _).symm.trans ?_
  rw [e, List.foldl_map]
  refine congrArg (List.foldl · _ _) (funext₂ fun c k => ?_)
  have := k.2
  simp only [show B.p - 1 - k + 1 = B.p - k by omega, show B.p - (B.p - 1 - k) = k + 1 by omega]
  rw [Bool.and_comm]

private theorem mul_comm (a b) : B.mul a b = B.mul b a := by
  have e (a b) : B.mul a b = ((List.finRange m).foldl (fun s k => (s.1.set k (B.formula B.F s.2.1 s.2.2),
      Sp800186.NormalBasis.LeftShift s.2.1, Sp800186.NormalBasis.LeftShift s.2.2)) (zeros m, a, b)).1 := by
    simp [Sp800186.NormalBasis.mul]
  rw [e, e]
  generalize zeros m = c
  induction List.finRange m generalizing a b c with
  | nil => rfl
  | cons k l ih => rw [List.foldl_cons, List.foldl_cons, formula_comm B _ a b]; exact ih ..

end NormalBasis

theorem rowTimes (x : Vector Bool m) (M) : rowTimes x M = Sp800186.times x M := by
  simp [Sp800186Second.rowTimes, Sp800186.times, ite_pure_yield]

theorem rows : (Γ233 = Sp800186.F233.secondToLastRow ∧ Γ283 = Sp800186.F283.secondToLastRow ∧
      Γ409 = Sp800186.F409.secondToLastRow ∧ Γ571 = Sp800186.F571.secondToLastRow) ∧
    (Δ233 = Sp800186.F233.topRow ∧ Δ283 = Sp800186.F283.topRow ∧ Δ409 = Sp800186.F409.topRow ∧
      Δ571 = Sp800186.F571.topRow) := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem fill {α β : Type} (g : α → β) (f : α → α) (l : List (Fin m)) (nodup : l.Nodup) (v : Vector β m) (s : α) :
    let w := (l.foldl (fun (a : Vector β m × α) (i : Fin m) => (a.1.set i (g a.2), f a.2)) (v, s)).1
    (∀ j ∉ l, w[j] = v[j]) ∧ ∀ t (h : t < l.length), w[l[t]] = g (f^[t] s) := by
  induction l generalizing v s with
  | nil => simp
  | cons i l ih =>
    obtain ⟨out, ins⟩ := ih nodup.of_cons (v.set i (g s)) (f s)
    refine ⟨fun j hj => (out j (List.not_mem_of_not_mem_cons hj)).trans ?_, fun t h => ?_⟩
    · exact Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne (List.ne_of_not_mem_cons hj).symm)
    · rcases t with _ | t
      exacts [(out i nodup.notMem).trans (by simp), ins t (by simpa using h)]

private theorem getElem_iterates {α : Type} (f : α → α) (x : α) (n i : ℕ) (h : i < n) :
    (Sp800186.iterates f x n)[i] = f^[i] x := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih => rcases i with _ | i <;> simp [Sp800186.iterates, ih]

theorem Γ [NeZero m] (B : Sp800186.NormalBasis m) (β : (basis B).Element) : Γ β = Sp800186.Γ B β := by
  ext1 i hi
  have := (fill id (· * β) _ (List.nodup_reverse.2 (List.nodup_finRange m)) (.replicate m (zeros m)) 1).2 (m - 1 - i)
    (by simp; omega)
  have e : (· * β) = B.mul β := funext fun a => (NormalBasis.multiply B a β).trans (NormalBasis.mul_comm B a β)
  refine Eq.trans ?_ ((Vector.getElem_reverse _).trans (getElem_iterates ..)).symm
  rw [← e]
  simp [Sp800186Second.Γ, show m - 1 - (m - 1 - i) = i by omega] at this ⊢; exact this

theorem Δ (β : GF2 m r) : Δ (r := r) β = Sp800186.Δ β := by
  ext1 i hi
  have := (fill (PolyBasis.bits (r := r)) (· ^ 2) _ (List.nodup_finRange m) (.replicate m (zeros m)) β).2 i (by simpa)
  have e : (fun a : PolyBasis r => a ^ 2) = fun a : GF2 m r => a ^ 2 :=
    congrArg (fun (i : Pow (BitVec m) ℕ) a => i.pow a 2) samePow
  refine Eq.trans ?_ ((Vector.getElem_map ..).trans (congrArg _ (getElem_iterates ..))).symm
  rw [← e]
  simp [Sp800186Second.Δ] at this ⊢; exact this

theorem polynomialToNormal [NeZero m] (B : Sp800186.NormalBasis m) (β : (basis B).Element) (α : GF2 m r) :
    polynomialToNormal (r := r) β α = Sp800186.polynomialToNormal (Sp800186.Γ B β) α := by
  exact (rowTimes ..).trans (congrArg _ (Γ B β))

theorem normalToPolynomial (B : NormalBasis m) (β : GF2 m r) (n : B.Element) :
    normalToPolynomial (r := r) β n = Sp800186.normalToPolynomial r (Sp800186.Δ β) n := by
  exact congrArg Sp800186Second.PolyBasis.ofBits ((rowTimes ..).trans (congrArg _ (Δ β)))

end Standards.Sp800186Second.Agree
