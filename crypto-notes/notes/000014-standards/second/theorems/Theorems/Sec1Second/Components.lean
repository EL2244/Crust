import Theorems.BinaryField.Polynomials
import Theorems.Sec1Second.Foundations

/-! Section 3 of the second text of SEC 1 agrees with the first text. -/
namespace Standards.Sec1Second.Agree
open Sp800186Second (PolyBasis)
open Sp800186Second.Agree (mul_eq pow_eq loops run_ite)
variable {K : Fq}

/-! ## Hash functions -/

/-- The first text takes a hash function whose limit is `hashmaxlen`. -/
abbrev lower (H : Hash) (h : H.B + H.L < hashmaxlen H := by decide) : Hash :=
  ⟨H.B, H.L, hashmaxlen H, fun M hM => H M (by unfold hashmaxlen at hM; omega), ⟨H.sizes.1, H.sizes.2.1, h⟩⟩

theorem hash (H : Hash) (h M) : hash H M = Sec1.hash (lower H h) M := rfl

private theorem bits {n} (M : Vector Byte n) : (Sec1.octetsToBits M).toList = bitsOfBytesMsb M := by
  refine List.ext_getElem (by simp) fun i _ h => ?_
  rw [getElem_bitsOfBytesMsb]
  simp [Sec1.octetsToBits]

private theorem octets {n} (X : Vector Bool (8 * n)) :
    (Sec1Second.bitsToOctets X).cast (ceilDiv_eight n) = bytesOfBitsMsb X := by
  ext1 i hi
  simp only [Sec1Second.bitsToOctets, bytesOfBitsMsb, Vector.getElem_cast, Vector.getElem_ofFn, octet, ceilDiv_eight]
  congr 4; funext j
  rw [dif_yes (by omega)]; congr 1; omega

private theorem hashFunction (B L max f s s' h) : Sec1.hashFunction B L (max - 1) (fun M h => f M (by omega)) s =
    lower (.ofBitsMsb B L max f s') h := by
  have (M : Bytes) : (Sec1.octetsToBits (Sec1.whole M)).toList = bitsOfBytesMsb M := by simp [bits]
  refine congrArg (Hash.mk B L (max - 1) · s) (funext₂ fun M h => ?_)
  simp only [← bitsToOctets, this]; exact octets _

theorem supportedHashes : Sec1.SHA1 = lower Fips180.SHA1.bytes ∧ Sec1.SHA224 = lower Fips180.SHA224.bytes ∧
    Sec1.SHA256 = lower Fips180.SHA256.bytes ∧ Sec1.SHA384 = lower Fips180.SHA384.bytes ∧
    Sec1.SHA512 = lower Fips180.SHA512.bytes :=
  ⟨by with_reducible exact hashFunction 64 20 (2 ^ 61) @Fips180.SHA1 (by decide) (by decide) (by decide),
    by with_reducible exact hashFunction 64 28 (2 ^ 61) @Fips180.SHA224 (by decide) (by decide) (by decide),
    by with_reducible exact hashFunction 64 32 (2 ^ 61) @Fips180.SHA256 (by decide) (by decide) (by decide),
    by with_reducible exact hashFunction 128 48 (2 ^ 125) @Fips180.SHA384 (by decide) (by decide) (by decide),
    by with_reducible exact hashFunction 128 64 (2 ^ 125) @Fips180.SHA512 (by decide) (by decide) (by decide)⟩

/-! ## Domain parameters -/

/-- The domain parameters with the same components. -/
abbrev domain (T : Standards.Domain K) : Domain := { K := field K, E := curve T.toCurve, G := affine T.G, n := T.n, h := T.h }

theorem primeSize (t : Sec1.Level) : primeSize t t.2 = Sec1.primeSize t := by revert t; decide
theorem largeFactor : largeFactor = Sec1.largeFactor := by
  funext p n k r; simp [Sec1Second.largeFactor, Sec1.largeFactor, Bool.and_assoc]
theorem hasseCofactor (q n) [NeZero n] : hasseCofactor q n = Sec1.cofactor q n := rfl
theorem binarySize (t : Sec1.Level) (m) : binarySize t m t.2 = Sec1.binarySize t m := by
  obtain ⟨t, h⟩ := t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Sec1Second.binarySize, Sec1.binarySize, Field.binarySizes]

private theorem pow_eq_one {n : ℕ} [NeZero n] (q k : ℕ) (h : n ≠ 1) : GF.ofNat n q ^ k = 1 ↔ q ^ k % n = 1 := by
  have := NeZero.ne n
  rw [← Nat.mod_eq_of_lt (show 1 < n by omega)]
  exact ⟨fun e => by have := congrArg GF.val e; rwa [GF.val_pow, GF.val_ofNat, ← Nat.pow_mod] at this,
    fun e => GF.ext (by rwa [GF.val_pow, GF.val_ofNat, ← Nat.pow_mod])⟩

private theorem run_guard {c : Prop} {_ : Decidable c} {x : Id Bool} :
    ((if c then pure false else x : Id Bool).run = true) = (¬c ∧ x.run = true) := by split <;> simp [*]

private theorem run_check {c : Prop} {_ : Decidable c} {x : c → Id Bool} :
    ((if h : c then x h else pure false : Id Bool).run = true) = ∃ h, (x h).run = true := by split <;> simp [*]

private theorem map_none {α β : Type} (f : α → β) (x : Option α) : (x.map f = none) = (x = none) := by simp

section
variable (prime : ℕ → Bool) (one : prime 1 = false) (t : Sec1.Level)
include one

theorem generatedPrime {p} [NeZero p] (T : Standards.Domain (.prime p)) (card r₁ r₂) :
    generatedPrime prime t p T.a T.b T.G T.n T.h card r₁ r₂ t.2 = Sec1.generatedPrime prime t T card r₁ r₂ := by
  by_cases e : T.n = 1
  · simp [Sec1Second.generatedPrime, Sec1.generatedPrime, Domain.orders, e, one]
  have e₁ : Curve.equation (K := .prime p inferInstance) ⟨T.a, T.b⟩ T.G = decide (T.OnCurve T.G) := equation T.toCurve T.G
  have e₂ : Curve.mul (K := .prime p inferInstance) ⟨T.a, T.b⟩ T.n (some T.G) = T.mul T.n T.G := rfl
  rw [Bool.eq_iff_iff]
  simp only [Sec1Second.generatedPrime, Sec1.generatedPrime, Domain.orders, e₁, e₂, primeSize, largeFactor, ceilLog2,
    ne_eq, pow_eq_one _ _ e]
  simp [and_assoc, @eq_comm _ card]
  intros; rfl

theorem validatePrime (p a b x y n h : ℕ) [NeZero p] [NeZero n] :
    validatePrime prime t p a b x y n h t.2 = Sec1.validatePrime prime t p a b x y n h := by
  have e₂ (a b x y : GF p) : Curve.mul (K := .prime p inferInstance) ⟨a, b⟩ n (some (x, y)) =
    Standards.Curve.mul (K := .prime p) ⟨a, b⟩ n (some (x, y)) := rfl
  simp only [Sec1Second.validatePrime, Sec1.validatePrime, primeSize, ceilLog2, (Sp800186Second.Agree.element? _).1]
  by_cases h₁ : prime p ∧ p % 2 = 1 ∧ Sec1.clog2 p = Sec1.primeSize t
  · rw [dif_yes ⟨h₁.2.1, h₁.1, h₁.2.2⟩, if_no (not_not.2 h₁)]
    cases GF.ofNat? p a <;> cases GF.ofNat? p b <;> cases GF.ofNat? p x <;> cases GF.ofNat? p y <;> try rfl
    by_cases e : n = 1
    · subst e; simp [one]
    rw [Bool.eq_iff_iff]
    simp only [run_guard, run_check]
    simp only [e₂, hasseCofactor, ne_eq, pow_eq_one _ _ e, NeZero.ne n]
    simp; tauto
  · rw [dif_no (by tauto), if_yes h₁]

set_option exponentiation.threshold 600 in
omit one in
private theorem listed {m f : ℕ} (h : (m, f) ∈ Sec1.table1) : Sp800186Second.Agree.IsField (.ofNat m f) := by
  have e {m} {r r' : BitVec m} [i : Fact (Irreducible (modulus r'))] (h : r = r' ∧ m % 2 = 1 ∧ 1 < m) :
      Sp800186Second.Agree.IsField r := ⟨h.1 ▸ i.out, h.2.1, h.2.2⟩
  simp only [Sec1.table1, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [e (i := irreducible163) (by decide +kernel), e (i := irreducible233) (by decide +kernel),
    e (i := irreducible239) (by decide +kernel), e (i := irreducible239') (by decide +kernel),
    e (i := irreducible283) (by decide +kernel), e (i := irreducible409) (by decide +kernel),
    e (i := irreducible571) (by decide +kernel)]

theorem generatedBinary {m r odd} [NeZero m] (T : Standards.Domain (.binary m r odd)) (card r₁ r₂) :
    generatedBinary prime t m r odd T.a T.b T.G T.n T.h card r₁ r₂ t.2 = Sec1.generatedBinary prime t T card r₁ r₂ := by
  by_cases e : T.n = 1
  · simp [Sec1Second.generatedBinary, Sec1.generatedBinary, Domain.orders, e, one]
  have e₁ : Curve.equation (K := .binary m inferInstance r odd) ⟨T.a, T.b⟩ T.G = decide (T.OnCurve T.G) :=
    equation T.toCurve T.G
  have e₂ (h : (m, 2 ^ m + r.toNat) ∈ Sec1.table1) (hG : T.OnCurve T.G) (hb : T.b ≠ 0) :
      Curve.mul (K := .binary m inferInstance r odd) ⟨T.a, T.b⟩ T.n (some T.G) = none ↔ T.mul T.n T.G = none := by
    have := listed h
    rw [show BitVec.ofNat m (2 ^ m + r.toNat) = r from BitVec.eq_of_toNat_eq (by simp)] at this
    exact iff_of_eq ((congrArg (· = none) (mul (E := T.toCurve) (P := some T.G) ⟨hb, hG⟩ T.n)).trans (map_none ..))
  have two (k) := pow_eq_one (n := T.n) 2 k e
  rw [Bool.eq_iff_iff]
  simp only [Sec1Second.generatedBinary, Sec1.generatedBinary, Domain.orders, e₁, binarySize, largeFactor,
    ne_eq, reductionPolynomials, show (2 : GF T.n) = .ofNat _ 2 from rfl, two]
  simp [and_assoc, @eq_comm _ card]
  exact fun _ h hG _ => ⟨fun c => ⟨(e₂ h hG c.2.2.1).1 c.1, c.2⟩, fun c => ⟨(e₂ h hG c.2.2.1).2 c.1, c.2⟩⟩

theorem validateBinary (m f a b x y n h : ℕ) [NeZero n] :
    validateBinary prime t m f a b x y n h t.2 = Sec1.validateBinary prime t m f a b x y n h := by
  simp only [Sec1Second.validateBinary, Sec1.validateBinary, binarySize, reductionPolynomials]
  by_cases h₁ : Sec1.binarySize t m ∧ (m, f) ∈ Sec1.table1
  · have := listed h₁.2
    rw [dif_yes ⟨h₁.1, this.odd⟩, if_no (not_not.2 h₁.2), dif_yes h₁]
    simp only [Fq.ofNat?, Sp800186Second.Agree.PolyBasis.read]
    cases GF2.ofNat? _ a <;> cases GF2.ofNat? _ b <;> cases GF2.ofNat? _ x <;> cases GF2.ofNat? _ y <;> try rfl
    rename_i a b x y
    by_cases e : n = 1
    · subst e; simp [one]
    have e₁ := Sp800186Second.Agree.BinaryCurve.OnCurve ⟨a, b⟩ (some (x, y))
    have e₂ (hb hG) := iff_of_eq ((congrArg (· = none)
      (mul (K := .binary m _ this.odd) (E := ⟨a, b⟩) (P := some (x, y)) ⟨hb, hG⟩ n)).trans (map_none ..))
    rw [Bool.eq_iff_iff]
    simp only [run_guard, run_check, hasseCofactor, ne_eq, show (2 : GF n) = .ofNat _ 2 from rfl, pow_eq_one _ _ e,
      NeZero.ne n, Id.run_pure, decide_eq_true_eq, not_not, not_or, List.any_eq_true, not_exists, not_and, and_true,
      not_false_eq_true, true_and, exists_prop]
    exact ⟨fun ⟨hb, hG, p, c, hm, z⟩ => ⟨hb, e₁.1 hG, p, by tauto, (e₂ hb (e₁.1 hG)).1 hm, z⟩,
      fun ⟨hb, hG, p, c, hm, z⟩ => ⟨hb, e₁.2 hG, p, by tauto, (e₂ hb hG).2 hm, z⟩⟩
  · rw [dif_no h₁]
    split
    · rw [if_yes (by tauto)]
    · rfl

end

private theorem sum {α β : Type} (l : List α) (f : α → Option β) (g : α → β → ℕ) (c : ℕ) :
    forIn l c (fun j sum => (f j).bind fun x => some (.yield (sum + g j x))) =
      (l.mapM fun j => (f j).bind fun x => some (g j x)).map (c + ·.sum) := by
  induction l generalizing c with
  | nil => rfl
  | cons j l ih => cases h : f j <;> simp [h, ih, add_assoc]; cases List.mapM (m := Option) _ l <;> rfl

theorem curveSelection (K : Fq) (H : Hash) (h) (S : Bytes) (a : K) :
    curveSelection (field K) H (whole S) (el a) = (Sec1.selectCurve S K (lower H h) a).map el := by
  obtain ⟨F, e, hF⟩ : ∃ F : (field K).Element → Option (field K).Element,
      Sec1Second.curveSelection (field K) H (whole S) (el a) = (seedElement (field K) H (whole S)).bind F ∧
      ∀ r, F (el r) = (Sec1.coefficient a r).map el := by
    cases K <;> refine ⟨_, rfl, fun r => .trans ?_ Option.map_id_apply.symm⟩
    · simp only [Sec1.coefficient, Sp800186Second.Agree.tonelliShanks, el]
      by_cases a = 0 <;> by_cases r = 0 <;> by_cases 4 * r + 27 = 0 <;> simp [*] <;> (try split) <;> rfl
    · rfl
  have sums (s t : ℕ) : ((between 0 s).mapM fun j => (Sec1.hash (lower H h) (Sec1.integerToOctets
        ((Sec1.octetsToInteger S + j.val) mod 2 ^ (8 * S.length)) S.length (Fin.isLt _))).bind fun x =>
        some (Sec1.octetsToInteger x * 2 ^ (t * (s - j.val)) : ℤ)) =
      ((List.finRange (s + 1)).mapM fun j => (Sec1.hash (lower H h) (Sec1.integerToOctets
        ((Sec1.octetsToInteger S + j.val : ℕ) mod 2 ^ (8 * S.length)) S.length (Fin.isLt _))).bind fun x =>
        some (Sec1.octetsToInteger x * 2 ^ (t * (s - j.val)))).map (·.map (↑)) := by
    simp only [between, List.mapM_map, Function.comp_def, Nat.zero_add, Nat.sub_zero, Nat.cast_add]
    induction List.finRange (s + 1) with
    | nil => rfl
    | cons j l ih => simp only [List.mapM_cons, ih]; cases Sec1.hash _ _; rfl; cases List.mapM (m := Option) _ l <;> simp
  rw [e]
  simp only [seedElement, Option.bind_eq_bind, Option.pure_def, sum]
  simp only [Sec1.selectCurve, Option.bind_eq_bind, Option.pure_def, sums, hash H h, integerToOctets,
    octetsToInteger, ceilLog2, toList_first, List.take_length]
  generalize_proofs
  generalize hq : (field K).q = q' at *
  obtain rfl : q' = K.q := hq ▸ q K
  cases List.mapM (m := Option) _ _
  · rfl
  simp only [Option.map_some, Option.bind_some, zero_add, ← Nat.cast_list_sum]
  have same (x hx) : Sec1Second.octetsToElement _ (Sec1.integerToOctets x (field K).mlen hx) =
      (Sec1.octetsToElement K (Sec1.integerToOctets x _ (mlen K ▸ hx))).map el := octetsToElement (by cases K <;> rfl)
  rw [same]
  cases Sec1.octetsToElement K _
  exacts [rfl, hF _]

private theorem read (K : Fq) (x : ℕ) : K.ofNat? x = none ∨
    ∃ a : K, K.ofNat? x = some a ∧ Sp800186.integerToFieldElement K x = a := by
  rcases h : K.ofNat? x with _ | a
  · exact .inl rfl
  obtain rfl := Fq.ofNat?_eq_some.1 h
  refine .inr ⟨a, rfl, Fq.val_injective ?_⟩
  cases K <;> exact Nat.mod_eq_of_lt (Fq.val_lt a)

variable [Proper K] {E : Standards.Curve K}

theorem pointSelection (hE : On E none) (H : Hash) (hH) (S : Bytes) (h : ℕ) :
    pointSelection H S (curve E) h = (Sec1.selectPoint S (lower H hH) E h).map (·.map point) := by
  refine Option.map_id_apply.symm.trans (loops _ _ (pointSelection.from.partial_correctness _ _ _ _ _ _)
    (Sec1.selectPoint.partial_correctness _ _ _ _) (fun i => by rw [pointSelection.from])
    (fun i => by rw [Sec1.selectPoint]) (fun i => ?_) 1)
  simp only [hash H hH, integerToOctets, q, octetsToInteger, (integerToElement _).1]
  cases Sec1.hash _ _
  · simp
  dsimp only
  rename_i v
  obtain ⟨e, he⟩ : ∃ e, Sec1.octetsToInteger v.toList = e := ⟨_, rfl⟩
  simp only [he]
  have := Nat.pos_of_neZero K.q
  have lt : e % (2 * K.q) / K.q < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm K.q]; exact Nat.mod_lt e (by omega))
  have z : decide (e % (2 * K.q) / K.q = 1) = decide ((⟨_, lt⟩ : Fin 2) = 1) := by simp [Fin.ext_iff]
  rcases read K (e % (2 * K.q) % K.q) with hx | ⟨x, hx, ex⟩
  · exact absurd (Fq.ofNat?_eq_none.1 hx) (Nat.mod_lt _ this).not_ge
  simp only [hx, ex, Option.map_some, z, recoverY]
  cases hy : Sec1.recoverY E x _
  · simp
  · refine .inr ⟨_, _, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    exact congrArg some (mul (hE.recoverY hy) h)

/-! ## Keys and primitives -/

section
variable (T : Standards.Domain K) (hG : On T.toCurve (some T.G))

include hG in
theorem keyPair (d : Secret T.n) :
    (domain T).keyPair d = ((Sec1.generateKeyPair T d).d, point (Sec1.generateKeyPair T d).Q) :=
  congrArg (d, ·) (mul hG d)

/-- The point with these coordinates, if it is accepted. -/
def accepted (valid : Option (ℕ × ℕ) → Bool) (Q : Option (ℕ × ℕ)) : (field K).Point :=
  point (Sp800186Second.Agree.accepted (Sp800186.integerToFieldElement K) valid Q)

omit [Proper K] in
theorem partialValidation (Q) : (domain T).partialValidation (Q.map Sp800186Second.Agree.int) =
    accepted (Sec1.partiallyValidatePublicKey T) Q := by
  rcases Q with _ | ⟨x, y⟩
  · rfl
  have e x y := equation T.toCurve (x, y)
  rcases read K x with hx | ⟨a, hx, ea⟩ <;> rcases read K y with hy | ⟨b, hy, eb⟩ <;>
    simp [Domain.partialValidation, Sec1.partiallyValidatePublicKey, accepted, Sp800186Second.Agree.accepted,
      (integerToElement _).1, Option.filter, *]

include hG in
theorem validation (Q) : (domain T).validation (Q.map Sp800186Second.Agree.int) =
    accepted (Sec1.validatePublicKey T) Q := by
  rcases Q with _ | ⟨x, y⟩
  · rfl
  have e x y := equation T.toCurve (x, y)
  rcases read K x with hx | ⟨a, hx, ea⟩ <;> rcases read K y with hy | ⟨b, hy, eb⟩ <;>
    simp [Domain.validation, Sec1.validatePublicKey, accepted, Sp800186Second.Agree.accepted,
      (integerToElement _).1, Option.filter, *]
  by_cases h : T.OnCurve (some (a, b)); swap
  · simp [h]
  have : On T.toCurve (some (a, b)) := by cases K; exacts [trivial, ⟨hG.1, h⟩]
  simp only [h, ↓reduceIte, true_and, show (curve T.toCurve).mul T.n (some (el a, el b)) = _ from mul this T.n, map_none]

variable {T}

theorem primitive (c : Bool) (d : Secret T.n) {Q} (hQ : On T.toCurve (some Q)) :
    (domain T).primitive c d (affine Q) = (Sec1.chosenDH T c d Q).map el := by
  have e k : (curve T.toCurve).mul k (some (affine Q)) = _ := mul hQ k
  cases c <;> simp only [Domain.primitive, Sec1.chosenDH, Domain.diffieHellman, Domain.cofactorDiffieHellman, Sec1.DH,
    Sec1.cofactorDH, e, Bool.false_eq_true, ↓reduceIte] <;> cases T.mul _ _ <;> rfl

theorem diffieHellman (d : Secret T.n) {Q} (hQ : On T.toCurve (some Q)) :
    (domain T).diffieHellman d (affine Q) = (Sec1.DH T d Q).map el ∧
    (domain T).cofactorDiffieHellman d (affine Q) = (Sec1.cofactorDH T d Q).map el :=
  ⟨primitive false d hQ, primitive true d hQ⟩

omit [Proper K] in
theorem associate (Q) : (domain T).associate (affine Q) = Sec1.bar T Q := by
  simp only [Domain.associate, Sec1.bar, elementToInteger, ceilLog2]

theorem MQV (d₁ d₂ : Secret T.n) (Q₁ Q₂) {V₁ V₂} (h₁ : On T.toCurve (some V₁)) (h₂ : On T.toCurve (some V₂)) :
    (domain T).MQV d₁ d₂ (affine Q₂) (affine V₁) (affine V₂) =
      (Sec1.MQV T ⟨d₁, Q₁⟩ ⟨d₂, some Q₂⟩ V₁ V₂).map el := by
  have e k l : (curve T.toCurve).mul k ((curve T.toCurve).add (some (affine V₂)) ((curve T.toCurve).mul l (some (affine V₁)))) =
      point (T.mul k (T.add V₂ (T.mul l V₁))) := by
    rw [← mul (h₂.add (h₁.mul l)), ← add h₂ (h₁.mul l), ← mul h₁]; rfl
  have (x : ℕ) : ((x : ℤ) mod T.n).val = x % T.n := rfl
  simp only [Domain.MQV, Sec1.MQV, associate, e, Option.bind_eq_bind, Option.bind_some, ← Nat.cast_mul, ← Nat.cast_add, this]
  cases T.mul _ _ <;> rfl

end

/-! ## Symmetric schemes -/

omit [Proper K]

theorem X963KDF (H : Hash) (h) : X963KDF H = Sec1.ANSI_X9_63_KDF (lower H h) := by
  funext Z n I
  simp only [Sec1Second.X963KDF, Sec1.ANSI_X9_63_KDF]
  by_cases h₁ : Z.length + I.length + 4 < hashmaxlen H; swap
  · simp [h₁]
  by_cases h₂ : n < H.L * (2 ^ 32 - 1); swap
  · rw [dif_yes h₁, dif_no h₂, if_no (not_not.2 h₁), if_yes h₂]; rfl
  rw [dif_yes h₁, dif_yes h₂, if_no (not_not.2 h₁), if_no (not_not.2 h₂)]
  have lt (C : Vector Byte 4) : (Z ++ C.toList ++ I).length < hashmaxlen H := by simp; omega
  have e (C : Vector Byte 4) : Sec1Second.hash H (Z ++ C.toList ++ I) = pure ((lower H h).hash _ (lt C)) := dif_yes (lt C) ..
  simp only [e, Vector.mapM_pure, Vector.map_ofFn, pure_bind]
  refine congrArg (fun K : Vector (Vector Byte H.L) _ => some (first n K.flatten.toList (by simpa using le_ceilDiv_mul ..)))
    (congrArg Vector.ofFn (funext fun i => ?_))
  have : NeZero H.L := ⟨H.sizes.1.ne'⟩
  have : ceilDiv n H.L ≤ 2 ^ 32 - 1 := ceilDiv_le (Nat.mul_comm .. ▸ h₂.le)
  have : 1#32 + .ofNat 32 i = .ofNatLT (i + 1) (by omega) := BitVec.eq_of_toNat_eq (by simp; omega)
  simp only [Function.comp, this]; rfl

abbrev mac (S : Sec1.MAC) : MAC := ⟨S.mackeylen, S.maclen, S.mac⟩
abbrev enc (S : Sec1.ENC) : ENC := ⟨S.isXOR, S.enckeylen, S.enc, S.dec⟩
abbrev wrap (S : Sec1.WRAP) : WRAP := ⟨S.wrapkeylen, S.wrapBits, S.unwrapBits⟩

theorem HMAC : [HMAC_SHA_1_160, HMAC_SHA_1_80, HMAC_SHA_224_112, HMAC_SHA_224_224, HMAC_SHA_256_128, HMAC_SHA_256_256,
      HMAC_SHA_384_192, HMAC_SHA_384_384, HMAC_SHA_512_256, HMAC_SHA_512_512] =
    [Sec1.HMAC_SHA_1_160, Sec1.HMAC_SHA_1_80, Sec1.HMAC_SHA_224_112, Sec1.HMAC_SHA_224_224, Sec1.HMAC_SHA_256_128,
      Sec1.HMAC_SHA_256_256, Sec1.HMAC_SHA_384_192, Sec1.HMAC_SHA_384_384, Sec1.HMAC_SHA_512_256,
      Sec1.HMAC_SHA_512_512].map mac := rfl

section
variable (Nk : ℕ) {Nr : ℕ} [Fips197.Combination Nk Nr]

theorem AES : AES Nk = Sec1.AES Nk ∧ AES_1 Nk = Sec1.AES_1 Nk :=
  ⟨funext fun K => congrArg Rfc3394.AES (octets K), funext fun K => congrArg Rfc3394.AES_1 (octets K)⟩

theorem CMAC : CMAC Nk = mac (Sec1.CMAC_AES Nk) := by rw [Sec1Second.CMAC, (AES Nk).1]

private theorem onBlocks (f : {n : ℕ} → Vector (Vector Bool 128) n → 1 ≤ n → Vector (Vector Bool 128) n) (X) :
    onBlocks 128 X (fun n P => if h : 1 ≤ n then some (f P h).flatten.toList else none) = Sec1.onBlocks f X := by
  unfold Sec1Second.onBlocks Sec1.onBlocks
  by_cases h : X.length = X.length / 128 * 128
  · rw [dif_yes h]; dsimp only; split
    · rw [dif_yes (And.intro (by assumption) h)]
    · rw [dif_no (by tauto)]
  · rw [dif_no h, dif_no (by tauto)]

theorem CBC : CBC Nk = enc (Sec1.AES_CBC Nk) := by
  rw [Sec1Second.CBC, (AES Nk).1, (AES Nk).2]
  congr 1 <;> funext _ K M <;> exact onBlocks ..

theorem CTR : CTR Nk = enc (Sec1.AES_CTR Nk) := by rw [Sec1Second.CTR, (AES Nk).1]; rfl

theorem AESWrap : AESWrap Nk = wrap (Sec1.AES_KW Nk) := by
  rw [Sec1Second.AESWrap]
  congr 1 <;> funext K M <;> simp only [Sec1Second.onBlocks, octets]
  · by_cases h : M.length = M.length / 64 * 64 ∧ 2 ≤ M.length / 64 ∧ 6 * (M.length / 64) < 2 ^ 64
    · rw [dif_yes h, dif_yes h.1, dif_yes h.2]
    · rw [dif_no h]; split; rw [dif_no (by tauto)]; rfl
  · generalize_proofs
    generalize e : M.length / 64 = n at *
    rcases n with _ | n
    · simp
    by_cases h : M.length = (n + 1 - 1 + 1) * 64 ∧ 2 ≤ n + 1 - 1 ∧ 6 * (n + 1 - 1) < 2 ^ 64
    · rw [dif_yes h, dif_yes (c := _ = (n + 1) * 64) h.1]; exact dif_yes (c := 2 ≤ n ∧ _) h.2 ..
    · rw [dif_no h]; split; exact dif_no (fun h' => h ⟨by assumption, h'⟩) ..; rfl

end

theorem XOR : XOR = enc Sec1.XOR := rfl

theorem tagging (S : Sec1.MAC) (K M D) : (mac S).tagging K M = S.tag K M ∧ (mac S).checking K M D = S.check K M D := by
  simp only [MAC.tagging, MAC.checking, Sec1.MAC.tag, Sec1.MAC.check, octetsToBits, bitsToOctets]
  exact ⟨trivial, by cases S.mac _ _ <;> rfl⟩

theorem encryption (S : Sec1.ENC) (M K) : (enc S).encryption M K = S.encrypt M K ∧ (enc S).decryption M K = S.decrypt M K := by
  simp only [ENC.encryption, ENC.decryption, Sec1.ENC.encrypt, Sec1.ENC.decrypt, octetsToBits, bitsToOctets, and_self]

theorem wrapping (S : Sec1.WRAP) (K C) : (wrap S).wrapping K C = S.wrap K C ∧ (wrap S).unwrapping K C = S.unwrap K C := by
  simp only [WRAP.wrapping, WRAP.unwrapping, Sec1.WRAP.wrap, Sec1.WRAP.unwrap, octetsToBits, bitsToOctets, and_self]

theorem randomNumber (n m) [NeZero (n - 1)] (B h i) : randomNumber n m B h i = Sec1.randomNumber n m B i h.2 := by
  refine Option.map_id_apply.symm.trans ((loops _ _ (randomNumber.partial_correctness _ _ _ _)
    (Sec1.randomNumber.partial_correctness n m B h.2)
    (fun i => by rw [Sec1Second.randomNumber]) (fun i => Sec1.randomNumber.eq_1 ..) (fun i => ?_) i).trans Option.map_id_apply)
  cases B i
  · simp
  · dsimp only; split
    exacts [.inr ⟨_, _, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, by simp]

end Standards.Sec1Second.Agree
