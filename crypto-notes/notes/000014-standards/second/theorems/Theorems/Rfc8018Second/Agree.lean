import Standards.Rfc8017.Lemmas
import Standards.Rfc8018.Lemmas
import Theorems.Rfc8018Second

/-! # RFC 8018: the two texts agree

The first text has one error, so results are compared after `Except.toOption`, or after its `none` is named. -/
namespace Standards.Rfc8018Second.Agree
open X690 Sp80038a
open Rfc8017 (AlgorithmIdentifier.syntax)
variable {α : Type} {n k : Nat}

/-! ## 2 and 5 -/

theorem substring_eq (X : Bytes) (i j h) : substring X i j h = Rfc8018.substring X i j h := by
  ext1; simp [substring, Rfc8018.substring]

/-- Two key derivation functions that differ in the names of errors only. -/
def Same (F : KDF) (F₁ : Rfc8018.KDF) : Prop := ∀ P S c dkLen, (F P S c dkLen).toOption = F₁ P S c dkLen

theorem toOption_eq {x : Result (Vector Byte n)} {y : Option (Vector Byte n)}
    (h : ((·.toList) <$> x).toOption = y.map (·.toList)) : x.toOption = y := by
  cases x <;> cases y <;> simp_all [Except.toOption, Functor.map, Except.map, Vector.toList_inj]

theorem derivedSalt_eq {F F₁} (h : Same F F₁) (P M c sLen) :
    (derivedSalt F P M c sLen).toOption = Rfc8018.deterministicSalt F₁ P M c sLen := h ..

theorem PBKDF1_eq (Hash : Hash) : Same (PBKDF1 Hash) (Rfc8018.PBKDF1 Hash) := fun P S c dkLen => toOption_eq <| by
  rw [Rfc8018.PBKDF1_eq]
  by_cases h : (P ++ S).length < Hash.max
  · rw [PBKDF1_steps Hash P S c dkLen h (fun j => Rfc8018.PBKDF1.T Hash P S h (j - 1 + 1) (by omega)) rfl
      fun | j + 1, _ => rfl]
    obtain ⟨_ | c, _⟩ := c
    · omega
    · by_cases dkLen > Hash.L <;> simp [*, -List.length_append, Nat.not_le.2, Nat.le_of_not_gt] <;> rfl
  · unfold PBKDF1; simp only [h]; split <;> simp <;> rfl

theorem INT_eq (i : Fin (2 ^ 32)) : INT i = Rfc8018.INT i := by
  ext1 a ha
  simp [INT, Rfc8018.INT, bytesBE, bytesLE, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- A pseudorandom function of the first text. -/
abbrev prf (G : Rfc8018.PRF) : PRF where
  hLen := G.hLen
  max := G.textMax
  key K := if h : K.length < G.keyMax then some fun X => G K X ⟨h, X.2⟩ else none
  closed := G.sizes

theorem F_eq (G : Rfc8018.PRF) (P S : Bytes) (c : Positive) (i h) :
    (prf G).F (fun X => G P X ⟨h.1, X.2⟩) S h.2.1 c i = Rfc8018.F G P S c i h := by
  obtain ⟨_ | c, hc⟩ := c
  · omega
  refine congrArg (Vector.foldl _ _) (Vector.ext fun j hj => (getElem_orbit ..).trans ?_)
  induction j with
  | zero =>
    refine .trans ?_ (Rfc8018.getElem_U_zero G P S hj).symm
    simp [INT_eq, Nat.mod_eq_of_lt h.2.2]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact (Rfc8018.getElem_U_succ G P S hj).symm

theorem PBKDF2_eq (G : Rfc8018.PRF) : Same (PBKDF2 (prf G)) (Rfc8018.PBKDF2 G) := fun P S c dkLen => by
  have some := Rfc8018.isSome_PBKDF2 G P S c dkLen
  cases e : Rfc8018.PBKDF2 G P S c dkLen with
  | none =>
    by_cases h : dkLen.val ≤ (2 ^ 32 - 1) * G.hLen
    · rw [(PBKDF2_undefined ..).2 ⟨h, ?_⟩]
      · rfl
      · by_cases hP : P.length < G.keyMax
        · exact .inr (Nat.le_of_not_lt fun hS => by simpa [e] using some.2 ⟨h, hP, hS⟩)
        · exact .inl (dif_no hP _ _)
    · rw [PBKDF2, dif_yes (Nat.lt_of_not_le h)]; rfl
  | some DK =>
    obtain ⟨h, hP, hS⟩ := some.1 (by simp [e])
    obtain ⟨l, hl⟩ : ∃ l, dkLen.val ≤ l * G.hLen := ⟨_, h⟩
    refine toOption_eq ?_
    rw [Rfc8018Second.PBKDF2_eq (prf G) (dif_yes hP _ _) hS c dkLen h l hl, ← List.flatMap_map]
    refine congrArg Option.some (List.ext_getElem (by simp [List.length_flatMap, Function.comp_def, hl])
      fun a _ ha => ?_)
    have : a / G.hLen < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by simp at ha; rw [Nat.mul_comm]; omega)
    rw [List.getElem_take, getElem_flatMap, Vector.getElem_toList,
      Rfc8018.getElem_PBKDF2 G P S e a _ ⟨hP, hS, by omega⟩, ← F_eq]
    simp

/-! ## 6 -/

variable [Rfc8018.BlockLength k]

theorem size : 0 < k ∧ k < 256 := by have := Rfc8018.BlockLength.eq (k := k); omega

theorem pad_eq (M : Bytes) : pad k M size = M ++ Rfc8018.PS k M := by simp [pad, PS, Rfc8018.PS]

theorem separate_eq (EM : Bytes) : separate k EM size = Rfc8018.separate k EM :=
  Option.ext fun _ => (separate_eq_some _).trans (Rfc8018.separate_eq_some k).symm

/-- A block as bits. -/
def bits (x : Vector Byte k) : Block (8 * k) := first (8 * k) (bitsOfBytesMsb x)

omit [Rfc8018.BlockLength k] in
theorem toList_bits (x : Vector Byte k) : (bits x).toList = bitsOfBytesMsb x := by simp [bits, List.take_of_length_le]

omit [Rfc8018.BlockLength k] in
theorem bits_xor (x y : Vector Byte k) : bits (x ^^^ y) = bits x ^^^ bits y := by
  ext; simp [bits, getElem_bitsOfBytesMsb]

omit [Rfc8018.BlockLength k] in
theorem onBits_bits (f) (x : Vector Byte k) : onBits f (bits x) = bits (f x) :=
  Vector.toList_inj.1 ((bitsOfBytesMsb_onBits f x _ (toList_bits x)).trans (toList_bits _).symm)

/-- A mode on octets gives `Y` if the mode on bits gives the bits of `Y`. -/
theorem inOctets_eq (mode) (IV : Vector Byte k) (X : Bytes) (h) (Y : List (Vector Byte k))
    (hY : Y.length = X.length / k) (e : ∀ (V : Vector _ (X.length / k)) h', (∀ j hj, V[j] = bits (block k X ⟨j, hj⟩)) →
      ∀ (j : Nat) (hj : j < X.length / k), (mode (bits IV) V h')[j] = bits Y[j]) :
    (Rfc8018.inOctets k mode IV X h).toList = Y.flatMap (·.toList) := by
  have : 8 * X.length = X.length / k * (8 * k) ∧ 1 ≤ X.length / k := by
    rcases Rfc8018.BlockLength.eq (k := k) with rfl | rfl <;> omega
  refine bitsOfBytesMsb_inj ?_
  rw [Rfc8018.bits_inOctets k mode IV X h rfl (by simp) (by simp [this]) this.2, toList_flatten]
  have flat : bitsOfBytesMsb (Y.flatMap (·.toList)) = (Y.map bits).flatMap (·.toList) := by
    simp [List.flatMap_map, toList_bits, bitsOfBytesMsb, List.flatMap_assoc]
  rw [flat]
  refine congrArg _ (List.ext_getElem (by simp [hY]) fun j hj _ => ?_)
  rw [Vector.getElem_toList, List.getElem_map]
  refine e _ _ (fun j hj => ?_) j (by simpa using hj)
  rw [← Vector.toList_inj, toList_bits]
  simp [segments, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, Nat.mul_assoc]

def cipher (c : Rfc8018.BlockCipher n k) : BlockCipher (Vector Byte n) k := ⟨c.encrypt, c.decrypt⟩

theorem encryptCBC_eq (c : Rfc8018.BlockCipher n k) (K IV EM h) : (c.encryptCBC K IV EM h).toList =
    ((blocks k EM).scanl (fun C EM => c.encrypt K (EM ^^^ C)) IV).tail.flatMap (·.toList) := by
  refine inOctets_eq _ IV EM h _ (by simp [blocks]) fun V h' hV j hj => ?_
  induction j with
  | zero =>
    have := term_CBC_Encryption (onBits (c.encrypt K)) (bits IV) V h' 1 (by omega)
    simp only [term, previous, Nat.sub_self, ↓reduceDIte, hV] at this
    rw [this, ← bits_xor, onBits_bits, List.getElem_tail, List.getElem_succ_scanl]; simp [blocks]
  | succ j ih =>
    have := term_CBC_Encryption (onBits (c.encrypt K)) (bits IV) V h' (j + 2) (by omega)
    simp only [term, previous, show j + 2 ≠ 1 by omega, ↓reduceDIte, Nat.add_one_sub_one, hV, ih (by omega)] at this
    rw [this, ← bits_xor, onBits_bits, List.getElem_tail, List.getElem_tail, List.getElem_succ_scanl (i := j + 1)]
    simp [blocks]

theorem decryptCBC_eq (c : Rfc8018.BlockCipher n k) (K IV C h) : (c.decryptCBC K IV C h).toList =
    (List.zipWith (fun C C' => c.decrypt K C ^^^ C') (blocks k C) (IV :: blocks k C)).flatMap (·.toList) := by
  refine inOctets_eq _ IV C h _ (by simp [blocks]) fun V h' hV j hj => ?_
  have := term_CBC_Decryption (onBits (c.decrypt K)) (bits IV) V h' (j + 1) (by omega)
  cases j <;> simp [term, previous, hV] at this <;> simp [this, blocks, bits_xor, onBits_bits]

/-- An encryption scheme of the first text, whose decryption fails with "decryption error". -/
def scheme (E : Rfc8018.EncryptionScheme) : EncryptionScheme (Vector Byte E.dkLen) where
  encrypt K M := pure (E.encrypt K M)
  decrypt K C := (E.decrypt K C).elim (throw .decryptionError) pure

theorem CBC_Pad_eq (dkLen : Positive) (c : Rfc8018.BlockCipher dkLen k) (IV) :
    CBC_Pad (cipher c) IV size = scheme (Rfc8018.CBC_Pad k dkLen c IV) := by
  simp only [CBC_Pad, scheme, Rfc8018.CBC_Pad, cipher, encryptCBC_eq, decryptCBC_eq, pad_eq, separate_eq]
  congr; funext K C
  by_cases d : k ∣ C.length
  · cases C with
    | nil =>
      have : Rfc8018.separate k [] = none := Option.eq_none_iff_forall_ne_some.2 fun M e => by
        obtain ⟨_ | _, ⟨_, _⟩, e⟩ := (Rfc8018.separate_eq_some k).1 e
        · omega
        · simp [List.replicate_succ] at e
      have nil : blocks k [] = [] := List.eq_nil_of_length_eq_zero (by
        rw [blocks, List.length_map, List.length_finRange]; exact Nat.zero_div _)
      simp [nil, this]
    | cons => simp [d, Nat.mod_eq_zero_of_dvd d, -List.length_cons]
  · simp [d, mt Nat.dvd_of_mod_eq_zero d]

theorem toOption_elim (x : Option α) (e : Error) : (x.elim (throw e) pure : Result α).toOption = x := by cases x <;> rfl

theorem toOption_bind {β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f).toOption = x.toOption.bind (f · |>.toOption) := by cases x <;> rfl

theorem PBES1_eq (Hash : Hash) (c : Rfc8018.BlockCipher 8 8) (S count) (P X : Bytes) :
    ((PBES1 Hash (cipher c) S count).encrypt P X).toOption = Rfc8018.PBES1_Encryption Hash c P X S count ∧
    ((PBES1 Hash (cipher c) S count).decrypt P X).toOption = Rfc8018.PBES1_Decryption Hash c P X S count := by
  rw [(Rfc8018.PBES1_eq Hash c P X X S count).1, (Rfc8018.PBES1_eq Hash c P X X S count).2, ← PBKDF1_eq,
    (PBES1_steps ..).1, (PBES1_steps ..).2, toOption_bind, toOption_bind]
  simp only [substring_eq, CBC_Pad_eq ⟨8, by decide⟩, scheme, toOption_elim]
  cases Except.toOption _ <;> exact ⟨rfl, trivial⟩

theorem PBES2_eq {F F₁} (h : Same F F₁) (E : Rfc8018.EncryptionScheme) (S c) (P X : Bytes) :
    ((PBES2 F (scheme E) S c).encrypt P X).toOption = Rfc8018.PBES2_Encryption F₁ E P X S c ∧
    ((PBES2 F (scheme E) S c).decrypt P X).toOption = Rfc8018.PBES2_Decryption F₁ E P X S c := by
  rw [(PBES2_steps ..).1, (PBES2_steps ..).2, toOption_bind, toOption_bind, h]
  simp only [scheme, toOption_elim, Rfc8018.PBES2_Encryption, Rfc8018.PBES2_Decryption]
  cases F₁ .. <;> simp [Except.toOption, pure, Except.pure]

/-! ## 7 and B.3 -/

def verdict (b : Bool) : Verdict := if b then .correct else .incorrect

/-- A message authentication scheme of the first text. -/
def mac (A : Rfc8018.MACScheme) : AuthenticationScheme (Vector Byte A.dkLen) where
  generate K M := (A.generate K M).elim (throw .undefined) pure
  verify K M T := pure (verdict (A.verify K M T))

theorem PBMAC1_eq {F F₁} (h : Same F F₁) (A : Rfc8018.MACScheme) (S c) (P M T : Bytes) :
    ((PBMAC1 F (mac A) S c).generate P M).toOption = Rfc8018.PBMAC1_Generation F₁ A P M S c ∧
    ((PBMAC1 F (mac A) S c).verify P M T).toOption = verdict <$> Rfc8018.PBMAC1_Verification F₁ A P M T S c := by
  rw [(PBMAC1_steps _ _ _ _ _ _ T).1, (PBMAC1_steps ..).2, toOption_bind, toOption_bind, h]
  simp only [mac, toOption_elim, Rfc8018.PBMAC1_Generation, Rfc8018.PBMAC1_Verification]
  cases F₁ .. <;> simp [Except.toOption, pure, Except.pure]

theorem HMAC_eq (H : Hash) : HMAC H = prf (Rfc8018.HMAC.PRF H) := rfl

/-- Where HMAC has no value, verification has none here, and gives "incorrect" in the first text. -/
theorem HMAC_scheme_eq (H : Hash) (dkLen : Positive) (K : Vector Byte dkLen) (M T : Bytes) :
    ((HMAC H).scheme dkLen).generate K M = (mac (Rfc8018.HMAC.MAC H dkLen)).generate K M ∧
    ((HMAC H).scheme dkLen).verify K M T = (do
      let _ ← ((HMAC H).scheme dkLen).generate K M
      (mac (Rfc8018.HMAC.MAC H dkLen)).verify K M T) := by
  simp only [PRF.scheme, HMAC_generate, mac, Rfc8018.HMAC.MAC, verdict]
  split <;> simp [*]; rfl

/-! ## A to C -/

theorem identifiers : [rsadsi, pkcs, pkcs_5, digestAlgorithm, encryptionAlgorithm, nistAlgorithms, oiw, aes,
      id_hmacWithSHA1, desCBC, des_EDE3_CBC, rc2CBC, rc5_CBC_PAD, aes128_CBC_PAD, aes192_CBC_PAD, aes256_CBC_PAD,
      id_PBKDF2, id_PBES2, id_PBMAC1] =
    open Rfc8018 in [rsadsi, pkcs, pkcs_5, digestAlgorithm, encryptionAlgorithm, nistAlgorithms, oiw, aes,
      id_hmacWithSHA1, desCBC, des_EDE3_CBC, rc2CBC, rc5_CBC_PAD, aes128_CBC_PAD, aes192_CBC_PAD, aes256_CBC_PAD,
      id_PBKDF2, id_PBES2, id_PBMAC1] := rfl

section
variable {β : Type} {T : Reader α} {v : Value} {vs rest : List Value} {a : α}

theorem SEQUENCE_eq_some {c : Components α} : SEQUENCE c v = some a ↔ ∃ vs, v = .sequence vs ∧ c vs = some (a, []) := by
  cases v <;> simp [SEQUENCE, Option.bind_eq_some_iff]; grind

theorem bind_eq_some {x : Components α} {f : α → Components β} {r} :
    (x >>= f) vs = some r ↔ ∃ a rest, x vs = some (a, rest) ∧ f a rest = some r := by
  simp [bind, StateT.bind, Option.bind_eq_some_iff]

theorem pure_eq_some {b : α} : (pure b : Components α) vs = some (a, rest) ↔ vs = rest ∧ a = b := by
  simp [pure, StateT.pure]; grind

theorem component_eq_some : component T vs = some (a, rest) ↔ ∃ v, vs = v :: rest ∧ T v = some a := by
  cases vs <;> simp [component]; grind

theorem OPTIONAL_eq_some {o} : OPTIONAL T vs = some (o, rest) ↔
    (∃ v a, vs = v :: rest ∧ T v = some a ∧ o = some a) ∨ (o = none ∧ vs = rest ∧ ∀ v ∈ vs.head?, T v = none) := by
  show (Option.orElse ((some <$> component T : Components _) vs) fun _ => some (none, vs)) = _ ↔ _
  cases vs with
  | nil => simp [component, Functor.map, StateT.map]; grind
  | cons v vs => cases h : T v <;> simp [component, Functor.map, StateT.map, h] <;> grind

theorem positive_eq (v : Value) : INTEGER.positive v = ofValue v := by
  refine Option.ext fun a => .trans ?_ ofValue_eq_some.symm
  rcases v with _ | ⟨_ | _⟩ | _ <;> simp [INTEGER.positive, INTEGER, value]; grind

theorem range_eq_some {m n : Nat} {i} : INTEGER.range m n v = some i ↔ v = .integer i.val := by
  rcases v with _ | ⟨_ | _⟩ | _ <;> simp [INTEGER.range, INTEGER]; grind

theorem OCTET_STRING_eq_some {x} : OCTET_STRING v = some x ↔ v = .octetString x := by
  cases v <;> simp [OCTET_STRING]

theorem INTEGER_eq_some {i} : INTEGER v = some i ↔ v = .integer i := by cases v <;> simp [INTEGER]

theorem size_eq (v : Value) : OCTET_STRING.size n v = ofValue (α := Vector Byte _) v := by
  refine Option.ext fun a => .trans ?_ ofValue_eq_some.symm
  cases v <;> simp [OCTET_STRING.size, OCTET_STRING, value, ← Vector.toList_inj]
  exact ⟨fun ⟨h, e⟩ => by simp [← e, ← h], fun e => by simp [← e, List.take_of_length_le]⟩

end

def algorithm (a : Rfc8017.AlgorithmIdentifier) : Algorithm := ⟨a.algorithm, a.parameters⟩

/-- The parameters have the type that the set gives to the identifier. The types of the first text do not ask this,
and its sets of algorithms refuse the other values. -/
def Conforms (set : List Object) (a : Rfc8017.AlgorithmIdentifier) : Prop :=
  ∀ p ∈ a.parameters, ∀ o ∈ set, o.id = a.algorithm → o.type p

theorem AlgorithmIdentifier_eq_some {set v x} : AlgorithmIdentifier set v = some x ↔
    ∃ a : Rfc8017.AlgorithmIdentifier, value a = v ∧ Conforms set a ∧ x = algorithm a := by
  have oid {v o} : OBJECT_IDENTIFIER v = some o ↔ v = .oid o := by cases v <;> simp [OBJECT_IDENTIFIER]
  simp only [AlgorithmIdentifier, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some, OPTIONAL_eq_some, oid]
  constructor
  · rintro ⟨_, rfl, o, _, ⟨_, rfl, rfl⟩, _, _, ⟨p, _, rfl, h, rfl⟩ | ⟨rfl, rfl, -⟩, rfl, rfl⟩
    · exact ⟨⟨o, p⟩, rfl, by simp [Conforms] at *; grind, by simp [algorithm] at *; grind⟩
    · exact ⟨⟨o, none⟩, rfl, by simp [Conforms], rfl⟩
  · rintro ⟨⟨o, _ | p⟩, rfl, h, rfl⟩ <;> simp [value, algorithm, Conforms] at *; grind

def salt : Rfc8018.Salt → Bytes ⊕ Algorithm
  | .specified S => .inl S
  | .otherSource a => .inr (algorithm a)

theorem salt_eq (v : Value) :
    CHOICE OCTET_STRING (AlgorithmIdentifier PBKDF2_SaltSources) v = salt <$> ofValue v := by
  refine Option.ext fun x => ?_
  simp only [CHOICE, Option.map_eq_map, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff,
    Option.map_eq_some_iff, Option.map_eq_none_iff, AlgorithmIdentifier_eq_some, OCTET_STRING_eq_some, ofValue_eq_some]
  constructor
  · rintro (⟨S, rfl, rfl⟩ | ⟨-, _, ⟨a, rfl, -, rfl⟩, rfl⟩)
    · exact ⟨.specified S, rfl, rfl⟩
    · exact ⟨.otherSource a, rfl, rfl⟩
  · rintro ⟨S | a, rfl, rfl⟩
    · exact .inl ⟨S, rfl, rfl⟩
    · exact .inr ⟨rfl, _, ⟨a, rfl, by simp [Conforms, PBKDF2_SaltSources], rfl⟩, rfl⟩

theorem PBKDF2_params_eq_some {v x} : PBKDF2_params.read v = some x ↔ ∃ p : Rfc8018.PBKDF2_params, value p = v ∧
    Conforms PBKDF2_PRFs p.prf ∧ x = ⟨salt p.salt, p.iterationCount, p.keyLength, algorithm p.prf⟩ := by
  have default : Conforms PBKDF2_PRFs Rfc8018.algid_hmacWithSHA1 := by unfold Conforms; decide
  have inj {a : Rfc8017.AlgorithmIdentifier} : value a = .sequence [.oid id_hmacWithSHA1, .null] ↔
    a = Rfc8018.algid_hmacWithSHA1 := value_inj (b := Rfc8018.algid_hmacWithSHA1)
  simp only [PBKDF2_params.read, DEFAULT, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some,
    OPTIONAL_eq_some, salt_eq, positive_eq, Option.map_eq_map, Option.map_eq_some_iff, ofValue_eq_some,
    Option.ite_none_left_eq_some, AlgorithmIdentifier_eq_some]
  constructor
  · rintro ⟨_, rfl, _, _, ⟨_, rfl, S, rfl, rfl⟩, c, _, ⟨_, rfl, rfl⟩, _, _, ⟨_, n, rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩,
      _, _, ⟨_, _, ⟨_, _, rfl, ⟨ne, a, rfl, h, rfl⟩, rfl⟩ | ⟨rfl, rfl, -⟩, rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨S, c, n, a⟩, by simp [value, mt inj.2 ne], h, rfl⟩
    · exact ⟨⟨S, c, n, _⟩, rfl, default, rfl⟩
    · exact ⟨⟨S, c, none, a⟩, by simp [value, mt inj.2 ne], h, rfl⟩
    · exact ⟨⟨S, c, none, _⟩, rfl, default, rfl⟩
  · rintro ⟨⟨S, c, n, a⟩, rfl, h, rfl⟩
    refine ⟨_, rfl, _, _, ⟨_, rfl, S, rfl, rfl⟩, c, _, ⟨_, rfl, rfl⟩, n,
      if a = Rfc8018.algid_hmacWithSHA1 then [] else [value a], ?_, _, [], ?_, rfl, rfl⟩
    · cases n with
      | some n => exact .inl ⟨_, n, rfl, rfl, rfl⟩
      | none => exact .inr ⟨rfl, rfl, by split <;> simp; rfl⟩
    · split
      next e => exact ⟨none, _, .inr ⟨rfl, rfl, nofun⟩, rfl, e ▸ rfl⟩
      next e => exact ⟨_, _, .inl ⟨_, _, rfl, ⟨mt inj.1 e, a, rfl, h, rfl⟩, rfl⟩, rfl, rfl⟩

theorem PBEParameter_eq (v : Value) :
    PBEParameter.read v = (ofValue v).map fun p : Rfc8018.PBEParameter => ⟨p.salt, p.iterationCount⟩ := by
  refine Option.ext fun x => ?_
  simp only [PBEParameter.read, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some, size_eq,
    INTEGER_eq_some, Option.map_eq_some_iff, ofValue_eq_some]
  constructor
  · rintro ⟨_, rfl, S, _, ⟨_, rfl, rfl⟩, c, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨S, c⟩, rfl, rfl⟩
  · rintro ⟨⟨S, c⟩, rfl, rfl⟩; exact ⟨_, rfl, S, _, ⟨_, rfl, rfl⟩, c, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem RC2_CBC_Parameter_eq (v : Value) :
    RC2_CBC_Parameter.read v = (ofValue v).map fun p : Rfc8018.RC2_CBC_Parameter => ⟨p.rc2ParameterVersion, p.iv⟩ := by
  refine Option.ext fun x => ?_
  simp only [RC2_CBC_Parameter.read, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some, OPTIONAL_eq_some,
    size_eq, INTEGER_eq_some, Option.map_eq_some_iff, ofValue_eq_some]
  constructor
  · rintro ⟨_, rfl, _, _, ⟨_, b, rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩, iv, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨⟨b, iv⟩, rfl, rfl⟩
    · exact ⟨⟨none, iv⟩, rfl, rfl⟩
  · rintro ⟨⟨_ | b, iv⟩, rfl, rfl⟩
    · exact ⟨_, rfl, _, _, .inr ⟨rfl, rfl, by rintro _ ⟨⟩; rfl⟩, iv, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨_, rfl, _, _, .inl ⟨_, b, rfl, rfl, rfl⟩, iv, _, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem effectiveKeyBits_eq (p : Rfc8018.RC2_CBC_Parameter) :
    (effectiveKeyBits p.rc2ParameterVersion).map (·.val) = p.effectiveKeyBits.filter fun b => 1 ≤ b ∧ b ≤ 1024 := by
  refine Option.ext fun b => ?_
  simp only [Option.map_eq_some_iff, effectiveKeyBits_eq_some, Option.filter_eq_some_iff,
    Rfc8018.RC2_CBC_Parameter.effectiveKeyBits, Subtype.exists]
  split <;> simp [*] <;> grind

def rc5 (p : Rfc8018.RC5_CBC_Parameters) : RC5_CBC_Parameters where
  rounds := ⟨p.rounds, p.range.1⟩
  blockSizeInBits := if p.blockSizeInBits = 64 then .inl ⟨64, by decide⟩ else .inr ⟨128, by decide⟩
  iv := p.iv

theorem RC5_CBC_Parameters_eq (v : Value) : RC5_CBC_Parameters.read v = (ofValue v).map rc5 := by
  refine Option.ext fun x => ?_
  simp only [RC5_CBC_Parameters.read, CHOICE, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some,
    OPTIONAL_eq_some, range_eq_some, OCTET_STRING_eq_some, Option.map_eq_some_iff, ofValue_eq_some, Option.map_eq_map,
    Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_some_iff]
  constructor
  · rintro ⟨_, rfl, ⟨n, _, _⟩, _, ⟨_, rfl, rfl⟩, ⟨r, hr⟩, _, ⟨_, rfl, rfl⟩, _, _,
      ⟨_, rfl, ⟨⟨b, _, _⟩, rfl, rfl⟩ | ⟨-, ⟨b, _, _⟩, rfl, rfl⟩⟩, _, _, ⟨_, iv, rfl, rfl, rfl⟩ | ⟨rfl, rfl, -⟩, rfl, rfl⟩
    all_goals
      obtain rfl : n = 16 := by omega
      obtain rfl := Nat.le_antisymm ‹b ≤ _› ‹_ ≤ b›
      first | exact ⟨⟨r, _, iv, hr, by decide⟩, rfl, rfl⟩ | exact ⟨⟨r, _, none, hr, by decide⟩, rfl, rfl⟩
  · rintro ⟨⟨r, b, iv, hr, rfl | rfl⟩, rfl, rfl⟩ <;>
      refine ⟨_, rfl, ⟨16, by decide⟩, _, ⟨_, rfl, rfl⟩, ⟨r, hr⟩, _, ⟨_, rfl, rfl⟩, _, _, ⟨_, rfl, ?_⟩, iv, [], ?_, rfl, rfl⟩
    · exact .inl ⟨_, rfl, rfl⟩
    · cases iv <;> simp
    · exact .inr ⟨rfl, _, rfl, rfl⟩
    · cases iv <;> simp

theorem IV_eq (p : Rfc8018.RC5_CBC_Parameters) (n : Nat) : (rc5 p).IV n = p.IV n := by
  simp only [RC5_CBC_Parameters.IV, Rfc8018.RC5_CBC_Parameters.IV, rc5, size_eq]; cases p.iv <;> rfl

theorem Params_eq_some {set v x} : Params.read set v = some x ↔ ∃ a b : Rfc8017.AlgorithmIdentifier,
    .sequence [value a, value b] = v ∧ Conforms set a ∧ x = ⟨algorithm a, algorithm b⟩ := by
  simp only [Params.read, SEQUENCE_eq_some, bind_eq_some, pure_eq_some, component_eq_some, AlgorithmIdentifier_eq_some]
  constructor
  · rintro ⟨_, rfl, _, _, ⟨_, rfl, a, rfl, h, rfl⟩, _, _, ⟨_, rfl, b, rfl, -, rfl⟩, rfl, rfl⟩; exact ⟨a, b, rfl, h, rfl⟩
  · rintro ⟨a, b, rfl, h, rfl⟩
    exact ⟨_, rfl, _, _, ⟨_, rfl, a, rfl, h, rfl⟩, _, _, ⟨_, rfl, b, rfl, by simp [Conforms], rfl⟩, rfl, rfl⟩

theorem prf_eq (a : Rfc8017.AlgorithmIdentifier) : (algorithm a).prf = HMAC <$> Rfc8018.HMAC.hash a := by
  obtain ⟨o, _ | p⟩ := a
  · rfl
  · cases p <;> rfl

theorem conforms_prf {a : Rfc8017.AlgorithmIdentifier} {H} (h : Rfc8018.HMAC.hash a = some H) :
    Conforms PBKDF2_PRFs a := by
  intro p hp o ho _
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ho
  obtain rfl : p = .null := by simp_all [Rfc8018.HMAC.hash]
  rfl

/-- What an identifier of a key derivation function conveys, without the names of errors. -/
abbrev Conveyed := Option Positive × ((dkLen : Positive) → Bytes → Option (Vector Byte dkLen))

def conveyed (D : Derivation) : Conveyed := (D.keyLength, fun dkLen P => (D.derive dkLen P).toOption)
def conveyed₁ (D : Rfc8018.KeyDerivation) : Conveyed := (D.keyLength, fun dkLen P => D.KDF P D.S D.c dkLen)

theorem derivation_eq (a : Rfc8017.AlgorithmIdentifier) :
    conveyed <$> (algorithm a).derivation = conveyed₁ <$> Rfc8018.PBKDF2Algorithms a := by
  obtain ⟨o, v⟩ := a
  by_cases e : o = id_PBKDF2
  · subst e
    cases v with
    | none => rfl
    | some v =>
      simp only [Algorithm.derivation, Rfc8018.PBKDF2Algorithms, algorithm, Rfc8018.PBKDF2_PRFs]
      cases h₁ : ofValue (α := Rfc8018.PBKDF2_params) v with
      | none =>
        have : PBKDF2_params.read v = none := Option.eq_none_iff_forall_ne_some.2 fun x hx => by
          obtain ⟨p, rfl, -⟩ := PBKDF2_params_eq_some.1 hx; simp at h₁
        simp [this, h₁]
      | some p =>
        obtain rfl := ofValue_eq_some.1 h₁
        by_cases c : Conforms PBKDF2_PRFs p.prf
        · rw [Option.bind_eq_bind, Option.bind_eq_bind, Option.bind_some, PBKDF2_params_eq_some.2 ⟨p, rfl, c, rfl⟩]
          obtain ⟨S | _, _, _, a⟩ := p
          · cases h : Rfc8018.HMAC.hash a <;>
              simp [salt, prf_eq, h, conveyed, conveyed₁, HMAC_eq, PBKDF2_eq _ _, guard,
              show id_PBKDF2 = Rfc8018.id_PBKDF2 from rfl]
          · simp [salt]
        · have : PBKDF2_params.read (value p) = none := Option.eq_none_iff_forall_ne_some.2 fun x hx => by
            obtain ⟨q, e, h, -⟩ := PBKDF2_params_eq_some.1 hx; exact c (value_inj.1 e ▸ h)
          have h : Rfc8018.HMAC.hash p.prf = none := Option.eq_none_iff_forall_ne_some.2 fun _ h => c (conforms_prf h)
          obtain ⟨_ | _, _⟩ := p <;> simp_all
  · simp [Algorithm.derivation, Rfc8018.PBKDF2Algorithms, algorithm, guard, e, show o ≠ Rfc8018.id_PBKDF2 from e]

/-- A family of ciphers, one for each length of key. -/
def family {p : Bytes → Prop} (c : (n : Nat) → Rfc8018.BlockCipher n k) : BlockCipher {K // p K} k where
  forward K := (c _).encrypt (first K.1.length K.1)
  inverse K := (c _).decrypt (first K.1.length K.1)

omit [Rfc8018.BlockLength k] in
theorem fix_family {p : Bytes → Prop} (c : (n : Nat) → Rfc8018.BlockCipher n k) (h) :
    (family (p := p) c).fix n h = cipher (c n) := by
  simp only [family, BlockCipher.fix, cipher]
  congr <;> funext ⟨⟨K⟩, e⟩ <;> subst e <;> simp [first, Vector.toList] <;> rfl

def legacy (L : Rfc8018.Legacy) : Legacy where
  MD2 := ⟨L.MD2, L.lengths.1⟩
  MD5 := ⟨L.MD5, L.lengths.2⟩
  DES := cipher L.DES
  DES_EDE3 := cipher L.DES_EDE3
  RC2 b := family (L.RC2 · b)
  RC5_64 r := family (L.RC5 · r 8)
  RC5_128 r := family (L.RC5 · r 16)

variable (L : Rfc8018.Legacy) (a : Rfc8017.AlgorithmIdentifier)

theorem pbes1_eq : (algorithm a).pbes1 (legacy L) =
    (Rfc8018.PBES1Algorithms L a).map fun (Hash, c, S, count) => PBES1 Hash (cipher c) S count := by
  have lookup {β γ : Type} (f : β → γ) (o : OID) (l : List (OID × β)) :
      (l.map fun x => (x.1, f x.2)).lookup o = (l.lookup o).map f := by
    induction l <;> simp [List.lookup, *]; split <;> rfl
  simp only [Algorithm.pbes1, Rfc8018.PBES1Algorithms, pbeWith, legacy, fix_family, PBEParameter_eq, positive_eq]
  refine (congrArg (· >>= _) (lookup (Prod.map id cipher) _ [(_, _, _), (_, _, _), (_, _, _), (_, _, _), (_, _, _),
    (_, _, _)])).trans ?_
  simp [Option.map_bind, Option.bind_map, algorithm]; rfl

/-- A scheme with its key length. -/
abbrev Sized := (n : Positive) × EncryptionScheme (Vector Byte n)

def sized (E : Rfc8018.EncryptionScheme) : Sized := ⟨E.dkLen, scheme E⟩

theorem dkLen_eq (n : Positive) (c : Rfc8018.BlockCipher n k) (IV) : (Rfc8018.CBC_Pad k n c IV).dkLen = n := rfl

theorem fixed_eq (dkLen n : Positive) (c : Rfc8018.BlockCipher n k) (v : Value) :
    (if e : n.val = dkLen then (OCTET_STRING.size k v).bind fun IV => some (e ▸ CBC_Pad (cipher c) IV size)
      else none).map (⟨dkLen, ·⟩) =
    ((Rfc8018.CBC_Pad k n c <$> ofValue (α := Vector Byte _) v).bind fun E =>
      if (some dkLen).all (· = E.dkLen) then some E else none).map sized := by
  rw [size_eq]
  cases ofValue (α := Vector Byte _) v with
  | none => simp
  | some IV =>
    by_cases e : n = dkLen
    · subst e; simp [CBC_Pad_eq, sized, dkLen_eq]; exact ⟨_, rfl, rfl⟩
    · simp [mt Subtype.ext e, Rfc8018.CBC_Pad, Ne.symm e]

theorem encryption_eq (dkLen : Positive) :
    ((algorithm a).encryption (legacy L) dkLen).map (⟨dkLen, ·⟩) = (Rfc8018.PBES2_Encs L a dkLen).map sized := by
  obtain ⟨o, _ | v⟩ := a
  · rfl
  simp only [Algorithm.encryption, Rfc8018.PBES2_Encs, algorithm, Option.bind_eq_bind, Option.bind_some]
  by_cases e : o ∈ [desCBC, des_EDE3_CBC, aes128_CBC_PAD, aes192_CBC_PAD, aes256_CBC_PAD, rc2CBC, rc5_CBC_PAD]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide only [↓reduceIte]
    · exact fixed_eq dkLen ⟨8, by decide⟩ L.DES v
    · exact fixed_eq dkLen ⟨24, by decide⟩ L.DES_EDE3 v
    · exact fixed_eq dkLen ⟨16, by decide⟩ ⟨AES128.forward, AES128.inverse⟩ v
    · exact fixed_eq dkLen ⟨24, by decide⟩ ⟨AES192.forward, AES192.inverse⟩ v
    · exact fixed_eq dkLen ⟨32, by decide⟩ ⟨AES256.forward, AES256.inverse⟩ v
    · simp only [legacy, fix_family, RC2_CBC_Parameter_eq]
      cases ofValue (α := Rfc8018.RC2_CBC_Parameter) v with
      | none => rfl
      | some p =>
        have := effectiveKeyBits_eq p
        have := dkLen.2
        cases e : effectiveKeyBits p.rc2ParameterVersion <;> cases e₁ : p.effectiveKeyBits <;>
          simp [e, e₁, eq_comm (a := none)] at *
        · omega
        · obtain ⟨⟨⟩, hb⟩ := Option.filter_eq_some_iff.1 (Eq.symm ‹_›)
          by_cases dkLen.val ≤ 128 <;> simp_all [CBC_Pad_eq, sized, Rfc8018.RC2_CBC_Pad, dkLen_eq, Nat.succ_le_iff]
    · simp only [legacy, fix_family, RC5_CBC_Parameters_eq]
      cases ofValue (α := Rfc8018.RC5_CBC_Parameters) v with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.bind_some, IV_eq]
        by_cases dkLen.val ≤ 256
        · by_cases p.blockSizeInBits = 64 <;> [cases p.IV 8; cases p.IV 16] <;>
            simp [*, rc5, Nat.not_lt.2, CBC_Pad_eq, sized, Rfc8018.RC5_CBC_Pad, dkLen_eq] <;> exact ⟨_, rfl, rfl⟩
        · simp [*, Nat.not_le.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at e
    obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩ := e
    rw [if_no e₁, if_no e₂, if_no e₃, if_no e₄, if_no e₅, if_no e₆, if_no e₇]
    erw [if_no e₁, if_no e₂, if_no e₆, if_no e₇, if_no e₃, if_no e₄, if_no e₅]; rfl

/-- The set `PBES2-Encs` of the first text, where the application gives `dkLen`. -/
def Encs (dkLen : Positive) (a : Rfc8017.AlgorithmIdentifier) (keyLength : Option Positive) :
    Option Rfc8018.EncryptionScheme :=
  if keyLength.all (· = dkLen) then Rfc8018.PBES2_Encs L a dkLen else none

/-- Without that, the first text has no key length for RC2 and RC5 if `keyLength` is absent. -/
theorem Encs_eq (keyLength E) : Rfc8018.PBES2_Encs L a keyLength = some E ↔
    Encs L E.dkLen a keyLength = some E ∧ (keyLength = none → a.algorithm ∉ [Rfc8018.rc2CBC, Rfc8018.rc5_CBC_PAD]) := by
  cases keyLength with
  | some n =>
    have (e : Rfc8018.PBES2_Encs L a n = some E) : n = E.dkLen := by
      simp only [Rfc8018.PBES2_Encs, Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.all_some,
        decide_eq_true_eq] at e
      repeat' first | (rw [Option.bind_eq_some_iff] at e; obtain ⟨_, _, e⟩ := e) | split at e
      all_goals cases e
      all_goals assumption
    simp only [Encs]; grind
  | none =>
    obtain ⟨o, _ | v⟩ := a
    · exact ⟨nofun, nofun⟩
    simp only [Encs, Rfc8018.PBES2_Encs, Option.bind_eq_bind, Option.bind_some, Option.all_none, ↓reduceIte,
      Option.bind_none, Option.all_some, decide_eq_true_eq]
    have fixed (x : Option Rfc8018.EncryptionScheme) :
        x.bind some = some E ↔ (x.bind fun E' => if E.dkLen = E'.dkLen then some E' else none) = some E := by
      cases x <;> simp; grind
    repeat' split
    all_goals first | (subst o; simp +decide only [fixed, and_true, and_false, iff_false]; try simp) | simp

/-- Both operations, without the names of errors. -/
def operations (E : EncryptionScheme Bytes) : (Bytes → Bytes → Option Bytes) × (Bytes → Bytes → Option Bytes) :=
  (fun P M => (E.encrypt P M).toOption, fun P C => (E.decrypt P C).toOption)

theorem Params_eq {β π : Type} [Syntax π] [Lawful π] (mk : Rfc8017.AlgorithmIdentifier → _ → π)
    (onto : ∀ p, ∃ a b, mk a b = p) (val : ∀ a b, value (mk a b) = .sequence [value a, value b])
    {set} {f : Params → Option β} {g : π → Option β} (v : Value) (e : ∀ a b, f ⟨algorithm a, algorithm b⟩ = g (mk a b))
    (c : ∀ a b, (g (mk a b)).isSome → Conforms set a) : (Params.read set v).bind f = (ofValue v).bind g := by
  refine Option.ext fun x => ?_
  simp only [Option.bind_eq_some_iff, Params_eq_some, ofValue_eq_some]
  constructor
  · rintro ⟨_, ⟨a, b, rfl, -, rfl⟩, h⟩; exact ⟨mk a b, val a b, e .. ▸ h⟩
  · rintro ⟨p, rfl, h⟩
    obtain ⟨a, b, rfl⟩ := onto p
    exact ⟨_, ⟨a, b, (val a b).symm, c a b (by simp [h]), rfl⟩, e .. ▸ h⟩

theorem pbes2_eq {set meaning KDFs₁} (same : ∀ a, conveyed <$> meaning (algorithm a) = conveyed₁ <$> KDFs₁ a)
    (conforms : ∀ a, (KDFs₁ a).isSome → Conforms set a) (dkLen : Positive) :
    operations <$> (algorithm a).pbes2 set meaning (legacy L) dkLen =
      (Rfc8018.PBES2Algorithms KDFs₁ (Encs L dkLen) a).map fun (D, E) =>
        (fun P M => Rfc8018.PBES2_Encryption D.KDF E P M D.S D.c,
          fun P C => Rfc8018.PBES2_Decryption D.KDF E P C D.S D.c) := by
  obtain ⟨o, v⟩ := a
  by_cases e : o = id_PBES2
  · subst e
    cases v with
    | none => rfl
    | some v =>
      simp +decide only [Algorithm.pbes2, Rfc8018.PBES2Algorithms, algorithm, guard, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some, Option.map_eq_map, Option.map_bind, Function.comp_def, Option.pure_def]
      refine Params_eq Rfc8018.PBES2_params.mk (fun _ => ⟨_, _, rfl⟩) (fun _ _ => rfl) v (fun a b => ?_)
        fun a b h => conforms a (by cases h' : KDFs₁ a <;> simp_all)
      have := same a
      have := encryption_eq L b dkLen
      cases hD : meaning (algorithm a) <;> cases hD₁ : KDFs₁ a <;> simp [hD, hD₁, conveyed, conveyed₁] at *
      rename_i enc D D₁
      have derive (P) := congrFun (congrFun this.2 dkLen) P
      rw [Encs, this.1]; split
      · cases e : Algorithm.encryption .. <;> cases e₁ : Rfc8018.PBES2_Encs .. <;> rw [e, e₁] at enc <;> cases enc
        · rfl
        · simp only [Option.bind_some, operations, EncryptionScheme.under, toOption_bind, scheme, toOption_elim, derive,
            Rfc8018.PBES2_Encryption, Rfc8018.PBES2_Decryption]
          congr
      · rfl
  · simp [Algorithm.pbes2, Rfc8018.PBES2Algorithms, algorithm, guard, e, show o ≠ Rfc8018.id_PBES2 from e]

theorem conforms_KDFs (h : (Rfc8018.PBKDF2Algorithms a).isSome) : Conforms KDFs a := by
  have := congrArg Option.isSome (derivation_eq a)
  intro p hp o ho _
  obtain rfl := List.mem_singleton.1 ho
  simp only [Option.map_eq_map, Option.isSome_map, h, Algorithm.derivation, algorithm,
    show a.parameters = some p from hp] at this
  cases e : PBKDF2_params.read p <;> simp_all [identified]

/-- As for PBES2, the first text takes the key length from `keyLength` only. -/
theorem pbmac1_eq (dkLen : Positive) (P M T : Bytes) :
    ((algorithm a).pbmac1 dkLen).map (fun A => ((A.generate P M).toOption, A.verify P M T = pure .correct)) =
      (Rfc8018.PBMAC1Algorithms Rfc8018.PBKDF2Algorithms (fun a keyLength =>
        if keyLength.all (· = dkLen) then Rfc8018.PBMAC1_MACs a dkLen else none) a).map fun (D, A) =>
          (Rfc8018.PBMAC1_Generation D.KDF A P M D.S D.c,
            Rfc8018.PBMAC1_Verification D.KDF A P M T D.S D.c = some true) := by
  obtain ⟨o, v⟩ := a
  by_cases e : o = id_PBMAC1
  · subst e
    cases v with
    | none => rfl
    | some v =>
      simp +decide only [Algorithm.pbmac1, Rfc8018.PBMAC1Algorithms, algorithm, guard, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some, Option.map_bind, Function.comp_def, Option.pure_def]
      refine Params_eq Rfc8018.PBMAC1_params.mk (fun _ => ⟨_, _, rfl⟩) (fun _ _ => rfl) v (fun a b => ?_)
        fun a b h => conforms_KDFs a (by cases h' : Rfc8018.PBKDF2Algorithms a <;> simp_all)
      have := derivation_eq a
      cases hD : (algorithm a).derivation <;> cases hD₁ : Rfc8018.PBKDF2Algorithms a <;>
        simp [hD, hD₁, conveyed, conveyed₁] at *
      rename_i D D₁
      have derive := congrFun (congrFun this.2 dkLen) P
      rw [this.1, prf_eq, Rfc8018.PBMAC1_MACs]; split
      · cases Rfc8018.HMAC.hash b with
        | none => rfl
        | some H =>
          have generate : ((((HMAC H).scheme dkLen).under (D.derive dkLen)).generate P M).toOption =
              Rfc8018.PBMAC1_Generation D₁.KDF (Rfc8018.HMAC.MAC H dkLen) P M D₁.S D₁.c := by
            simp only [AuthenticationScheme.under, toOption_bind, derive, (HMAC_scheme_eq H dkLen _ M T).1, mac,
              toOption_elim, Rfc8018.PBMAC1_Generation]
            rfl
          refine congrArg some (Prod.ext generate (propext ?_))
          refine (PBMAC1_correct_iff (fun P _ _ n => D.derive n P) _ dkLen D₁.S D₁.c P M T).trans ?_
          rw [Rfc8018.PBMAC1_exact _ _ _ _ _ _ (Rfc8018.HMAC.MAC_exact H dkLen), ← generate]
          show AuthenticationScheme.generate _ P M = _ ↔ _
          unfold PBMAC1
          cases AuthenticationScheme.generate .. <;> simp [Except.toOption, pure, Except.pure]
      · rfl
  · simp [Algorithm.pbmac1, Rfc8018.PBMAC1Algorithms, algorithm, guard, e, show o ≠ Rfc8018.id_PBMAC1 from e]

end Standards.Rfc8018Second.Agree
