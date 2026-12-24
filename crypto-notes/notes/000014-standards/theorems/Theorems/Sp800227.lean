import Standards.Sp800227
import Theorems.Fips203
import Theorems.Sp800185
import Theorems.Sp80056a.Schemes
import Theorems.Sp80056b.Keys
import Theorems.Sp80056b.Operations

/-!
# What SP 800-227 asserts

Correctness is stated for given keys and randomness, since that of ML-KEM holds for most but not for all: where the
components give both parties the same key, so does each construction.
-/
namespace Standards.Sp800227
open Sp80056c

variable {α β : Type} {π : KEM} {p : π.ParamSets}

@[simp] private theorem bind_eq_pure {x : Result α} {f : α → Result β} {b} :
    x >>= f = pure b ↔ ∃ a, x = pure a ∧ f a = pure b := by
  rcases x with _ | _ | a
  · exact ⟨nofun, nofun⟩
  · exact ⟨nofun, nofun⟩
  · exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩

@[simp] private theorem pure_inj {a b : α} : (pure a : Result α) = pure b ↔ a = b :=
  ⟨fun h => by cases h; rfl, congrArg _⟩

@[simp] private theorem failure_ne {a : α} : (failure : Result α) ≠ pure a := nofun

@[simp] private theorem failure_bind {f : α → Result β} : failure >>= f = failure := rfl

/-! ## 2 Overview -/

/-- Decapsulation with `dk` gives the key that encapsulation to `ek` with the randomness `s` gives. -/
def KEM.Matches (π : KEM) (p : π.ParamSets) (ek : π.EK p) (dk : π.DK p) (s : π.S p) : Prop :=
  ∀ K c, π.Encaps p ek s = pure (K, c) → π.Decaps p dk c = pure K

/-- The same for the key pair that the randomness `r` gives. -/
def KEM.Correct (π : KEM) (p : π.ParamSets) (r : π.R p) (s : π.S p) : Prop :=
  ∀ ek dk, π.KeyGen p r = pure (ek, dk) → π.Matches p ek dk s

/-- Decryption under `K` undoes the encryption of `m` with the randomness `s`. -/
def Sym.Correct {K : Type} (Ξ : Sym K) (k : K) (m : Ξ.M) (s : Ξ.S) : Prop :=
  ∀ c, Ξ.Enc k m s = pure c → Ξ.Dec k c = pure m

/-- Definition 2: `Correct` says that the experiment results in `K = K′` once the first two steps succeed. -/
theorem correct_iff {r s} : π.Correct p r s ↔ ∀ ek dk K c, π.KeyGen p r = pure (ek, dk) →
    π.Encaps p ek s = pure (K, c) → correctness π p r s = pure (K, K) := by
  refine ⟨fun h ek dk K c h₁ h₂ => by simp [correctness, h₁, h₂, h ek dk h₁ K c h₂], fun h ek dk h₁ K c h₂ => ?_⟩
  simpa [correctness, h₁, h₂, map_eq_pure_bind, -bind_pure_comp] using h ek dk K c h₁ h₂

theorem DoNotUse.correct (r s) : correctness DoNotUse () r s = pure (s, s) ∧ DoNotUse.Correct () r s :=
  ⟨rfl, fun _ _ _ _ _ h => by cases h; rfl⟩

/-- Example 1: an adversary that compares the key with the ciphertext wins unless `K₁` happens to be `K₀`. -/
theorem DoNotUse.insecure (r s K₁ : Bits) (b) (h : K₁ ≠ s) :
    IND_CPA DoNotUse () (fun _ c K => pure (K ≠ c)) r s K₁ b = pure true := by
  cases b <;> simp [IND_CPA, h]

/-- Example 2. -/
theorem KEMfromPKE.matches_iff {P : PKE} {p ek dk m s} : (KEMfromPKE P).Matches p ek dk (m, s) ↔
    ∀ c, P.Encrypt p ek m s = pure c → P.Decrypt p dk c = pure m := by
  simp only [KEM.Matches, bind_eq_pure, pure_inj, Prod.mk.injEq]
  exact ⟨fun h c e => h m c ⟨c, e, rfl, rfl⟩, fun h _ _ ⟨c, e, a, b⟩ => a ▸ b ▸ h c e⟩

/-- 2.3: an adversary that does not use the oracle plays the experiment of Figure 2. -/
theorem IND_CCA_passive [DecidableEq (π.CT p)] (A r s K₁ b) :
    IND_CCA π p (fun ek c K _ => A ek c K) r s K₁ b = IND_CPA π p A r s K₁ b := rfl

/-- Figure 3: an adversary that submits `c` gets no key. -/
theorem IND_CCA_refused [DecidableEq (π.CT p)] (f : π.K p → π.K p → Result Bool) (r s K₁ b x) :
    IND_CCA π p (fun _ c K O => O c >>= f K) r s K₁ b ≠ pure x := by
  simp [IND_CCA]

/-! ## 4 Using KEMs -/

theorem Figure4.run_eq (r s) : Figure4.run π p r s = Prod.swap <$> correctness π p r s := by
  simp [Figure4.run, correctness]

private theorem Figure4.run_correct {r s ek dk K c} (h : π.Correct p r s) (g : π.KeyGen p r = pure (ek, dk))
    (e : π.Encaps p ek s = pure (K, c)) : run π p r s = pure (K, K) := by
  simp [run, g, e, h _ _ g _ _ e]

/-- 2.2: both parties obtain the key that is derived from the keys of the two encapsulations. -/
theorem KeyAgreement.correct {Key : Type} {KDM : π.K p → π.K p → Result Key} {rA rB sA sB ekA dkA ekB dkB K c K' c' k}
    (h : π.Correct p rA sB) (h' : π.Correct p rB sA) (gA : π.KeyGen p rA = pure (ekA, dkA))
    (gB : π.KeyGen p rB = pure (ekB, dkB)) (eB : π.Encaps p ekA sB = pure (K, c))
    (eA : π.Encaps p ekB sA = pure (K', c')) (d : KDM K K' = pure k) : run π p KDM rA rB sA sB = pure (k, k) := by
  simp [run, Figure4.run_correct h gA eB, Figure4.run_correct h' gB eA, d]

/-- 4.3: the segments have the given lengths and follow each other from the beginning of `K`. -/
theorem parse_spec (K : Bits) (lengths h) :
    (parse K lengths h).map List.length = lengths ∧ (parse K lengths h).flatten = K.take lengths.sum := by
  induction lengths generalizing K with
  | nil => simp [parse]
  | cons ℓ lengths ih =>
    simp [parse, truncate, ih, toList_first, List.take_add]
    simpa using Nat.le_trans (Nat.le_add_right ..) h

/-- 4.3: the strength is the minimum. -/
theorem le_strength (s ℓ KDM x) : x ≤ strength s ℓ KDM ↔ x ≤ s ∧ x ≤ ℓ ∧ ∀ k ∈ KDM, x ≤ k := by
  cases KDM <;> simp [strength]

theorem KC_Step_Label.string_eq : [KC_1_E, KC_2_E, KC_1_D, KC_2_D].map (·.string.toList.map (·.toNat)) =
    ["KC_1_E", "KC_2_E", "KC_1_D", "KC_2_D"].map (·.toList.map (·.toNat)) := by decide

/-- 4.4: data with different labels are different, as in the two rounds of bilateral key confirmation. -/
theorem MAC_Data_label {l l' a b c d e f a' b' c' d' e' f'}
    (h : MAC_Data l a b c d e f = MAC_Data l' a' b' c' d' e' f') : l = l' := by
  simp only [MAC_Data, List.append_assoc] at h
  have := bitsOfBytesMsb_inj (List.append_inj h (by simp)).1
  cases l <;> cases l' <;> first | rfl | exact absurd this (by decide)

theorem split_spec {μ ℓ : Nat} (X : Vector Bool (μ + ℓ)) :
    (split X).1 ++ (split X).2 = X ∧ parse X [μ, ℓ] = [(split X).1.toList, (split X).2.toList] := by
  refine ⟨Vector.toList_inj.1 ?_, rfl⟩
  simp only [split, Vector.toList_append, toList_first]
  rw [List.take_of_length_le (l := X.toList.drop μ) (by simp), List.take_append_drop]

section
variable {μ ℓ : Nat} {A : Tagging μ}

/-- C.1: verification accepts the tag that the sender computes, and no other. -/
theorem Tagging.Ver_iff {K data t} : A.Ver K data t = pure true ↔ ∃ t', A.MacTag K data = pure t' ∧ t'.toList = t := by
  simp [Tagging.Ver, -bind_pure_comp]

/-- C.1: the tag is the beginning of the output of the MAC algorithm, and all of it if the lengths are equal. -/
theorem Tagging.MacTag_eq (K data) : Vector.toList <$> A.MacTag K data = (·.toList.take A.MacTagBits) <$> A.MAC K data ∧
    (A.MacTagBits = A.MacOutputBits → Vector.toList <$> A.MacTag K data = Vector.toList <$> A.MAC K data) := by
  refine ⟨by simp [Tagging.MacTag, toList_first], fun e => ?_⟩
  simp [Tagging.MacTag, toList_first, e, List.take_of_length_le]

/-- 4.4.1 and 4.4.2 agree with SP 800-56A, 5.9.1, but for the labels and a second string of extra data. -/
theorem agree_Sp80056a (l a b c d e f) (X : Vector Bool (μ + ℓ)) :
    MAC_Data l a b c d (bits e) f = Sp80056a.MacData l.string a b c d e ++ f ∧ split X = Sp80056a.parse X := by
  refine ⟨rfl, Prod.ext rfl (Vector.toList_inj.1 ?_)⟩
  simp [split, Sp80056a.parse, LSB, toList_first]

/-- A row of Table 1: the length of the output, and the greatest strength that a long enough key supports. -/
def MACAlgorithm.Row (M : MACAlgorithm μ) (bits strongest : Nat) : Prop :=
  M.MacOutputBits = bits ∧ ∀ s, M.supports s ↔ s ≤ μ ∧ 128 ≤ s ∧ s ≤ strongest

theorem table1_HMAC (h : μ ≤ 512) : List.Forall₂ (fun H bits => (HMAC (μ := μ) H.1 ⟨H.2, h⟩).Row bits 256)
    HMAC.hashes.attach [256, 256, 384, 512, 256, 384, 512] := by
  repeat first | exact .nil | refine .cons ⟨rfl, by simp [HMAC, and_assoc]⟩ ?_

set_option exponentiation.threshold 2040 in
/-- Table 1: KMAC is there for every length of the output and customization string that SP 800-185 takes. -/
theorem table1_KMAC (L S) (h : L < 2 ^ 2040 ∧ μ ≤ 512 ∧ S.length < 2 ^ 2040) :
    (KMAC (μ := μ) .KMAC128 L S ⟨Nat.le_sub_one_of_lt h.1, h.2⟩).Row L 128 ∧
    (KMAC (μ := μ) .KMAC256 L S ⟨Nat.le_sub_one_of_lt h.1, h.2⟩).Row L 256 :=
  ⟨⟨rfl, fun s => by simp [KMAC]; omega⟩, rfl, by simp [KMAC]⟩

theorem table1_AES (L IV) :
    (MACAlgorithm.Row (μ := 128) AES_128_CMAC 128 128 ∧ MACAlgorithm.Row (μ := 192) AES_192_CMAC 128 192 ∧
      MACAlgorithm.Row (μ := 256) AES_256_CMAC 128 256) ∧
    MACAlgorithm.Row (μ := 128) (AES_128_GMAC L IV) 128 128 ∧ MACAlgorithm.Row (μ := 192) (AES_192_GMAC L IV) 128 192 ∧
      MACAlgorithm.Row (μ := 256) (AES_256_GMAC L IV) 128 256 := by
  refine ⟨⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, ?_⟩ <;> intro s <;>
    exact (Bool.and_eq_true ..).to_iff.trans (by simp)

variable [BitString (π.EK p)] [BitString (π.CT p)] {KDF : π.K p → Result (Vector Bool (μ + ℓ))}

/-- 4.4.3: Alice accepts what Bob sends, and obtains his key. -/
theorem Figure5.correct {IDA ExtraA IDB ExtraB ek dk s c t KB1} (h : π.Matches p ek dk s)
    (hB : Bob π p KDF A IDB ExtraB ek IDA ExtraA s = pure (c, t, KB1)) :
    Alice π p KDF A ek dk IDA ExtraA c t IDB ExtraB = pure KB1 := by
  simp only [Bob, bind_eq_pure, pure_inj, Prod.mk.injEq, Prod.exists] at hB
  obtain ⟨K, c, h₁, X, h₂, t, h₃, rfl, rfl, rfl⟩ := hB
  simp [Alice, h K c h₁, h₂, Tagging.Ver_iff.2 ⟨t, h₃, rfl⟩]

theorem Figure5.run_correct {IDA ExtraA IDB ExtraB r ek dk s c t KB1} (h : π.Correct p r s)
    (g : π.KeyGen p r = pure (ek, dk)) (hB : Bob π p KDF A IDB ExtraB ek IDA ExtraA s = pure (c, t, KB1)) :
    run π p KDF A IDA ExtraA IDB ExtraB r s = pure (KB1, KB1) := by
  simp [run, g, hB, correct (h _ _ g) hB]

/-- 4.4, 4.4.3: the additional round has other data than any first round. -/
theorem Figure5.MAC_Data₂_ne (ek : π.EK p) (c IDA ExtraA IDB ExtraB a b c' d e f) :
    MAC_Data₂ π p ek c IDA ExtraA IDB ExtraB ≠ MAC_Data .KC_1_E a b c' d e f := fun h => nomatch MAC_Data_label h

/-- 4.4.3: Alice continues only if `t` is the tag under her key-confirmation key. -/
theorem Figure5.confirmed {IDA ExtraA IDB ExtraB ek dk c t KA1}
    (h : Alice π p KDF A ek dk IDA ExtraA c t IDB ExtraB = pure KA1) :
    ∃ KA0 X t', π.Decaps p dk c = pure KA0 ∧ KDF KA0 = pure X ∧ (split X).2 = KA1 ∧ t'.toList = t ∧
      A.MacTag (split X).1 (MAC_Data .KC_1_E IDB IDA (str c) (str ek) ExtraB ExtraA) = pure t' := by
  simp only [Alice, bind_eq_pure] at h
  obtain ⟨K, h₁, X, h₂, b, h₃, h₄⟩ := h
  cases b
  · simp at h₄
  · obtain ⟨t', h₃, e⟩ := Tagging.Ver_iff.1 h₃
    exact ⟨K, X, t', h₁, h₂, by simpa using h₄, e, h₃⟩

end

/-- 4.5: the certificate is published if Alice holds the decapsulation key, and only if the two hash values agree. -/
theorem Figure6.correct {Ξ : Sym (π.K p)} {ID Digest : Type} [DecidableEq Digest] {H : Ξ.M → Result Digest}
    {CertGen : π.EK p → ID → Result Ξ.M} {ek dk id s s' sent cert HB} (h : π.Matches p ek dk s)
    (hΞ : ∀ K, Ξ.Correct K cert s') (hB : Bob₁ π p Ξ H CertGen ek id s s' = pure (sent, cert, HB)) :
    run π p Ξ H CertGen ek dk id s s' = pure cert := by
  rw [run, hB]
  simp only [Bob₁, bind_eq_pure, pure_inj, Prod.mk.injEq, Prod.exists] at hB
  obtain ⟨K, c, h₁, _, -, _, h₃, cc, h₄, rfl, rfl, rfl⟩ := hB
  simp [Alice, Bob₂, h K c h₁, hΞ K cc h₄, h₃]

theorem Figure6.published {Digest Cert : Type} [DecidableEq Digest] (cert cert' : Cert) (HB HA : Digest) :
    Bob₂ cert HB HA = pure cert' ↔ HA = HB ∧ cert = cert' := by
  by_cases h : HA = HB <;> simp [Bob₂, h]

/-- 4.6.1. -/
theorem Composite.correct {π₁ π₂ : KEM} {C : Choice π₁ π₂} {p r₁ r₂ s₁ s₂} (h₁ : π₁.Correct p.1.1 r₁ s₁)
    (h₂ : π₂.Correct p.1.2 r₂ s₂) : (kem C).Correct p (r₁, r₂) (s₁, s₂) := by
  rintro ek ⟨dk, ek'⟩ hk K c he
  simp only [KeyGen, Encaps, bind_assoc, pure_bind, bind_eq_pure, pure_inj, Prod.mk.injEq, Prod.exists] at hk he
  obtain ⟨ek₁, dk₁, g₁, ek₂, dk₂, g₂, rfl, rfl, rfl⟩ := hk
  obtain ⟨K₁, c₁, e₁, K₂, c₂, e₂, K, e, rfl, rfl⟩ := he
  simp [Decaps, h₁ _ _ g₁ _ _ e₁, h₂ _ _ g₂ _ _ e₂, e]

/-- 4.6.1: strings of fixed lengths, such as those of ML-KEM, are determined by their concatenation. -/
theorem str_pair_injective {m n : Nat} : Function.Injective (str : Vector Byte m × Vector Byte n → Bits) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have := List.append_inj (show bits x ++ bits y = bits x' ++ bits y' from h) (by simp)
  rw [Vector.toList_inj.1 (bitsOfBytesMsb_inj this.1), Vector.toList_inj.1 (bitsOfBytesMsb_inj this.2)]

/-- 4.6.2: others are not. -/
theorem str_pair_ambiguous : ¬Function.Injective (str : Bits × Bits → Bits) := fun h => by
  simpa using h (a₁ := ([0], [])) (a₂ := ([], [0])) rfl

/-- 4.6.2: an encoding that specifies the lengths, that of TupleHash, keeps lists of inputs apart. -/
theorem encode_injective {X X' : List Bits} {h h'} (e : Sp800185.encodeAll X h = Sp800185.encodeAll X' h') : X = X' :=
  (Sp800185.TupleHash_newX_injective (L := 0) (L' := 0) (hL := by omega) (hL' := by omega) (by rw [e])).1

/-- Equation 14: with concatenation and `t = 2` it is the hybrid shared secret of SP 800-56C. -/
theorem combine_hybrid {K : Type} (KDM : Bytes → Option K) (S₁ S₂) :
    combine KDM List.flatten [S₁, S₂] = KDM (hybrid S₁ S₂) := by
  simp [combine, hybrid]

/-- Equations 13 and 14: two-step derivation extracts from all shared secrets. -/
theorem combine_twoStep (E : Extraction) (o mode) (e : Expansion mode) (salt encode S h) :
    combine (TwoStep.KDM E o · e salt) encode S h = E.MAC salt (encode S) >>= (KDF E.PRF o · e) := rfl

/-- Equation 15: it is a case of Equation 14 if the interpretation puts the counter first. -/
theorem KeyCombine_eq (H : ApprovedHash) (K₁ K₂ : Bytes) (c₁ c₂ ek₁ ek₂ sep : Bits) (max h)
    (fits : 32 + 8 * (K₁ ++ K₂).length + (c₁ ++ c₂ ++ ek₁ ++ ek₂ ++ sep).length ≤ max) :
    KeyCombine H (bits [0, 0, 0, 1] ++ ·.flatten) (bits K₁) (bits K₂) c₁ c₂ ek₁ ek₂ sep = .ofOption
      (combine (OneStep.KDM (Option1 H max h) · (c₁ ++ c₂ ++ ek₁ ++ ek₂ ++ sep)) List.flatten [K₁, K₂]) := by
  have := H.room
  have one : ceilDiv (8 * H.L) (Option1 (L := 8 * H.L) H max h).H_outputBits = 1 :=
    Nat.div_eq_of_lt_le (by simp [Option1]) (by simp [Option1]; omega)
  rw [KeyCombine, dif_yes fun m hm => by have := h m hm; simp at *; omega, combine, OneStep.KDM, if_no (by omega),
    if_no (by omega), dif_no (by simp [Option1] at *; omega)]
  refine congrArg (fun x => some (some x)) (Vector.toList_inj.1 ?_)
  simp only [toList_first]
  rw [one, List.take_of_length_le (by simp [Option1])]
  simp only [OneStep.for, Option1, List.flatten_cons, List.flatten_nil, List.append_nil,
    show (bytesBE (n := 4) (0 + 1)).toList = [0, 0, 0, 1] by decide +kernel, List.append_assoc, bitsOfBytesMsb_append]
  exact (Vector.toList_append (xs := #v[])).symm

/-- 4.6.3: a KEM whose ciphertexts carry a bit that decapsulation ignores. -/
@[reducible] def KEM.padded (π : KEM) : KEM :=
  { π with
    CT p := π.CT p × Bool
    Encaps p ek s := do let (K, c) ← π.Encaps p ek s; return (K, c, false)
    Decaps p dk c := π.Decaps p dk c.1 }

theorem KEM.padded_correct {r s} : π.padded.Correct p r s ↔ π.Correct p r s := by
  simp only [Correct, Matches, bind_eq_pure, pure_inj, Prod.mk.injEq, Prod.exists, Prod.forall]
  exact ⟨fun h _ _ g _ _ e => h _ _ g _ _ _ ⟨_, _, e, rfl, rfl, rfl⟩,
    fun h _ _ g _ _ _ ⟨_, _, e, a, b, _⟩ => h _ _ g _ _ (a ▸ b ▸ e)⟩

open Composite in
/-- 4.6.3: with Equation 16 and such a second component, whatever the first component and the KDF are, an adversary
that submits the ciphertext with the other bit wins unless `K₁` happens to be `K₀`. -/
theorem keysOnly_not_CCA {π₁ π₂ : KEM} {K : Type} [DecidableEq K] {chosen} {KDF} {p : Subtype chosen}
    [DecidableEq (π₁.CT p.1.1)] [DecidableEq (π₂.CT p.1.2)] {r s} {K₀ K₁ : K} (b) (ne : K₁ ≠ K₀) :
    let C := kem (π₁ := π₁) (π₂ := π₂.padded) (.keysOnly chosen KDF)
    correctness C p r s = pure (K₀, K₀) →
      IND_CCA C p (fun _ (c₁, c₂, bit) K O => return K ≠ (← O (c₁, c₂, !bit))) r s K₁ b = pure true := by
  simp only [correctness, IND_CCA, bind_eq_pure, pure_inj, Prod.mk.injEq]
  rintro ⟨⟨ek, dk⟩, g, ⟨_, c₁, c₂, bit⟩, e, _, d, rfl, rfl⟩
  refine ⟨_, g, _, e, b, ⟨_, (if_no (by simp) ..).trans d, ?_⟩, by simp⟩
  cases b <;> simp [ne]

/-- 4.6.3: with Equation 15 and an injective interpretation, another ciphertext gives `H` another input. -/
theorem KeyCombine_input {encode : List Bits → Bits} (h : encode.Injective) {K₁ K₂ c₁ c₂ ek₁ ek₂ sep K₁' K₂' c₁' c₂'}
    (ne : (c₁, c₂) ≠ (c₁', c₂')) :
    encode [K₁, K₂, c₁, c₂, ek₁, ek₂, sep] ≠ encode [K₁', K₂', c₁', c₂', ek₁, ek₂, sep] :=
  fun e => ne (by have := h e; simp_all)

/-! ## 5 Examples -/

section
open Sp80056a
variable {L : Nat} (KDM : Option (Nat × Nat) → KeyDerivation L)

private theorem ECDH.matches {K : Fq} {D : Domain K} {s r k} (h : ECDH.generate D s r = pure k) : k.Matches := by
  cases r
  · exact ((ECC.extraRandomBits_eq_some_iff _).1 (Option.some.inj h)).2.1
  · exact ((ECC.testingCandidates_eq_some_iff _).1 h).2.1

/-- 5.1.1: ECDH-KEM is correct for all randomness. -/
theorem ECDH_KEM.correct (method p r s) : (ECDH_KEM KDM method).Correct p r s := by
  obtain ⟨_, _, -⟩ := table24_sound _ p.2
  intro ek dk hk K c he
  simp only [bind_eq_pure, pure_inj, Prod.mk.injEq] at hk he
  obtain ⟨static, g, rfl, rfl⟩ := hk
  obtain ⟨ephemeral, g', Q, v, K, e, rfl, rfl⟩ := he
  cases (ECC.Method.validate_matches .fully (ECDH.matches g)).symm.trans (Option.some.inj v)
  simpa only [onePassDH.agree _ (method p) (ECDH.matches g) (ECDH.matches g')] using e

/-- 5.1.1: with extra random bits, only the generator and the key-derivation method can fail. -/
theorem ECDH_KEM.succeeds (method p r s) (h : ∀ Q Z, (KDM Q Z).isSome) :
    ∃ K, correctness (ECDH_KEM KDM method) p (.inl (some r)) (.inl (some s)) = pure (K, K) := by
  obtain ⟨_, _, hn⟩ := table24_sound _ p.2
  have row := (by decide +kernel : ∀ r ∈ table24, ECC.strength r.1.2 = some r.2) _ p.2
  have pair (b) : ∃ k, ECDH.generate p.1.1.2 p.1.2 (.inl (some b)) = pure k := by
    have := (‹Domain.Valid p.1.1.2›).two_lt
    have := Nat.mod_lt (natOfBitsMsb b) (show 0 < p.1.1.2.n - 1 by omega)
    obtain ⟨Q, m⟩ := ECC.exists_matches p.1.1.2 (by simp [row]) ⟨natOfBitsMsb b % (p.1.1.2.n - 1) + 1, by omega⟩
    exact ⟨_, congrArg some ((ECC.extraRandomBits_eq_some_iff _).2 ⟨row, m, b, rfl, rfl⟩)⟩
  obtain ⟨⟨k, g⟩, k', g'⟩ := And.intro (pair r) (pair s)
  obtain ⟨Z, z⟩ := Option.ne_none_iff_exists'.1 (ECC.CDH_ne_none hn k'.d (ECDH.matches g))
  obtain ⟨K, e⟩ := Option.isSome_iff_exists.1 (h (Point.val (some k'.Q)) Z)
  have v : ECC.fullValidation _ _ = _ := ECC.Method.validate_matches .fully (ECDH.matches g)
  refine ⟨K, correct_iff.1 (correct KDM method p _ _) (Point.val (some k.Q)) k.d K (Point.val (some k'.Q))
    (by simp [g]) ?_⟩
  simp only [bind_eq_pure]
  exact ⟨k', g', k.Q, congrArg some v, K, congrArg some (by simp [onePassDH.U, z, e]), rfl⟩

/-- 3.2, 5.1.1: a key or ciphertext that is not a point of the curve is refused. -/
theorem ECDH_KEM.checked (method p) (Q : Option (Nat × Nat)) (h : ECC.partialValidation p.1.1.2 Q = none) (s dk x y) :
    (ECDH_KEM KDM method).Encaps p Q s ≠ pure x ∧ (ECDH_KEM KDM method).Decaps p dk Q ≠ pure y := by
  have full : ECC.fullValidation p.1.1.2 Q = none :=
    Option.eq_none_iff_forall_ne_some.2 fun P e => by simpa [h] using (ECC.fullValidation_eq_some_iff _).1 e
  have any : (method p).validate Q = none := by cases method p <;> assumption
  refine ⟨fun e => ?_, by simp only [onePassDH.V, any, Option.bind_eq_bind, Option.bind_some]; nofun⟩
  simp only [bind_eq_pure, full] at e
  obtain ⟨_, -, _, ⟨⟩, -⟩ := e

end

section
open Sp80056b
variable {R : Type} [Sub R] [Mul R] [Div R] [NatCast R] [Pow R Nat] [Sp80090b.Functions R] (s : Nat)
  (format : RSASVE.Format) {L : Nat}

/-- 5.1.2: RSASVE-KEM is correct if the primes are as FIPS 186-5 generates them, and the key has the length and the
exponent of the parameter set. -/
theorem RSASVE_KEM.correct (KDM : Bytes → Sp80056a.KeyDerivation L) (p m random) {primes : Primes}
    (h : primes.Sound p.1.1.1 p.2) : (RSASVE_KEM R s format KDM).Correct p (primes, m) random ∧
      ∀ ek dk, (RSASVE_KEM R s format KDM).KeyGen p (primes, m) = pure (ek, dk) → len ek.n = p.1.1.1 ∧ ek.e = p.2 := by
  have even : ∀ row ∈ table2, row.1 % 2 = 0 := by decide
  have good (ek dk) (hk : (RSASVE_KEM R s format KDM).KeyGen p (primes, m) = pure (ek, dk)) :
      len ek.n = p.1.1.1 ∧ ek.e = p.2 ∧ ∃ p q, KeyPair ek p q dk := by
    have := @rsakpg1_valid _ _ R _ _ _ _ _ _ s primes m (even _ p.1.2) ek h
    cases format <;> simp only [RSASVE.generate, map_eq_pure_bind, bind_eq_pure, pure_inj] at hk <;>
      obtain ⟨⟨_, K⟩, g, ⟨⟩⟩ := hk
    exacts [this.1 K g, this.2.1 K g, this.2.2 K g]
  refine ⟨fun ek dk hk K c he => ?_, fun ek dk hk => (good ek dk hk).imp_right And.left⟩
  obtain ⟨-, -, _, _, pair⟩ := good ek dk hk
  simp only [bind_eq_pure, pure_inj, Prod.mk.injEq, Prod.exists] at he ⊢
  obtain ⟨Z, C, g, K, e, rfl, rfl⟩ := he
  obtain ⟨Z', r, same⟩ := Option.map_eq_some_iff.1 ((RSASVE.RECOVER_eq_some pair).2 ⟨_, Z, C, g, rfl, rfl⟩)
  exact ⟨Z', congrArg some r, same ▸ e⟩

set_option exponentiation.threshold 1024 in
/-- 5.1.2: there are such primes, and they give a key pair. -/
theorem RSASVE_KEM.witness (KDM : Bytes → Sp80056a.KeyDerivation L) (m) : ∃ primes : Primes, primes.Sound 2048 65537 ∧
    ∃ pair, (RSASVE_KEM R 112 format KDM).KeyGen (⟨(2048, 112), .head _⟩, 65537) (primes, m) = pure pair := by
  obtain ⟨n, d, p, q, h⟩ := Fips186.KeyPair.witness
  obtain ⟨hp, hq, rfl, c, lt, hd⟩ := Fips186.keyPair_iff.1 h
  refine ⟨fun _ => some (some (p, q)), by rintro _ _ _ ⟨⟩; exact ⟨hp, hq, c⟩, ?_⟩
  let v : Values := ⟨⟨65537, by omega⟩, ⟨d, Nat.zero_lt_of_lt lt⟩, ⟨p, hp.pos⟩, ⟨q, hq.pos⟩, hp.two_le, hq.two_le⟩
  have g : rsakpg1 R 112 2048 65537 (fun _ => some (some (p, q))) = some (some v) := by
    have i := inv_eq_some.2 (hd.imp_right .symm)
    rw [rsakpg1, if_no (by simp [adequate, ES, table2]), dif_no (by decide), rsakpg1.repeat]
    simp only [Option.bind_eq_bind, Option.bind_some]
    split <;> rename_i e <;> cases i.symm.trans e
    rw [dif_no lt.not_ge]; rfl
  obtain ⟨⟨_, a, -⟩, ⟨_, b, -⟩, _, c, -⟩ := v.formats m (valid_iff_Fips186.1 h).1
  cases format <;> simp only [RSASVE.generate, rsakpg1_basic, rsakpg1_prime_factor, rsakpg1_crt, g, Option.map_eq_map,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, a, b, c] <;> exact ⟨_, rfl⟩

/-- 5.1.2, footnote 4: encapsulation and decapsulation are the actions of the parties in KAS1-basic, for a nonce
`NV` that both know. -/
theorem RSASVE_KEM.KAS1 (KDM : Bytes → Bytes → Sp80056a.KeyDerivation L) (NV p ek random dk C) :
    (RSASVE_KEM R s format (KDM · NV)).Encaps p ek random =
      (fun (C, K) => (K, C.toList)) <$> OptionT.mk (KAS1.U KDM ek (random _) (some NV)) ∧
    (RSASVE_KEM R s format (KDM · NV)).Decaps p dk C = .ofOption (KAS1.V KDM dk C NV) := by
  simp only [KAS1.U, KAS1.V]
  constructor
  · rcases RSASVE.GENERATE ek (random _) with _ | _ | ⟨Z, C⟩; iterate 2 rfl
    show Result.ofOption (KDM C NV Z) >>= _ = _ <$> OptionT.mk (some (KDM C NV Z >>= _))
    cases KDM C NV Z <;> rfl
  · cases RSASVE.RECOVER dk C <;> rfl

end

open Fips203 in
/-- 5.1.3: ML-KEM is correct for the randomness on which K-PKE decrypts correctly (FIPS 203, `Decrypt_Encrypt`). -/
theorem ML_KEM.correct (P : ML_KEM.ParamSets) (d z m : 𝔹 32)
    (h : ∀ ek dk K c, ML_KEM.KeyGen_internal (P := P) d z = some (ek, dk) →
      ML_KEM.Encaps_internal (P := P) ek m = some (K, c) → K_PKE.Decrypt (P := P) (slice dk 0 (384 * P.1.k)) c = m) :
    ML_KEM.Correct P (some d, some z) (some m) := by
  intro ek dk hk K c he
  have inner {α β : Type} {x : Option (α × β)} {y} (e : (x >>= fun a => some (some (a.1, a.2))) = some (some y)) :
      x = some y := by
    cases x <;> simp_all
  have checks := KeyGen_checks (P := P) (inner hk)
  simp only [checks.1, checks.2, ↓reduceDIte] at he ⊢
  exact congrArg (· >>= fun K => some (some K)) (Decaps_Encaps (P := P) (inner hk) (inner he)
    (h _ _ _ _ (inner hk) (inner he)))

open Fips203 in
/-- 5.1.3: there is such randomness. -/
theorem ML_KEM.witness : ∃ r s K, correctness ML_KEM ⟨ML_KEM_512, .head _⟩ r s = pure (K, K) := by
  obtain ⟨d, z, m, ek, dk, K, c, -, he, hd, g, e, f, -⟩ := correctness_witness
  refine ⟨(some d, some z), some m, K, ?_⟩
  simp only [correctness, bind_eq_pure]
  exact ⟨(ek, dk), g, (K, c), (dif_yes he ..).trans e, K,
    (dif_yes hd ..).trans (congrArg (· >>= fun K => some (some K)) f), rfl⟩

open Fips203 in
/-- 3.2, 5.1.3: keys that fail the checks of FIPS 203 are refused. -/
theorem ML_KEM.checked (P : ML_KEM.ParamSets) (ek m dk c) :
    (EncapsulationKeyCheck (P := P) ek.toList ≠ some ek → KEM.Encaps ML_KEM P ek m = failure) ∧
    (DecapsulationKeyCheck (P := P) dk.toList ≠ some dk → KEM.Decaps ML_KEM P dk c = failure) :=
  ⟨fun h => dif_no h .., fun h => dif_no h ..⟩

/-- 5.2.1. -/
theorem KD_PKE.correct {Ξ : (p : π.ParamSets) → Sym (π.K p)} {ek dk m s s' c} (h : π.Matches p ek dk s)
    (hΞ : ∀ K, (Ξ p).Correct K m s') (hc : (KD_PKE π Ξ).Encrypt p ek m (s, s') = pure c) :
    (KD_PKE π Ξ).Decrypt p dk c = pure m := by
  simp only [bind_eq_pure, pure_inj, Prod.exists] at hc
  obtain ⟨K, c, h₁, c', h₂, rfl⟩ := hc
  simp [h K c h₁, hΞ K c' h₂]

theorem Figure7.run_eq (Ξ : (p : π.ParamSets) → Sym (π.K p)) (m r s s') : Figure7.run π p (Ξ p) m r s s' =
    (KD_PKE π Ξ).KeyGen p r >>= fun (ek, dk) => (KD_PKE π Ξ).Encrypt p ek m (s, s') >>= (KD_PKE π Ξ).Decrypt p dk := by
  simp [Figure7.run]

/-- 5.2.2: the run succeeds with one key on both sides, and not with an invalid certificate or a rejected tag. -/
theorem Figure8.correct {C : Certificates (π.EK p)} {Tag : Type} {MAC : π.K p → π.CT p → Result Tag} {Ver}
    {dk cert s K c t} (hv : C.valid cert) (h : π.Matches p (C.key cert) dk s)
    (he : π.Encaps p (C.key cert) s = pure (K, c)) (ht : MAC K c = pure t) (hV : Ver K c t = pure true) :
    run π p C MAC Ver dk cert s = pure (K, K) := by
  simp [run, Bob₁, Alice, Bob₂, hv, he, h K c he, ht, hV]

theorem Figure8.checked {C : Certificates (π.EK p)} {Tag : Type} {MAC : π.K p → π.CT p → Result Tag} {Ver}
    {dk cert s KA KB} (h : run π p C MAC Ver dk cert s = pure (KA, KB)) :
    C.valid cert ∧ ∃ c t, π.Encaps p (C.key cert) s = pure (KB, c) ∧ π.Decaps p dk c = pure KA ∧
      MAC KA c = pure t ∧ Ver KB c t = pure true := by
  cases hv : C.valid cert <;> simp [run, Bob₁, Alice, Bob₂, hv, -bind_pure_comp] at h
  obtain ⟨c, e, d, t, h⟩ := h
  exact ⟨rfl, c, t, e, d, h⟩

section
variable {VK K' K'' : Type} {C : Certificates VK} {Sig : Signatures VK (Figure9.Transcript π p C)}
  {KDF : π.K p → Result (K' × K'')}

/-- 5.2.3. -/
theorem Figure9.correct {vk sk cert ek dk s s' σ c keys} (hv : C.valid cert ∧ C.key cert = vk)
    (h : π.Matches p ek dk s) (hσ : ∀ M σ, Sig.Sign sk M s' = pure σ → Sig.Ver vk σ M = pure true)
    (hB : Bob π p C Sig KDF vk sk cert ek s s' = pure ((σ, c), keys)) :
    Alice π p C Sig KDF ek dk cert σ c = pure keys := by
  simp only [Bob, bind_eq_pure, pure_inj, Prod.mk.injEq, Prod.exists] at hB
  obtain ⟨K, c, h₁, σ, h₂, a, b, h₃, ⟨rfl, rfl⟩, rfl⟩ := hB
  simp [Alice, hv, hσ _ _ h₂, h K c h₁, h₃]

theorem Figure9.run_correct {vk sk cert r ek dk s s' σ c keys} (hv : C.valid cert ∧ C.key cert = vk)
    (h : π.Correct p r s) (hσ : ∀ M σ, Sig.Sign sk M s' = pure σ → Sig.Ver vk σ M = pure true)
    (g : π.KeyGen p r = pure (ek, dk)) (hB : Bob π p C Sig KDF vk sk cert ek s s' = pure ((σ, c), keys)) :
    run π p C Sig KDF vk sk cert r s s' = pure (keys, keys) := by
  simp [run, g, hB, correct hv (h _ _ g) hσ hB]

theorem Figure9.checked {cert ek dk σ c keys} (h : Alice π p C Sig KDF ek dk cert σ c = pure keys) :
    C.valid cert ∧ Sig.Ver (C.key cert) σ (ek, p, C.key cert, c, cert) = pure true := by
  cases hv : C.valid cert <;> simp [Alice, hv] at h
  exact ⟨rfl, h.1⟩

end

/-- 5.2.4: the run succeeds with one key on both sides, and Alice sends nothing if the certificate is invalid. -/
theorem Figure10.correct {C : Certificates (π.EK p)} {Key : Type} {H : π.K p → π.K p → Result Key}
    {dkB cert r sB s ek cB dk KB K c k} (h : π.Correct p r s) (hB : π.Matches p (C.key cert) dkB sB)
    (a : Alice₁ π p C cert r sB = pure ((ek, cB), dk, KB)) (e : π.Encaps p ek s = pure (K, c)) (f : H K KB = pure k) :
    run π p C H dkB cert r sB s = pure (k, k) := by
  rw [run, a]
  cases hv : C.valid cert <;> simp [Alice₁, hv, -bind_pure_comp] at a
  simp [Bob, Alice₂, e, hB _ _ a.2, h _ _ a.1 _ _ e, f]

theorem Figure10.checked {C : Certificates (π.EK p)} {cert r sB x} (a : Alice₁ π p C cert r sB = pure x) :
    C.valid cert := by
  cases hv : C.valid cert <;> simp [Alice₁, hv] at a ⊢

section
variable {πA πB : KEM} {pA pB} {CA : Certificates (πA.EK pA)} {CB : Certificates (πB.EK pB)}

/-- 5.2.5: the same, for both parties. -/
theorem Figure11.correct {Key : Type} {H : π.K p → πA.K pA → πB.K pB → Result Key}
    {dkA certA dkB certB r sB s sA ek cB dk KB K c KA cA k} (hv : CA.valid certA)
    (h : π.Correct p r s) (hA : πA.Matches pA (CA.key certA) dkA sA) (hB : πB.Matches pB (CB.key certB) dkB sB)
    (a : Alice₁ π πB p pB CB certB r sB = pure ((ek, cB), dk, KB)) (e : π.Encaps p ek s = pure (K, c))
    (eA : πA.Encaps pA (CA.key certA) sA = pure (KA, cA)) (f : H K KA KB = pure k) :
    run π πA πB p pA pB CA CB H dkA certA dkB certB r sB s sA = pure (k, k) := by
  rw [run, a]
  cases hb : CB.valid certB <;> simp [Alice₁, hb, -bind_pure_comp] at a
  simp [Bob₁, Bob₂, Alice₂, hv, e, eA, hA _ _ eA, hB _ _ a.2, h _ _ a.1 _ _ e, f]

theorem Figure11.checked {certA certB r sB x ekA} : (Alice₁ π πB p pB CB certB r sB = pure x → CB.valid certB) ∧
    (Bob₁ πA pA CA certA = pure ekA ↔ CA.valid certA ∧ CA.key certA = ekA) := by
  cases ha : CA.valid certA <;> cases hb : CB.valid certB <;> simp [Alice₁, Bob₁, ha, hb]

end

/-- The hypotheses above can be met: each construction succeeds with the KEM of Example 1, AES-128-CMAC and components
that hide nothing. -/
theorem witness (r s m : Bits) (X : Vector Bool (128 + 8)) :
    let Ξ : Sym Bits := ⟨Bits, Bits, Unit, fun _ m _ => pure m, fun _ c => pure c⟩
    let C : Certificates Bits := ⟨Bits, fun _ => true, id⟩
    let Sig : Signatures Bits (Figure9.Transcript DoNotUse () C) :=
      ⟨Bits, Bits, Unit, fun sk _ _ => pure sk, fun vk σ _ => pure (σ = vk)⟩
    KeyAgreement.run DoNotUse () (pure <| · ++ ·) r r s m = pure (m ++ s, m ++ s) ∧
    correctness (Composite.kem (π₁ := DoNotUse) (π₂ := DoNotUse.padded) (.keysOnly (fun _ => True) fun _ a b =>
      pure (a ++ b))) ⟨((), ()), trivial⟩ (r, r) (s, m) = pure (s ++ m, s ++ m) ∧
    Figure5.run DoNotUse () (fun _ => pure X) ⟨AES_128_CMAC, 64, by decide⟩ m m m m r s =
      pure ((split X).2, (split X).2) ∧
    Figure6.run DoNotUse () Ξ pure (pure <| · ++ ·) r r m s () = pure (r ++ m) ∧
    Figure7.run DoNotUse () Ξ m r s () = pure m ∧
    Figure8.run DoNotUse () C (pure <| · ++ ·) (pure <| · ++ · = ·) r r s = pure (s, s) ∧
    Figure9.run DoNotUse () C Sig (fun K => pure (K, K)) m m m r s () = pure ((s, s), (s, s)) ∧
    Figure10.run DoNotUse () C (pure <| · ++ ·) r r r m s = pure (s ++ m, s ++ m) ∧
    Figure11.run DoNotUse DoNotUse DoNotUse () () () C C (pure <| · ++ · ++ ·) r r r r r m s r =
      pure (s ++ r ++ m, s ++ r ++ m) := by
  refine ⟨rfl, rfl, Figure5.run_correct (DoNotUse.correct ..).2 rfl rfl, ?_, rfl, ?_,
    Figure9.run_correct ⟨rfl, rfl⟩ (DoNotUse.correct ..).2 (by simp) rfl rfl, rfl, rfl⟩
  · exact Figure6.correct (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl) rfl
  · exact Figure8.correct rfl (fun _ _ h => by cases h; rfl) rfl rfl (by simp)

end Standards.Sp800227
