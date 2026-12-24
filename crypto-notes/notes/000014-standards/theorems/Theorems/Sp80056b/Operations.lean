import Theorems.Rfc8017.Encryption
import Theorems.Sp80056b.Keys

/-! Sections 7 to 9. The primitives and RSA-OAEP are those of RFC 8017 without the representatives 0, 1 and `n - 1`.
With valid key pairs, both parties obtain the same keying material. -/
namespace Standards.Sp80056b
open Rfc8017 (Positive PublicKey I2OSP OS2IP MGF1 RSAES_OAEP_ENCRYPT RSAES_OAEP_DECRYPT)
variable {P : PublicKey} {K : PrivateKey} {p q m c : ℕ}

/-! ## 7.1 -/

/-- 7.1.1. -/
theorem RSAEP_eq (P : PublicKey) (m : ℕ) :
    (RSAEP P m).map (·.val) = if 1 < m ∧ m < P.n - 1 then Rfc8017.RSAEP P m else none := by
  unfold RSAEP Rfc8017.RSAEP; split <;> simp_all; omega

/-- 7.1.2: the three formats of a valid private key give one function. -/
theorem RSADP_eq (h : KeyPair P p q K) (c : ℕ) :
    (RSADP K c).map (·.val) = if 1 < c ∧ c < P.n - 1 then some (c ^ K.exponent.val % P.n) else none := by
  rw [← h.valid.1]
  cases K with
  | basic K => simp only [RSADP, Basic.RSADP, powMod_eq]; split <;> simp_all [PrivateKey.exponent]
  | primeFactor K => simp only [RSADP, PrimeFactor.RSADP, powMod_eq]; split <;> simp_all [PrivateKey.exponent]
  | crt K =>
    obtain ⟨hn, -, rfl, rfl, h, hP, hQ, hI⟩ := h
    have odd := And.intro h.1.2.2.1.2 h.1.2.2.2.1.2
    obtain ⟨n, hp, hq, -, h⟩ := valid_iff.1 h
    obtain ⟨-, -, -, -, -, -, h⟩ := criteria_iff.1 h
    have key {r : ℕ} (hr : r.Prime) (two : 2 < r) (dvd : r - 1 ∣ (K.p.val - 1).lcm (K.q - 1)) :
        c ^ (K.d.val % (r - 1)) % r ≡ c ^ K.d.val [MOD r] := by
      have := Fact.mk hr
      have : K.d.val % (r - 1) ≠ 0 := fun z => by
        have := (Nat.dvd_mod_iff dvd).2 ((Nat.dvd_of_mod_eq_zero z).mul_right P.e)
        rw [← h, Nat.dvd_one] at this; omega
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_pow]
      conv_rhs => rw [← Nat.div_add_mod K.d (r - 1), pow_add, pow_mul]
      by_cases z : (c : ZMod r) = 0
      · simp [z, this]
      · simp [ZMod.pow_card_sub_one_eq_one z]
    have g := Rfc8017.garner (r := K.p) (t := K.qInv) (a := c ^ K.dP % K.p) (Nat.mod_lt (c ^ K.dQ) K.q.2)
    have e := g.2 (c ^ K.d.val) ((inv_eq_some.1 hI).2.symm.trans (Nat.mod_eq_of_lt hp.one_lt).symm)
      (hQ ▸ key hq (by have := hq.two_le; omega) (Nat.dvd_lcm_right ..))
      (hP ▸ key hp (by have := hp.two_le; omega) (Nat.dvd_lcm_left ..))
    rw [mul_comm K.q.val K.p, ← n, ← hn] at e
    simp only [RSADP, CRT.RSADP, powMod_eq]
    split
    · rfl
    · rw [Option.map_some, val_mod, ← Nat.cast_mul, ← Nat.cast_add, ← Int.natCast_mod,
        Int.toNat_natCast, e]
      exact (if_yes (not_not.1 ‹_›) ..).symm

private theorem range_iff {n e d : ℕ} (h : Valid n e d p q) (hm : m < n) :
    (1 < m ^ e % n ∧ m ^ e % n < n - 1) ↔ (1 < m ∧ m < n - 1) := by
  have inj {a b : ℕ} (ha : a < n) (hb : b < n) (e' : a ^ e % n = b ^ e % n) : a = b :=
    ((h.pow_pow a).1.symm.trans ((Nat.ModEq.pow d e').trans (h.pow_pow b).1)).eq_of_lt_of_lt ha hb
  obtain ⟨rfl, hp, hq, -, h⟩ := valid_iff.1 h
  have he := (criteria_iff.1 h).1
  simp only [inRange, decide_eq_true_eq] at he
  have := Nat.mul_le_mul hp.two_le hq.two_le
  generalize p * q = n at *
  have h0 : 0 ^ e % n = 0 := by rw [zero_pow (by omega), Nat.zero_mod]
  have h1 : 1 ^ e % n = 1 := by rw [one_pow, Nat.mod_eq_of_lt (by omega)]
  have h2 : (n - 1) ^ e % n = n - 1 := by
    rw [← Nat.mod_eq_of_lt (show n - 1 < n by omega), ← Nat.pow_mod]
    refine (ZMod.natCast_eq_natCast_iff ..).1 ?_
    rw [Nat.cast_pow, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one,
      (Nat.odd_iff.2 he.1).neg_one_pow]
  have := Nat.mod_lt (m ^ e) (show 0 < n by omega)
  have (x : ℕ) (hx : x < n) (h : x ^ e % n = x) : m ^ e % n = x ↔ m = x :=
    ⟨fun e => inj hm hx (e.trans h.symm), fun e => e ▸ e ▸ h⟩
  have := And.intro (this 0 (by omega) h0) (And.intro (this 1 (by omega) h1) (this _ (by omega) h2))
  omega

/-- 7.1.1: the range of the output. -/
theorem RSAEP_range (h : KeyPair P p q K) {c} (e : RSAEP P m = some c) : 1 < c.val ∧ c.val < P.n - 1 := by
  unfold RSAEP at e; split at e <;> cases e
  simpa only [powMod_eq] using (range_iff h.valid.2 (by omega)).2 (not_not.1 ‹_›)

/-- 7.1: RSADP is the inverse of RSAEP. -/
theorem RSADP_eq_some (h : KeyPair P p q K) :
    (RSADP K c).map (·.val) = some m ↔ (RSAEP P m).map (·.val) = some c := by
  have v := h.valid.2
  simp only [RSADP_eq h, RSAEP_eq, Rfc8017.RSAEP_eq, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨hc, rfl⟩
    have lt := Nat.mod_lt (c ^ K.exponent.val) P.n.2
    have e : (c ^ K.exponent.val % P.n) ^ P.e.val % P.n = c := by
      rw [← Nat.pow_mod]; exact Eq.trans (v.pow_pow c).2 (Nat.mod_eq_of_lt (by omega))
    exact ⟨(range_iff v lt).1 (by rwa [e]), lt, e⟩
  · rintro ⟨hm, lt, rfl⟩
    exact ⟨(range_iff v lt).2 hm, by rw [← Nat.pow_mod]; exact Eq.trans (v.pow_pow m).1 (Nat.mod_eq_of_lt lt)⟩

/-- 7.1.2: the range of the output. -/
theorem RSADP_range (h : KeyPair P p q K) {m} (e : RSADP K c = some m) : 1 < m.val ∧ m.val < P.n - 1 := by
  have := (RSADP_eq_some h).1 (congrArg _ e)
  rw [RSAEP_eq] at this
  exact (Option.ite_none_right_eq_some.1 this).1

private theorem bind_I2BS {n : ℕ} (x : Option (Fin n)) :
    (x.bind fun c => some (I2BS c _ (lt_nLen c))) = (x.map (·.val)).bind (I2OSP · (nLen n)) := by
  cases x with
  | none => rfl
  | some c => exact (I2BS_eq ..).symm

/-! ## 7.2.1 -/

/-- 7.2.1.2, step 2: the loop ends at the first string that is in the range or is not returned. -/
theorem RSASVE.GENERATE.loop_eq_some {n : ℕ} {random : ℕ → RBG (nLen n)} {i r} : loop n random i = some r ↔
    ∃ j, random (i + j) = r ∧ (∀ Z ∈ r, 1 < OS2IP Z.toList ∧ OS2IP Z.toList < n - 1) ∧
      ∀ k < j, ∃ Z ∈ random (i + k), ¬(1 < OS2IP Z.toList ∧ OS2IP Z.toList < n - 1) := by
  constructor
  · refine loop.partial_correctness n random (fun i r => ∃ j, random (i + j) = r ∧
      (∀ Z ∈ r, 1 < OS2IP Z.toList ∧ OS2IP Z.toList < n - 1) ∧
      ∀ k < j, ∃ Z ∈ random (i + k), ¬(1 < OS2IP Z.toList ∧ OS2IP Z.toList < n - 1)) ?_ i r
    intro _ ih i r h
    split at h
    · cases h; exact ⟨0, ‹_›, nofun, nofun⟩
    simp only [BS2I_eq] at h
    split at h
    · obtain ⟨j, e, hr, hj⟩ := ih _ _ h
      refine ⟨j + 1, by rwa [add_comm j, ← add_assoc], hr, fun | 0, _ => ⟨_, ‹_›, ‹_›⟩ | k + 1, hk => ?_⟩
      rw [add_comm k, ← add_assoc]; exact hj k (by omega)
    · cases h; exact ⟨0, ‹_›, by rintro _ ⟨⟩; exact not_not.1 ‹_›, nofun⟩
  · rintro ⟨j, rfl, hr, hj⟩
    induction j generalizing i with
    | zero => rw [loop]; split <;> simp_all [BS2I_eq]
    | succ j ih =>
      obtain ⟨Z, e, hZ⟩ := hj 0 (by omega)
      rw [add_comm j, ← add_assoc] at hr ⊢
      rw [loop, show random i = some Z from e]
      simp only [BS2I_eq, hZ, not_false_eq_true, ↓reduceIte]
      exact ih hr fun k hk => by rw [add_assoc, add_comm 1]; exact hj (k + 1) (by omega)

/-- 7.2.1.2: step 3 does not fail. -/
theorem RSASVE.GENERATE_eq {random} : GENERATE P random = (GENERATE.loop P.n random 0).map (·.map fun Z =>
    (Z, I2BS (OS2IP Z.toList ^ P.e.val % P.n) _ (lt_nLen ⟨_, Nat.mod_lt _ P.n.2⟩))) := by
  unfold GENERATE
  rcases e : GENERATE.loop P.n random 0 with _ | _ | Z
  iterate 2 rfl
  obtain ⟨_, -, h, -⟩ := GENERATE.loop_eq_some.1 e
  simp only [RSAEP, BS2I_eq, powMod_eq, Option.bind_eq_bind, Option.bind_some, h Z rfl]; rfl

/-- 7.2.1.3: a ciphertext gives `Z` exactly if it is generated with `Z`. -/
theorem RSASVE.RECOVER_eq_some (h : KeyPair P p q K) {C Z : Bytes} : (RECOVER K C).map (·.toList) = some Z ↔
    ∃ random Z' C', GENERATE P random = some (some (Z', C')) ∧ Z'.toList = Z ∧ C'.toList = C := by
  have hn := h.valid.1
  have key (Z' : Vector Byte (nLen P.n)) (C' : Vector Byte (nLen P.n)) : (∃ random, GENERATE P random =
      some (some (Z', C'))) ↔ (RSAEP P (OS2IP Z'.toList)).map (·.val) = some (OS2IP C'.toList) := by
    have := nLen_pos P.n
    simp only [GENERATE_eq, Option.map_eq_some_iff, RSAEP_eq, Rfc8017.RSAEP_eq, Option.ite_none_right_eq_some,
      Option.some.injEq]
    constructor
    · rintro ⟨_, _, e, _, rfl, ⟨⟩⟩
      obtain ⟨_, -, r, -⟩ := GENERATE.loop_eq_some.1 e
      exact ⟨r _ rfl, by have := r _ rfl; omega, (Rfc8017.I2OSP_eq_some.1 (I2BS_eq ..)).symm⟩
    · rintro ⟨r, -, e⟩
      refine ⟨fun _ => some Z', _, GENERATE.loop_eq_some.2 ⟨0, rfl, by rintro _ ⟨⟩; exact r, nofun⟩, _, rfl, ?_⟩
      rw [(I2BS_eq_iff (List.ne_nil_of_length_pos (by simpa))).2 ((BS2I_eq ..).trans e.symm)]
  simp only [RECOVER, Option.bind_eq_bind, Option.pure_def, bind_I2BS, BS2I_eq, Option.map_eq_some_iff (b := Z),
    Option.dite_none_left_eq_some, Option.bind_eq_some_iff, RSADP_eq_some h, Rfc8017.I2OSP_eq_some]
  generalize K.n = n at hn ⊢; subst hn
  constructor
  · rintro ⟨Z', ⟨l, _, e, rfl⟩, rfl⟩
    obtain ⟨random, e⟩ := (key Z' (Rfc8017.octets _ C (not_not.1 l))).2 e
    exact ⟨random, _, _, e, rfl, rfl⟩
  · rintro ⟨random, Z', C', e, rfl, rfl⟩
    exact ⟨Z', ⟨by simp, _, (key ..).1 ⟨_, e⟩, rfl⟩, rfl⟩

/-! ## 7.2.2 -/

private theorem T_eq (hash : Hash) (mgfSeed : Bytes) (h) :
    ∀ k hk, MGF.T hash mgfSeed k hk = MGF1.T hash mgfSeed h k
  | 0, _ => rfl
  | k + 1, hk => by simp [MGF1.T, MGF.T, T_eq hash mgfSeed h k (by omega), I2BS_eq k 4 (by omega), h]

/-- 7.2.2.2: MGF1 of RFC 8017, for a mask that is not empty. -/
theorem MGF_eq (hash : Hash) (mgfSeed : Bytes) {maskLen : ℕ} (h : 0 < maskLen) :
    MGF hash mgfSeed maskLen = MGF1 hash mgfSeed maskLen := by
  have := hash.sizes
  have : NeZero hash.L := ⟨by omega⟩
  unfold MGF MGF1
  dsimp only
  split_ifs <;> try first | rfl | omega
  · rw [T_eq]
  · generalize_proofs _ _ _ hk
    obtain ⟨k, e⟩ : ∃ k, ceilDiv maskLen hash.L = k + 1 := Nat.exists_eq_succ_of_ne_zero fun z => by
      have := le_ceilDiv_mul maskLen hash.L; simp [z] at this; omega
    have (k hk) (z : k ≠ 0) : MGF.T hash mgfSeed k hk = none := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
      simp [MGF.T, *]
    rw [this _ _ (by omega)]; rfl

/-- 7.2.2.2: for an empty mask the hash function is not called. -/
theorem MGF_zero (hash : Hash) (mgfSeed : Bytes) :
    MGF hash mgfSeed 0 = if mgfSeed.length < hash.max then some #v[] else none := by
  have := hash.sizes
  have : NeZero hash.L := ⟨by omega⟩
  have (k hk) (z : k = 0) : (MGF.T hash mgfSeed k hk).isSome := by subst z; rfl
  obtain ⟨T, e⟩ := Option.isSome_iff_exists.1 (this (ceilDiv 0 hash.L) (ceilDiv_le (by omega))
    (Nat.le_zero.1 (ceilDiv_le (by omega))))
  unfold MGF
  dsimp only
  split_ifs <;> try first | rfl | omega
  rw [e]; exact congrArg some (Vector.eq_empty ..)

variable {H hash : Hash} {A C M : Bytes}

/-- 7.2.2.3. -/
theorem RSA_OAEP.ENCRYPT_eq (h : KeyPair P p q K) (mgfSeed hA) : ENCRYPT H hash P M A mgfSeed hA =
    (RSAES_OAEP_ENCRYPT H (MGF1 hash) P M A mgfSeed).filter fun C =>
      1 < OS2IP C.toList ∧ OS2IP C.toList < P.n - 1 := by
  have key (em : ℕ) : ((RSAEP P em).map (·.val)).bind (I2OSP · (nLen P.n)) = ((Rfc8017.RSAEP P em).bind
      (I2OSP · (nLen P.n))).filter fun C => 1 < OS2IP C.toList ∧ OS2IP C.toList < P.n - 1 := by
    ext C
    simp only [RSAEP_eq, Rfc8017.RSAEP_eq, Option.bind_eq_some_iff, Option.filter_eq_some_iff,
      Option.ite_none_right_eq_some, Rfc8017.I2OSP_eq_some, Option.some.injEq, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨a, b, c⟩, d⟩ => ⟨⟨_, ⟨b, c⟩, d⟩, d ▸ c ▸ (range_iff h.valid.2 b).2 a⟩,
      fun ⟨⟨_, ⟨b, c⟩, d⟩, a⟩ => ⟨_, ⟨(range_iff h.valid.2 b).1 (c ▸ d ▸ a), b, c⟩, d⟩⟩
  simp only [ENCRYPT, RSAES_OAEP_ENCRYPT, BS2I_eq, Option.bind_eq_bind, Option.pure_def, bind_I2BS, key, hA,
    not_true, ↓reduceDIte]
  have bind {α β} (x : Option α) (f : α → Option β) (p) : (x.bind f).filter p = x.bind fun a => (f a).filter p := by
    cases x <;> rfl
  split <;> split <;> try first | contradiction | rfl
  simp only [MGF_eq hash _ H.sizes.1, MGF_eq hash _ (show 0 < nLen P.n - H.L - 1 by have := H.sizes; omega)]
  iterate 3 refine .trans (congrArg _ (funext fun _ => ?_)) (bind ..).symm
  rfl

private theorem flags {l : ℕ} (Y : Byte) (a b : Vector Byte l) (X : Bytes) :
    (let K : Option Bytes := if let 0x01 :: K := X then some K else none
     let last (flag : Bool) := if K.isNone then if True then none else K else if flag then none else K
     let next (flag : Bool) := if a ≠ b then last true else last flag
     if Y ≠ 0x00 then next true else next false) =
    if let 0x01 :: M := X then if b ≠ a ∨ Y ≠ 0x00 then none else pure M else none := by
  dsimp only; split <;> grind

/-- 7.2.2.4. -/
theorem RSA_OAEP.DECRYPT_eq (h : KeyPair P p q K) (hA) : DECRYPT H hash K C A hA =
    if 1 < OS2IP C ∧ OS2IP C < P.n - 1 then RSAES_OAEP_DECRYPT H (MGF1 hash) (.first P.n K.exponent) C A else none := by
  have key := RSADP_eq h (OS2IP C)
  rw [← h.valid.1] at key ⊢
  simp only [DECRYPT, RSAES_OAEP_DECRYPT, MGF_eq hash _ H.sizes.1,
    MGF_eq hash _ (show 0 < nLen K.n - H.L - 1 by have := H.sizes; have := hA.2.1; omega), BS2I_eq,
    Option.bind_eq_bind, hA.2.2, not_true, ↓reduceDIte, Rfc8017.RSADP_first, Rfc8017.toList_octets]
  by_cases r : 1 < OS2IP C ∧ OS2IP C < K.n - 1
  on_goal 2 => simp [r]
  rw [if_yes r] at key ⊢
  obtain ⟨em, e, e'⟩ := Option.map_eq_some_iff.1 key
  simp only [r, e, ← e', show OS2IP C < K.n by omega, and_self, not_true, ↓reduceIte, Option.bind_some]
  split
  · exact (if_yes ‹_› ..).symm
  refine .trans ?_ (if_no ‹_› ..).symm
  by_cases short : nLen K.n < 2 * H.L + 2
  · have {n} (X : Vector Byte n) (h : n ≤ H.L) : X.toList.drop H.L = [] := List.drop_of_length_le (by simpa)
    refine .trans ?_ (dif_yes short ..).symm
    simp [this _ (show nLen K.n - H.L - 1 ≤ H.L by omega)]
  refine .trans ?_ (dif_no short ..).symm
  refine .trans ?_ (congrFun (congrArg Option.bind (I2BS_eq _ _ (lt_nLen em))) _).symm
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
  exact flags ..

/-- 7.2.2.4: a ciphertext decrypts to `M` exactly if it is an encryption of `M`. -/
theorem RSA_OAEP.DECRYPT_eq_some (h : KeyPair P p q K) (hA : Admits H K A) : DECRYPT H hash K C A hA = some M ↔
    ∃ mgfSeed, (ENCRYPT H hash P M A mgfSeed hA.2.2).map (·.toList) = some C := by
  have pair : Rfc8017.KeyPair P (.first P.n K.exponent) := by
    have ⟨hn, v⟩ := h.valid
    have : 2041 ≤ len P.n := by have := hA.1; rw [hn] at this; unfold nLen ceilDiv at this; omega
    have ⟨a, b, c, d, e⟩ := v.1
    obtain ⟨-, hp, hq, -, h⟩ := valid_iff.1 v
    have gcd : P.e.val.gcd ((p - 1).lcm (q - 1)) = 1 := (of_decide_eq_true h).2.2.2.2.1
    obtain ⟨he, -, -, -, -, ⟨-, lt⟩, h⟩ := criteria_iff.1 h
    simp only [inRange, decide_eq_true_eq] at he
    have l : Rfc8017.lambda [p, q] = (p - 1).lcm (q - 1) := by simp [Rfc8017.lambda]
    have : 2 ^ 256 ≤ P.n.val := (Nat.le_log2 P.n.2.ne').1 (by unfold len at this; omega)
    have : (p - 1).lcm (q - 1) ≤ p * q := (Nat.lcm_le_mul (by have := hp.two_le; omega)
      (by have := hq.two_le; omega)).trans (Nat.mul_le_mul (by omega) (by omega))
    exact ⟨[p, q], ⟨⟨by simp, by simp [b], by simp [c, d], by simp [a]⟩, by omega, by omega, l ▸ gcd⟩, rfl, by omega,
      Rfc8017.congruent_one.2 (by
        rw [l, mul_comm]; exact h.symm.trans (Nat.mod_eq_of_lt (h.trans_lt (Nat.mod_lt _ (by omega)))).symm)⟩
  simp only [DECRYPT_eq h, ENCRYPT_eq h, Option.ite_none_right_eq_some, Rfc8017.RSAES_OAEP_DECRYPT_eq_some pair]
  constructor
  · rintro ⟨r, s, e⟩
    obtain ⟨C, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨s, congrArg _ (Option.filter_eq_some_iff.2 ⟨e', decide_eq_true r⟩)⟩
  · rintro ⟨s, e⟩
    obtain ⟨C, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact have ⟨e, r⟩ := Option.filter_eq_some_iff.1 e'; ⟨of_decide_eq_true r, s, congrArg _ e⟩

/-- 7.2.2: the length of the keying material that RSA-OAEP can process. -/
theorem RSA_OAEP.length_le {mgfSeed hA C} (e : ENCRYPT H hash P M A mgfSeed hA = some C) :
    M.length + 2 * H.L + 2 ≤ nLen P.n := by
  by_contra c
  simp [ENCRYPT, show (nLen P.n : ℤ) - 2 * H.L - 2 < M.length by omega] at e

/-- 7.2.2.4, 1a: approved hash functions leave room. -/
theorem RSA_OAEP.admits (h : nLen K.n ≥ 256) (hL : H.L ≤ 64) (hA : A.length < H.max) : Admits H K A :=
  ⟨h, by omega, hA⟩

/-! ## 8, 9 -/

variable {L : ℕ} {PU PV : PublicKey} {KU KV : PrivateKey} {p' q' : ℕ}

private theorem recover (h : KeyPair P p q K) {random Z C} (e : RSASVE.GENERATE P random = some (some (Z, C))) :
    ∃ Z', RSASVE.RECOVER K C = some Z' ∧ Z'.toList = Z.toList :=
  Option.map_eq_some_iff.1 ((RSASVE.RECOVER_eq_some h).2 ⟨_, _, _, e, rfl, rfl⟩)

/-- Figure 6. -/
theorem KAS1.agree (KDM : Bytes → Bytes → Sp80056a.KeyDerivation L) (h : KeyPair PV p q KV) {random Z C}
    (e : RSASVE.GENERATE PV random = some (some (Z, C))) (NV : Bytes) :
    U KDM PV random (some NV) = some ((C, ·) <$> KDM C NV Z) ∧ V KDM KV C NV = KDM C NV Z := by
  obtain ⟨_, e₁, e₂⟩ := recover h e
  refine ⟨?_, by simp [V, e₁, e₂]⟩
  simp only [U, e, Option.bind_eq_bind, Option.bind_some]; cases KDM C NV Z <;> rfl

/-- Figure 8. -/
theorem KAS2.agree (KDM : Bytes → Bytes → Sp80056a.KeyDerivation L) (hU : KeyPair PU p q KU)
    (hV : KeyPair PV p' q' KV)
    {randomU randomV ZU CU ZV CV} (eU : RSASVE.GENERATE PV randomU = some (some (ZU, CU)))
    (eV : RSASVE.GENERATE PU randomV = some (some (ZV, CV))) :
    U KDM KU PV randomU (some CV) = some ((CU, ·) <$> KDM CU CV (ZU ++ ZV)) ∧
    V KDM KV PU randomV CU = some ((CV, ·) <$> KDM CU CV (ZU ++ ZV)) := by
  obtain ⟨_, e₁, e₂⟩ := recover hV eU
  obtain ⟨_, e₃, e₄⟩ := recover hU eV
  refine ⟨?_, by simp [V, eV, e₁, e₂]⟩
  simp only [U, eU, e₃, e₄, Option.bind_eq_bind, Option.bind_some, Vector.toList_append]
  cases KDM CU CV (ZU.toList ++ ZV.toList) <;> rfl

/-- Figure 12. -/
theorem KTS_OAEP.agree (h : KeyPair PV p q KV) (hA : RSA_OAEP.Admits H KV A) {mgfSeed C}
    (e : U H hash PV M A mgfSeed hA.2.2 = some C) : V H hash KV C A hA = some M :=
  (RSA_OAEP.DECRYPT_eq_some h hA).2 ⟨mgfSeed, congrArg _ e⟩

section
open Sp80056a (KC_1_U KC_1_V KC_2_U KC_2_V)
open Sp80056c (bits)
variable {IDU IDV : Bits} (NV C CU CV : Bytes) (t : Bits)

/-- 5.6.1: for a text in bytes, the format of SP 800-56A. -/
theorem MacData_eq (s a b) (t : Bytes) (h) :
    MacData s IDU IDV a b (bits t) h = Sp80056a.MacData s IDU IDV (bits a) (bits b) t := rfl

/-- 8.2.3.2. -/
theorem KAS1.MacDataV_eq (h) : MacDataV IDU IDV NV C t h = MacData KC_1_V IDV IDU NV C t h := rfl

/-- 8.3.3. -/
theorem KAS2.eq (h) : unilateralV IDU IDV CU CV t h = MacData KC_1_V IDV IDU CV CU t h.2 ∧
    unilateralU IDU IDV CU CV t h = MacData KC_1_U IDU IDV CU CV t h.1 ∧
    bilateralV IDU IDV CU CV t h = MacData KC_2_V IDV IDU CV CU t h.2 ∧
    bilateralU IDU IDV CU CV t h = MacData KC_2_U IDU IDV CU CV t h.1 := ⟨rfl, rfl, rfl, rfl⟩

/-- 9.2.4.2. -/
theorem KTS_OAEP.MacDataV_eq (h) : MacDataV IDU IDV C t h = MacData KC_1_V IDV IDU [] C t h := rfl

/-- 9.2.4.1: `MacKey` is the first `MacKeyLen` bytes, and `KeyData` the rest. -/
theorem KTS_OAEP.parse_keyingMaterial (MacKeyLen : ℕ) (K : Bytes) (h) :
    (Sp80056a.parse (keyingMaterial MacKeyLen K h)).1.toList = bits (K.take MacKeyLen) ∧
    (Sp80056a.parse (keyingMaterial MacKeyLen K h)).2.toList = bits (K.drop MacKeyLen) := by
  have : (keyingMaterial MacKeyLen K h).toList = bits K := List.take_of_length_le (by simp; omega)
  simp only [Sp80056a.parse, MSB, LSB, toList_first, this, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, true_and]
  rw [List.take_of_length_le (by simp)]; congr 1; simp; omega

/-- 5.6.1, step 4: the recipient accepts the provider's tag for the same values, and no other. -/
theorem receive_eq_some {μ} (M : Sp80056a.MACAlgorithm μ) (n) (DKM : Vector Bool (μ + L)) (X tag h KeyData) :
    receive M n DKM X tag h = some KeyData ↔ tag = provide M n DKM X h ∧ KeyData = (Sp80056a.parse DKM).2 := by
  simp [Sp80056a.receive, Sp80056a.provide, Sp80056a.verifyMacTag, eq_comm]

variable {μ : ℕ} {M : Sp80056a.MACAlgorithm μ} {n : ℕ} {KDM : Bytes → Bytes → Sp80056a.KeyDerivation (μ + L)}

/-- Figure 7: if party U obtains keying material, party V obtains the same, and U accepts the tag of V. -/
theorem KAS1.confirmed (h : KeyPair PV p q KV) {random C DKM} (e : U KDM PV random (some NV) = some (some (C, DKM)))
    (hV hM) : V KDM KV C NV = some DKM ∧ receive M n DKM (MacDataV IDU IDV NV C t hV)
      (provide M n DKM (MacDataV IDU IDV NV C t hV) hM) hM = some (Sp80056a.parse DKM).2 := by
  rcases g : RSASVE.GENERATE PV random with _ | _ | ⟨Z, C'⟩
  iterate 2 simp [U, g] at e
  have ⟨a, b⟩ := agree KDM h g NV
  obtain ⟨_, k, ⟨⟩⟩ := Option.map_eq_some_iff.1 (Option.some.inj (a.symm.trans e))
  exact ⟨b.trans k, (receive_eq_some ..).2 ⟨rfl, rfl⟩⟩

/-- Figures 9 to 11: parties that receive each other's ciphertexts obtain the same keying material, so that each
accepts the tag of the other on any of the four formats. -/
theorem KAS2.confirmed (hU : KeyPair PU p q KU) (hV : KeyPair PV p' q' KV) {randomU randomV CU CV DKMU DKMV}
    (eU : U KDM KU PV randomU (some CV.toList) = some (some (CU, DKMU)))
    (eV : V KDM KV PU randomV CU.toList = some (some (CV, DKMV))) (X hM) : DKMU = DKMV ∧
      receive M n DKMU X (provide M n DKMV X hM) hM = some (Sp80056a.parse DKMU).2 ∧
      receive M n DKMV X (provide M n DKMU X hM) hM = some (Sp80056a.parse DKMV).2 := by
  rcases gU : RSASVE.GENERATE PV randomU with _ | _ | ⟨ZU, CU'⟩
  iterate 2 simp [U, gU] at eU
  obtain rfl : CU' = CU := by simp [U, gU, Option.bind_eq_some_iff] at eU; grind
  obtain ⟨_, r, -⟩ := recover hV gU
  rcases gV : RSASVE.GENERATE PU randomV with _ | _ | ⟨ZV, CV'⟩
  iterate 2 simp [V, r, gV] at eV
  obtain rfl : CV' = CV := by simp [V, r, gV] at eV; grind
  have ⟨a, b⟩ := agree KDM hU hV gU gV
  obtain ⟨_, k, ⟨⟩⟩ := Option.map_eq_some_iff.1 (Option.some.inj (a.symm.trans eU))
  obtain ⟨_, k', ⟨⟩⟩ := Option.map_eq_some_iff.1 (Option.some.inj (b.symm.trans eV))
  cases k.symm.trans k'
  exact ⟨rfl, (receive_eq_some ..).2 ⟨rfl, rfl⟩, (receive_eq_some ..).2 ⟨rfl, rfl⟩⟩

/-- Figure 13: party V obtains the keying material, and U accepts the tag of V. -/
theorem KTS_OAEP.confirmed {MacKeyLen} {M : Sp80056a.MACAlgorithm (8 * MacKeyLen)} {K : Bytes} (h : KeyPair PV p q KV)
    (hA : RSA_OAEP.Admits H KV A) {mgfSeed C} (e : U H hash PV K A mgfSeed hA.2.2 = some C) (hK hV hM) :
    V H hash KV C A hA = some K ∧ (receive M n (keyingMaterial MacKeyLen K hK) (MacDataV IDU IDV C t hV)
      (provide M n (keyingMaterial MacKeyLen K hK) (MacDataV IDU IDV C t hV) hM) hM).map (·.toList) =
        some (bits (K.drop MacKeyLen)) :=
  ⟨agree h hA e, by rw [(receive_eq_some ..).2 ⟨rfl, rfl⟩, Option.map_some, (parse_keyingMaterial ..).2]⟩

end

/-- The hypotheses of the theorems on the schemes hold together, with SHA-256. Of four messages, at most three have
one of the excluded ciphertexts. -/
theorem witness_schemes : let H := Fips180.SHA256.bytes; ∃ P p q K, KeyPair P p q K ∧
    (∃ random x, RSASVE.GENERATE P random = some (some x)) ∧
    ∃ hA : RSA_OAEP.Admits H K [], ∃ M mgfSeed C, RSA_OAEP.ENCRYPT H H P M [] mgfSeed hA.2.2 = some C := by
  intro H
  obtain ⟨P, p, q, K, -, -, l, -, h, -⟩ := KeyPair.witness
  have k : nLen P.n = 256 := by rw [nLen, l]; rfl
  have big : 2 ^ 2 ≤ P.n.val := (Nat.le_log2 P.n.2.ne').1 (by unfold len at l; omega)
  have two : 2 ^ (8 * nLen P.n) > 2 := lt_nLen (⟨2, by omega⟩ : Fin P.n)
  have loop : RSASVE.GENERATE.loop P.n (fun _ => some (I2BS 2 _ two)) 0 = some (some (I2BS 2 _ two)) :=
    RSASVE.GENERATE.loop_eq_some.2 ⟨0, rfl, by rintro _ ⟨⟩; rw [Rfc8017.I2OSP_eq_some.1 (I2BS_eq ..)]; omega, nofun⟩
  refine ⟨P, p, q, _, h, ⟨_, _, by rw [RSASVE.GENERATE_eq, loop]; rfl⟩,
    RSA_OAEP.admits (by rw [h.valid.1, k]) (by decide) (by decide), ?_⟩
  by_contra! c
  replace k : Rfc8017.k P.n = 256 := k
  have sizes : H.L = 32 ∧ 260 < H.max := by decide
  have pair := (valid_iff_Fips186.2 ⟨h.valid.2, l, le_rfl⟩).rfc8017
  have each (b : Byte) : ∃ C : Vector Byte (nLen P.n), RSAES_OAEP_DECRYPT H (MGF1 H) (.first P.n K.d) C [] = some [b] ∧
      (OS2IP C.toList = 0 ∨ OS2IP C.toList = 1 ∨ OS2IP C.toList = P.n - 1) := by
    obtain ⟨C, e⟩ := Option.isSome_iff_exists.1 ((Rfc8017.RSAES_OAEP_ENCRYPT_isSome (Hash := H) (P := P) (M := [b])
      (L := []) (MGF := MGF1 H) (seed := .replicate _ 0) fun _ _ _ _ => Rfc8017.MGF1_isSome.2 (by omega)).2
      (by simp; omega))
    have := c [b] (some (.replicate _ 0)) C
    rw [RSA_OAEP.ENCRYPT_eq h, e] at this
    refine ⟨C, (Rfc8017.RSAES_OAEP_DECRYPT_eq_some pair).2 ⟨_, congrArg _ e⟩, ?_⟩
    have lt : OS2IP C.toList < P.n := by
      simp only [RSAES_OAEP_ENCRYPT, Option.bind_eq_bind, Option.dite_none_left_eq_some, Option.bind_eq_some_iff,
        Rfc8017.RSAEP_eq, Option.ite_none_right_eq_some, Rfc8017.I2OSP_eq_some, Option.some.injEq] at e
      obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, rfl⟩, e⟩ := e
      exact e ▸ Nat.mod_lt _ P.n.2
    have : ¬(1 < OS2IP C.toList ∧ OS2IP C.toList < P.n - 1) := fun r => this (Option.filter_eq_some_iff.2
      ⟨rfl, decide_eq_true r⟩)
    exact (by omega : OS2IP C.toList = 0 ∨ OS2IP C.toList = 1 ∨ OS2IP C.toList = P.n - 1)
  choose C dec range using each
  have inj {a b} (e : OS2IP (C a).toList = OS2IP (C b).toList) : a = b := by
    have : C a = C b := Option.some.inj ((Rfc8017.I2OSP_eq_some.2 e).symm.trans (Rfc8017.I2OSP_eq_some.2 rfl))
    exact List.singleton_inj.1 (Option.some.inj ((dec a).symm.trans (this ▸ dec b)))
  have ne (a b) (h : a ≠ b) := mt (@inj a b) h
  have := And.intro (And.intro (ne 0 1 (by decide)) (ne 0 2 (by decide))) (And.intro (ne 0 3 (by decide))
    (And.intro (ne 1 2 (by decide)) (And.intro (ne 1 3 (by decide)) (ne 2 3 (by decide)))))
  have := range 0; have := range 1; have := range 2; have := range 3
  omega

/-! ## The lists of schemes -/

/-- 5.6.1: a party can be the provider exactly if a scheme of the family has it so. -/
theorem Family.unilateral_iff (f : Family) (P) : f.unilateral P ↔ ∃ s : Scheme, s.family = f ∧ s.provider P := by
  refine ⟨fun h => ?_, fun ⟨s, e, h⟩ => ?_⟩
  · cases f <;> cases P <;> first
      | contradiction
      | exact ⟨.KAS1_Party_V_confirmation, rfl, rfl⟩
      | exact ⟨.KAS2_bilateral_confirmation, rfl, rfl⟩
      | exact ⟨.KTS_OAEP_Party_V_confirmation, rfl, rfl⟩
  · subst e; cases s <;> cases P <;> first | contradiction | rfl

/-- 5.6.2. -/
theorem Family.bilateral_iff (f : Family) : f.bilateral ↔ f = .KAS2 := by cases f <;> simp [bilateral, keyPair]

/-- 6.4.2.3.2: the claimed owner is the provider. -/
theorem Scheme.assures_eq (s : Scheme) (P) : s.assures P = s.provider P := by cases s <;> cases P <;> rfl

/-- 10.4: KC presupposes IKA, and a party obtains it if the other can be the provider. -/
theorem table3_KC (f : Family) : table3 f .KC ⊆ table3 f .IKA ∧
    (.U ∈ table3 f .KC ↔ f.unilateral .V) ∧ (.V ∈ table3 f .KC ↔ f.unilateral .U) := by
  cases f <;> simp [table3, Family.unilateral, Family.keyPair]

end Standards.Sp80056b
