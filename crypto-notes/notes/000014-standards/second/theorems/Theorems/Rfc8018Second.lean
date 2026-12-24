import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Standards.Fips197.Lemmas
import Standards.Rfc8018Second

/-! # RFC 8018, second text: the definitions as mathematics, and in the words of the steps -/
namespace Standards.Rfc8018Second
variable {α Key : Type} {n k : Nat}

/-! ## 2 and 4.2 Strings and iteration -/

theorem toList_substring (X : Bytes) (i j h) : (substring X i j h).toList = (X.take (j + 1)).drop i :=
  List.ext_getElem (by simp; omega) (by simp [substring])

theorem repeat_eq (f : α → α) (n : Nat) (x : α) : Nat.repeat f n x = f^[n] x := by
  induction n <;> simp_all [Nat.repeat, Function.iterate_succ_apply', -Function.iterate_succ]

theorem getElem_orbit (f : α → α) (x : α) (j : Nat) (h : j < n + 1) : (orbit f x n)[j] = f^[j] x := by
  have (j : Nat) (x : α) : (List.replicate j ()).foldl (fun y _ => f y) x = f^[j] x := by
    induction j generalizing x <;> simp_all [List.replicate_succ]
  simp [orbit, List.getElem_scanl, this, show min j n = j by omega]

theorem toList_orbit (f : α → α) (x : α) : (orbit f x n).toList = (List.range (n + 1)).map (f^[·] x) :=
  List.ext_getElem (by simp) fun j h _ => by simp [getElem_orbit]

theorem toList_flatten (X : Vector (Vector α k) n) : X.flatten.toList = X.toList.flatMap (·.toList) := by
  obtain ⟨⟨X⟩, rfl⟩ := X; simp [Vector.flatten, List.flatMap]; rfl

/-- A string as a vector over GF(2). -/
def gf2 (X : Vector Byte n) : Fin n → Fin 8 → ZMod 2 := fun a b => if X[a][b] then 1 else 0

theorem getElem_xor (X Y : Vector Byte n) (i : Nat) (h : i < n) : (X ^^^ Y)[i] = X[i] ^^^ Y[i] :=
  Vector.getElem_zipWith ..

theorem gf2_xor (X Y : Vector Byte n) : gf2 (X ^^^ Y) = gf2 X + gf2 Y := by
  ext a b; simp only [gf2, Fin.getElem_fin, getElem_xor, BitVec.getElem_xor, Pi.add_apply]
  cases X[a.val][b.val] <;> cases Y[a.val][b.val] <;> decide

theorem gf2_zero : gf2 (Vector.replicate n (0 : Byte)) = 0 := by ext; simp [gf2]

theorem gf2_injective : Function.Injective (gf2 (n := n)) := fun X Y e => by
  ext a ha b hb
  have := congrFun (congrFun e ⟨a, ha⟩) ⟨b, hb⟩
  simp only [gf2, Fin.getElem_fin] at this
  revert this; cases X[a][b] <;> cases Y[a][b] <;> decide

/-! ## 5 Key derivation functions -/

/-- 5.1 for any sequence `T` that satisfies the equations of step 2. -/
theorem PBKDF1_steps (Hash : Hash) (P S : Bytes) (c dkLen : Positive) (h : (P ++ S).length < Hash.max)
    (T : ℕ → Vector Byte Hash.L) (first : T 1 = Hash (P ++ S) h)
    (next : ∀ j ≥ 1, T (j + 1) = Hash (T j) (by have := Hash.sizes; bound)) :
    (·.toList) <$> PBKDF1 Hash P S c dkLen =
      if dkLen > Hash.L then throw .derivedKeyTooLong else pure ((T c).toList.take dkLen) := by
  have (j : Nat) : (Nat.repeat (rehash Hash) (j + 1) ⟨P ++ S, h⟩).1 = (T (j + 1)).toList := by
    induction j with
    | zero => simp [Nat.repeat, rehash, first]
    | succ j ih => rw [next _ (by omega), Nat.repeat, rehash]; simp only [ih]
  obtain ⟨_ | c, hc⟩ := c
  · omega
  · have := dkLen.2
    unfold PBKDF1; split
    · rfl
    · simp [*, -List.length_append]
      simp [Vector.toList_cast, toList_substring, show dkLen.val - 1 + 1 = dkLen by omega]

theorem natOfBytesBE_INT (i : Fin (2 ^ 32)) : natOfBytesBE (INT i) = i := by
  have := i.isLt
  rw [natOfBytesBE, INT, Vector.toList_ofFn]
  simp [natOfBytesLE, List.ofFn_succ, Fin.rev]; omega

/-- 5.2, step 3, for any sequence `U` that satisfies its equations. -/
theorem PRF.gf2_sum (PRF : PRF) (g X) (c : Positive) (U : ℕ → Vector Byte PRF.hLen) (first : U 1 = g X)
    (next : ∀ j ≥ 1, U (j + 1) = g ⟨U j, by have := PRF.closed; bound⟩) :
    gf2 (PRF.sum g X c) = ∑ j ∈ Finset.Icc 1 c.val, gf2 (U j) := by
  obtain ⟨_ | c, hc⟩ := c
  · omega
  have hU (j : Nat) : (fun U : Vector Byte PRF.hLen => g ⟨U, by have := PRF.closed; bound⟩)^[j] (g X) = U (1 + j) := by
    induction j with
    | zero => exact first.symm
    | succ j ih => rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, next _ (by omega)]
  have fold (L : List (Vector Byte PRF.hLen)) (T) : gf2 (L.foldl (· ^^^ ·) T) = gf2 T + (L.map gf2).sum := by
    induction L generalizing T <;> simp_all [gf2_xor, add_assoc]
  rw [sum, ← Vector.foldl_toList, fold, gf2_zero, zero_add, toList_orbit, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp only [hU, List.map_map]; rfl

/-- 5.2: `F (P, S, c, i)`. -/
def PRF.F (PRF : PRF) (g : {X : Bytes // X.length < PRF.max} → Vector Byte PRF.hLen) (S : Bytes)
    (h : S.length + 4 < PRF.max) (c : Positive) (i : ℕ) : Vector Byte PRF.hLen :=
  PRF.sum g ⟨S ++ INT (.ofNat _ i), by simpa⟩ c

theorem ceilDiv_eq (m n : Nat) [NeZero n] : ceilDiv m n = ⌈(m / n : ℚ)⌉₊ := by
  have := Nat.pos_of_neZero n
  refine le_antisymm (ceilDiv_le ?_) (Nat.ceil_le.2 ?_)
  · have := Nat.le_ceil (m / n : ℚ)
    rw [div_le_iff₀ (by exact_mod_cast ‹0 < n›)] at this; exact_mod_cast this
  · rw [div_le_iff₀ (by exact_mod_cast this)]; exact_mod_cast le_ceilDiv_mul m n

/-- The key is the beginning of `T_1 || … || T_l`, and of any longer such string. -/
theorem PBKDF2_eq (PRF : PRF) {P S : Bytes} {g} (hP : PRF.key P = some g) (hS : S.length + 4 < PRF.max)
    (c dkLen : Positive) (h : dkLen.val ≤ (2 ^ 32 - 1) * PRF.hLen) (l : Nat) (hl : dkLen ≤ l * PRF.hLen) :
    (·.toList) <$> PBKDF2 PRF P S c dkLen =
      pure (((List.range l).flatMap fun i => (PRF.F g S hS c (i + 1)).toList).take dkLen) := by
  have e : ((List.range l).flatMap fun i => (PRF.F g S hS c (i + 1)).toList) =
      (Vector.ofFn fun i : Fin l => PRF.F g S hS c (i + 1)).flatten.toList := by
    simp [toList_flatten, List.flatMap, Vector.toList_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      Function.comp_def]
  rw [e, PBKDF2, dif_no (by omega), hP]
  cases Nat.decLt (S.length + 4) PRF.max with
  | isFalse => contradiction
  | isTrue =>
    refine congrArg Except.ok (List.ext_getElem
      (by rw [List.length_take, Vector.length_toList, Vector.length_toList]; omega) fun a ha _ => ?_)
    have : a / PRF.hLen < 2 ^ 32 - 1 := Nat.div_lt_of_lt_mul (by simp at ha; rw [Nat.mul_comm]; omega)
    simp [Rfc8018Second.PRF.F, Fin.ofNat, Nat.mod_eq_of_lt (show a / PRF.hLen + 1 < 4294967296 by omega)]

/-- 5.2, steps 2 and 4. -/
theorem PBKDF2_steps (PRF : PRF) {P S : Bytes} {g} (hP : PRF.key P = some g) (hS : S.length + 4 < PRF.max)
    (c dkLen : Positive) :
    let l := ⌈(dkLen / PRF.hLen : ℚ)⌉₊
    let r := dkLen - (l - 1) * PRF.hLen
    let T (i : ℕ) := (PRF.F g S hS c i).toList
    (·.toList) <$> PBKDF2 PRF P S c dkLen =
      if dkLen.val > (2 ^ 32 - 1) * PRF.hLen then throw .derivedKeyTooLong
      else pure ((List.range' 1 (l - 1)).flatMap T ++ (T l).take r) := by
  intro l r T
  split
  next h => rw [PBKDF2, dif_yes h]; rfl
  next h =>
    have hl := le_ceilDiv_mul dkLen PRF.hLen
    have hl' : ¬ dkLen ≤ (l - 1) * PRF.hLen ∨ l = 0 := by
      by_contra hn; have := ceilDiv_le (Classical.not_not.1 (not_or.1 hn).1); rw [ceilDiv_eq] at this; omega
    rw [ceilDiv_eq] at hl
    have := dkLen.2
    obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := ⟨l - 1, by by_contra; rw [show ⌈_⌉₊ = 0 from show l = 0 by omega] at hl; omega⟩
    rw [PBKDF2_eq PRF hP hS c dkLen (by omega) l hl]
    simp only [r, hm, List.range_succ, List.flatMap_append, List.range'_eq_map_range, List.flatMap_map] at *
    rw [List.take_append, List.take_of_length_le (by simp [List.length_flatMap] at *; omega)]
    simp [List.length_flatMap, T, Nat.add_comm 1]

theorem PBKDF2_undefined (PRF : PRF) (P S : Bytes) (c dkLen : Positive) :
    PBKDF2 PRF P S c dkLen = throw .undefined ↔
      dkLen.val ≤ (2 ^ 32 - 1) * PRF.hLen ∧ (PRF.key P = none ∨ PRF.max ≤ S.length + 4) := by
  unfold PBKDF2; split
  · exact ⟨nofun, by omega⟩
  · split
    next hP h _ => exact ⟨nofun, by simp_all⟩
    next hn =>
      refine ⟨fun _ => ⟨by omega, ?_⟩, fun _ => rfl⟩
      cases hP : PRF.key P with
      | none => exact .inl rfl
      | some g => exact .inr (Nat.le_of_not_lt fun h => hn g h hP (Subsingleton.elim ..))

/-- 4.1: under one salt, a shorter key is a prefix of a longer one. -/
theorem PBKDF2_prefix (PRF : PRF) (P S : Bytes) (c m n : Positive) (h : m.val ≤ n) {DK}
    (e : PBKDF2 PRF P S c n = pure DK) : (·.toList) <$> PBKDF2 PRF P S c m = pure (DK.toList.take m) := by
  have hn : n.val ≤ (2 ^ 32 - 1) * PRF.hLen := by
    by_contra hn; rw [PBKDF2, dif_yes (by omega)] at e; cases e
  have := mt (PBKDF2_undefined PRF P S c n).2 (by rw [e]; nofun)
  obtain ⟨g, hP⟩ := Option.ne_none_iff_exists'.1 fun hP => this ⟨hn, .inl hP⟩
  have hS : S.length + 4 < PRF.max := Nat.lt_of_not_le fun hS => this ⟨hn, .inr hS⟩
  have e' := PBKDF2_eq PRF hP hS c n hn _ hn
  rw [e] at e'
  rw [PBKDF2_eq PRF hP hS c m (by omega) _ (h.trans hn), show DK.toList = _ from Except.ok.inj e', List.take_take,
    Nat.min_eq_left h]

/-! ## 6 Encryption schemes -/

/-- `EM = M || PS`, where `PS` consists of `psLen` octets with the value `psLen`, between 1 and `k`. -/
def Padded (k : Nat) (M EM : Bytes) : Prop := ∃ psLen ∈ Set.Icc 1 k, EM = M ++ .replicate psLen (.ofNat 8 psLen)

theorem PS_eq (psLen h) : PS psLen h = .replicate psLen (.ofNat 8 psLen) := by
  rw [PS]; congr 1; exact BitVec.eq_of_toNat_eq (by simp; omega)

theorem Padded.unique {M M' EM : Bytes} (hk : k < 256) (h : Padded k M EM) (h' : Padded k M' EM) : M = M' := by
  obtain ⟨_ | a, ⟨_, _⟩, rfl⟩ := h <;> obtain ⟨_ | b, ⟨_, _⟩, e⟩ := h' <;> try omega
  have := congrArg (·.getLast?.map BitVec.toNat) e
  simp [List.getLast?_append, List.getLast?_replicate] at this
  obtain rfl : a = b := by omega
  exact List.append_cancel_right e

theorem separate_eq_some {EM M : Bytes} (h) : separate k EM h = some M ↔ Padded k M EM := by
  have sound {M} (e : separate k EM h = some M) : Padded k M EM := by
    obtain ⟨⟨psLen, hp⟩, -, e⟩ := List.exists_of_findSome?_eq_some e
    simp only [PS_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    obtain ⟨⟨M', rfl⟩, rfl⟩ := e
    exact ⟨psLen, hp, by simp⟩
  refine ⟨sound, fun hM => ?_⟩
  cases e : separate k EM h with
  | some M' => rw [(sound e).unique h.2 hM]
  | none =>
    obtain ⟨psLen, hp, rfl⟩ := hM
    have : 1 ≤ psLen ∧ psLen ≤ k := hp
    have := List.findSome?_eq_none_iff.1 e ⟨psLen, hp⟩
      (List.mem_map.2 ⟨⟨psLen - 1, by omega⟩, by simp, Subtype.ext (by simp; omega)⟩)
    simp [PS_eq] at this

/-- `pad k M` is the one padded form of `M` whose length is a multiple of `k`. -/
theorem pad_eq_iff {M EM : Bytes} (h) : pad k M h = EM ↔ Padded k M EM ∧ k ∣ EM.length := by
  have := Nat.mod_lt M.length h.1
  have := Nat.div_add_mod M.length k
  constructor
  · rintro rfl
    exact ⟨⟨k - M.length % k, ⟨by omega, by omega⟩, by rw [pad, PS_eq]⟩,
      M.length / k + 1, by simp [pad, PS_eq, Nat.mul_add]; omega⟩
  · rintro ⟨⟨psLen, ⟨_, _⟩, rfl⟩, d⟩
    have : k ∣ M.length % k + psLen := by
      simpa [Nat.dvd_iff_mod_eq_zero] using d
    obtain ⟨_ | _ | q, e⟩ := this <;> simp [Nat.mul_add] at e <;> try omega
    rw [pad, PS_eq, show k - M.length % k = psLen by omega]

/-- The cases listed in step 4 of 6.1.1. -/
theorem pad_cases (M : Bytes) : (M.length % 8 = 7 → pad 8 M = M ++ [0x01]) ∧
    (M.length % 8 = 6 → pad 8 M = M ++ [0x02, 0x02]) ∧
    (M.length % 8 = 0 → pad 8 M = M ++ [0x08, 0x08, 0x08, 0x08, 0x08, 0x08, 0x08, 0x08]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [pad, PS_eq, h]

theorem getElem_flatMap (L : List (Vector α k)) (i : Nat) (h : i < (L.flatMap (·.toList)).length) :
    (L.flatMap (·.toList))[i] = (L[i / k]'(Nat.div_lt_of_lt_mul (by simpa [List.length_flatMap, Nat.mul_comm] using h)))[
      i % k]'(Nat.mod_lt _ (by cases k <;> simp [List.length_flatMap] at *)) := by
  rw [List.getElem_of_eq (show L.flatMap _ = _ from (toList_flatten ⟨L.toArray, rfl⟩).symm),
    Vector.getElem_toList, Vector.getElem_flatten]; rfl

theorem blocks_eq_iff (hk : 0 < k) {X : Bytes} {L : List (Vector Byte k)} :
    L.flatMap (·.toList) = X ↔ k ∣ X.length ∧ blocks k X = L := by
  have one (L : List (Vector Byte k)) : blocks k (L.flatMap (·.toList)) = L := by
    refine List.ext_getElem (by simp [blocks, List.length_flatMap, hk]) fun i _ hi => ?_
    ext1 j hj
    simp [blocks, block, getElem_flatMap, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  refine ⟨by rintro rfl; exact ⟨by simp [List.length_flatMap], one L⟩, ?_⟩
  rintro ⟨d, rfl⟩
  refine List.ext_getElem (by simp [blocks, List.length_flatMap, Function.comp_def, Nat.div_mul_cancel d]) fun i _ _ => ?_
  rw [getElem_flatMap]; simp [blocks, block, Nat.div_add_mod]

/-- Decryption gives `M` for the encryption of `M`, and for nothing else. -/
def EncryptionScheme.Exact (E : EncryptionScheme Key) : Prop :=
  ∀ K M C, E.decrypt K C = pure M ↔ E.encrypt K M = pure C

def BlockCipher.Permutes (cipher : BlockCipher Key k) : Prop :=
  ∀ K, Function.LeftInverse (cipher.inverse K) (cipher.forward K) ∧
    Function.RightInverse (cipher.inverse K) (cipher.forward K)

theorem xor_cancel (X Y : Vector Byte n) : X ^^^ Y ^^^ Y = X := by
  ext1; simp [BitVec.xor_assoc]

theorem chain_iff {E D : Vector Byte k → Vector Byte k} (l : Function.LeftInverse D E) (r : Function.RightInverse D E)
    (IV) (P C : List (Vector Byte k)) : List.zipWith (fun C C' => D C ^^^ C') C (IV :: C) = P ↔
      (P.scanl (fun C P => E (P ^^^ C)) IV).tail = C := by
  induction C generalizing IV P with
  | nil => cases P <;> simp
  | cons c C ih =>
    cases P with
    | nil => simp
    | cons p P =>
      obtain ⟨T, hT⟩ : ∃ T, ∀ b, b = E (p ^^^ IV) → P.scanl (fun C P => E (P ^^^ C)) b = b :: T := by
        cases P <;> simp
      simp only [List.zipWith_cons_cons, ih, List.scanl_cons, List.tail_cons, List.cons.injEq, hT _ rfl]
      constructor
      · rintro ⟨rfl, h⟩
        have e : E (D c ^^^ IV ^^^ IV) = c := by rw [xor_cancel, r]
        exact ⟨e, by rw [hT _ e.symm] at h; exact h⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨by rw [l, xor_cancel], by rw [hT _ rfl]; rfl⟩

theorem CBC_Pad_exact {cipher : BlockCipher Key k} (p : cipher.Permutes) (IV h) : (CBC_Pad cipher IV h).Exact := by
  intro K M C
  have chain := chain_iff (p K).1 (p K).2 IV
  simp only [CBC_Pad, pure, Except.pure, Except.ok.injEq, blocks_eq_iff h.1]
  split
  next d =>
    generalize e : List.zipWith _ _ _ = P
    have : (separate k (P.flatMap (·.toList)) h).elim (throw .decryptionError : Result _) Except.pure = Except.ok M ↔
        pad k M h = P.flatMap (·.toList) := by
      rw [pad_eq_iff, ← separate_eq_some h]
      cases separate k _ h <;> simp [List.length_flatMap, throw, throwThe, MonadExceptOf.throw, Except.pure]
    rw [this, eq_comm, blocks_eq_iff h.1, eq_comm (a := blocks k C), ← chain, e]
    simp [d, ((pad_eq_iff h).1 rfl).2, eq_comm]
  next d => simp [d, throw, throwThe, MonadExceptOf.throw]

theorem EncryptionScheme.Exact.under {E : EncryptionScheme Key} (h : E.Exact) (derive) : (E.under derive).Exact := by
  intro P M C
  simp only [EncryptionScheme.under]
  cases derive P with
  | ok K => exact h K M C
  | error => exact ⟨nofun, nofun⟩

theorem PBES1_exact (Hash : Hash) {cipher} (p : cipher.Permutes) (S c) : (PBES1 Hash cipher S c).Exact :=
  EncryptionScheme.Exact.under (E := PBES1.inner cipher) (fun _ => CBC_Pad_exact p _ (by decide) _) _

theorem PBES2_exact (KDF : KDF) {dkLen : Positive} {E : EncryptionScheme (Vector Byte dkLen)} (h : E.Exact) (S c) :
    (PBES2 KDF E S c).Exact := h.under _

theorem AES_permutes : AES128.Permutes ∧ AES192.Permutes ∧ AES256.Permutes :=
  ⟨fun K => ⟨fun X => (Fips197.INVAES_AES X).1 K, fun X => (Fips197.AES_INVAES X).1 K⟩,
   fun K => ⟨fun X => (Fips197.INVAES_AES X).2.1 K, fun X => (Fips197.AES_INVAES X).2.1 K⟩,
   fun K => ⟨fun X => (Fips197.INVAES_AES X).2.2 K, fun X => (Fips197.AES_INVAES X).2.2 K⟩⟩

/-- 6.1.1 and 6.1.2: steps 2 and 3, then CBC mode with padding. -/
theorem PBES1_steps (Hash : Hash) (cipher S c) (P X : Bytes) :
    (PBES1 Hash cipher S c).encrypt P X = (do
      let DK ← PBKDF1 Hash P S c ⟨16, by decide⟩
      (CBC_Pad cipher (substring DK 8 15)).encrypt (substring DK 0 7) X) ∧
    (PBES1 Hash cipher S c).decrypt P X = (do
      let DK ← PBKDF1 Hash P S c ⟨16, by decide⟩
      (CBC_Pad cipher (substring DK 8 15)).decrypt (substring DK 0 7) X) := ⟨rfl, rfl⟩

/-- 6.2.1 and 6.2.2. -/
theorem PBES2_steps (KDF : KDF) {dkLen : Positive} (E : EncryptionScheme (Vector Byte dkLen)) (S c) (P X : Bytes) :
    (PBES2 KDF E S c).encrypt P X = (do let DK ← KDF P S c dkLen; E.encrypt DK X) ∧
    (PBES2 KDF E S c).decrypt P X = (do let DK ← KDF P S c dkLen; E.decrypt DK X) := ⟨rfl, rfl⟩

/-! ## 7 Message authentication schemes -/

/-- 7.1.1 and 7.1.2. -/
theorem PBMAC1_steps (KDF : KDF) {dkLen : Positive} (A : AuthenticationScheme (Vector Byte dkLen)) (S c)
    (P M T : Bytes) :
    (PBMAC1 KDF A S c).generate P M = (do let DK ← KDF P S c dkLen; A.generate DK M) ∧
    (PBMAC1 KDF A S c).verify P M T = (do let DK ← KDF P S c dkLen; A.verify DK M T) := ⟨rfl, rfl⟩

theorem PBMAC1_correct_iff (KDF : KDF) (PRF : PRF) (dkLen : Positive) (S c) (P M T : Bytes) :
    (PBMAC1 KDF (PRF.scheme dkLen) S c).verify P M T = pure .correct ↔
      (PBMAC1 KDF (PRF.scheme dkLen) S c).generate P M = pure T := by
  simp only [PBMAC1, AuthenticationScheme.under, Rfc8018Second.PRF.scheme]
  cases KDF P S c dkLen with
  | error => exact ⟨nofun, nofun⟩
  | ok K =>
    show (PRF.generate K M >>= _) = _ ↔ PRF.generate K M = _
    cases PRF.generate K M with
    | error => exact ⟨nofun, nofun⟩
    | ok T' => by_cases e : T' = T <;> simp [e, pure, Except.pure, bind, Except.bind]

/-! ## Appendices -/

theorem HMAC_generate (H : Hash) (K M : Bytes) : (HMAC H).generate K M =
    if h : K.length < H.max ∧ H.B + M.length < H.max then pure (Rfc2104.HMAC H K M h).toList
    else throw Error.undefined := by
  simp only [PRF.generate, HMAC]
  cases Nat.decLt M.length (H.max - H.B) <;> by_cases K.length < H.max <;> simp [*] <;> omega

/-- The lengths in B.1.1, B.1.2, B.3.1 and B.3.2, after the last component of each identifier. -/
theorem hmacWith_lengths : hmacWith.map (fun (id, H) => (id, (HMAC H).hLen.val)) =
    [(7, 20), (8, 28), (9, 32), (10, 48), (11, 64), (12, 28), (13, 32)].map
      fun (a, n) => ([1, 2, 840, 113549, 2, a], n) := by decide

/-- B.2.1 and the module give one identifier. -/
theorem desCBC_eq : desCBC = oiw ++ [3, 2, 7] := rfl

theorem effectiveKeyBits_eq_some (v : Option Int) (b) : effectiveKeyBits v = some b ↔
    (v, b.val) ∈ [(none, 32), (some 160, 40), (some 120, 64), (some 58, 128)] ∨ b.val ≥ 256 ∧ v = some b.val := by
  obtain ⟨b, hb⟩ := b
  fun_cases effectiveKeyBits v <;> simp [eq_comm] <;> try omega
  next i _ _ _ => cases i <;> simp [INTEGER.range, INTEGER] at *; grind

end Standards.Rfc8018Second
