import Theorems.Rfc8645Second.External

/-! The two texts of RFC 8645 agree on internal re-keying. -/
namespace Standards.Rfc8645Second.Agree
open Mathematics Sp80038a
open Rfc8645 (BlockSize)
open scoped Rfc8645
open Sp80038d (value)
variable {s m n a b r : ℕ}

attribute [-simp] getElem_bitsMsb
attribute [local simp] getElem_bits getMsbD_piece getMsbD_join

private theorem same {X Y : V s} {Z : Bits} (e : (bitsMsb X).toList = Z) : X = Y ↔ (bitsMsb Y).toList = Z :=
  ⟨fun h => h ▸ e, fun h => bitsMsb_inj (Vector.toList_inj.1 (e.trans h.symm))⟩

theorem D : bitsMsb D = Rfc8645.D := by
  have : Rfc8645.D.toList = (List.range 1024).map fun p => (BitVec.ofNat 8 (0x80 + p / 8)).getMsbD (p % 8) := by
    decide +kernel
  ext i hi; simp [← Vector.getElem_toList (xs := Rfc8645.D) (by simpa), this, Rfc8645Second.D, hi]

private theorem both {P Q R : Prop} {S : Q → Prop} (valid : P ↔ Q) (e : ∀ h, R ↔ S h) : P ∧ R ↔ ∃ h, S h :=
  ⟨fun h => ⟨valid.1 h.1, (e _).1 h.2⟩, fun ⟨h, s⟩ => ⟨valid.2 h, (e h).2 s⟩⟩

private theorem start {c : ℕ} (ICN : V (n - c)) (h : c ≤ n) :
    bitsMsb (piece n ICN 0) = (bitsMsb ICN ++ zeros c).cast (by omega) := by
  ext i hi
  simp only [Vector.getElem_cast, Vector.getElem_append]
  split <;> simp [*]
  exact BitVec.getMsbD_of_ge _ _ (by omega)

private theorem half (c : ℕ) (h : 1 ≤ c) : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel h]

/-! ## The field -/

section
variable [Rfc8645.GCM.BlockSize n]

theorem f : f n = Rfc8645.low n := by
  have := Rfc8645.GCM.BlockSize.mem (n := n)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl
  exacts [Rfc8645.low_eq.1 ▸ rfl, Rfc8645.low_eq.2 ▸ rfl]

omit [Rfc8645.GCM.BlockSize n] in
private theorem value_bits (X : V n) : value (bitsMsb X) = X.reverse := by ext; simp [BitVec.getElem_reverse]

theorem mul (X Y : V n) : bitsMsb (ofElement (element X * element Y)) = bitsMsb X * bitsMsb Y := by
  rw [← Sp80038d.bitsLsb_value (_ * _), ← Sp80038d.bitsLsb_value (bitsMsb _), Rfc8645.value_mul, value_bits, value_bits,
    value_bits, ← f]
  refine congrArg _ ((residue_bijective (Rfc8645Second.f n)).1 ?_)
  rw [residue_mul, mul_comm, ← residue_mul]
  exact congrArg _ (BitVec.reverse_reverse_eq ..)

theorem GHASH (X : V s) (H : V n) (h) (X' : Bits) (e : (bitsMsb X).toList = X') (h') :
    bitsMsb (GHASH X H h) = Rfc8645.GHASH X' (bitsMsb H) h' := by
  subst e
  let φ (Y : Rfc8645.V n) := residue (Rfc8645Second.f n) (value Y)
  have bits (Y : V n) : φ (bitsMsb Y) = coset Y := by rw [coset_eq, ← value_bits]
  have step (Y Z : Rfc8645.V n) : φ ((Y ^^^ Z) * bitsMsb H) = (φ Y + φ Z) * coset H := by
    simp only [φ, Rfc8645.value_mul, ← f, residue_mul, Sp80038d.value_xor, residue_xor, ← bits, mul_comm]
  have inj {Y Z} (e : φ Y = φ Z) : Y = Z := by
    rw [← Sp80038d.bitsLsb_value Y, (residue_bijective _).1 e, Sp80038d.bitsLsb_value]
  refine inj ?_
  simp only [Rfc8645.GHASH, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [bits, coset_GHASH (NeZero.pos n), Polynomial.eval_finsetSum]
  refine .trans ?_ (foldl_between (fun j Y => φ Y = ∑ i ∈ Finset.range (j - 1),
    coset (piece n X i) * coset H ^ (j - 1 - i)) _ (Nat.le_add_left ..) ?_ fun j hj Y ih => ?_).symm
  · simp
  · simp [φ, Sp80038d.value_zeros, residue, polynomial_zero]
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have this (b h₁ h₂) : term (segments b n (bitsMsb X).toList h₁) (j + 1) h₂ = bitsMsb (piece n X j) := by
      ext i hi; simp [term, hi, mul_comm]
    simp only [step, ih, this, bits, Nat.add_sub_cancel, Finset.sum_range_succ, add_mul, Finset.sum_mul,
      Nat.add_sub_cancel_left, pow_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i hi => by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_comm (Finset.mem_range.1 hi).le])

private theorem lengths (h : a < 2 ^ (n / 2)) (h' : m < 2 ^ (n / 2)) :
    (bitsMsb (.ofNat n (a * 2 ^ (n / 2) + m))).toList = (binary a (n / 2)).toList ++ (binary m (n / 2)).toList := by
  have := Rfc8645.GCM.BlockSize.mem (n := n)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rw [binary, binary, ← Vector.toList_append, ← bitsMsb_append]
  rcases this with rfl | rfl <;> refine congrArg (bitsMsb · |>.toList) (BitVec.eq_of_toNat_eq ?_) <;>
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _)] <;> simp [Nat.shiftLeft_eq] at * <;> omega

end

private theorem completed_eq [NeZero n] (X : V s) :
    (bitsMsb (completed n X)).toList = (bitsMsb X).toList ++ (zeros (n * ceilDiv s n - s)).toList := by
  have := le_ceilDiv_mul s n
  refine List.ext_getElem (by simp [mul_comm n]; omega) fun i hi _ => ?_
  simp at hi
  simp only [List.getElem_append]
  split <;> simp [completed, hi]
  exact BitVec.getMsbD_of_ge _ _ (by simp at *; omega)

theorem ICB₀ (c : ℕ) (ICN : V (n - c)) (h : 0 < c ∧ c ≤ n) :
    bitsMsb (Rfc8645Second.counter c ICN 1) = (bitsMsb ICN ++ zeros (c - 1) ++ Rfc8645.ones 1).cast (by omega) ∧
    bitsMsb (Rfc8645Second.counter c ICN 2) = Rfc8645.Inc c (bitsMsb (Rfc8645Second.counter c ICN 1)) h.2 := by
  refine ⟨?_, by simp only [Rfc8645Second.counter, counter _ _ h.2]; rfl⟩
  have low := (Rfc8645.int_LSB_first c (bitsMsb ICN) h).1
  rw [Rfc8645Second.counter, counter _ _ h.2, start _ h.2]
  ext i hi
  simp only [Rfc8645.counter, Nat.repeat, Sp80038d.inc, low, Vector.getElem_cast, Vector.getElem_append, getElem_MSB,
    Vector.getElem_toList, binary, getElem_bits, BitVec.getMsbD, ← BitVec.testBit_toNat, BitVec.toNat_ofNatLT, val_mod]
  norm_cast
  rw [Int.toNat_natCast, Nat.mod_eq_of_lt (Nat.one_lt_two_pow h.1.ne')]
  repeat' split
  all_goals first | omega | rfl | rw [Vector.getElem_replicate, Bool.eq_iff_iff, Bool.and_eq_true,
    Nat.testBit_one_eq_true_iff_self_eq_zero]; simp; omega

/-! ## The modes -/

variable (B : Cipher) (c t : ℕ) (N T : Size B.n) (K : V B.k)

/-- The first text has the ranges of `n` and `k` as classes. -/
theorem sizes : (Sizes B ↔ BlockSize B.n ∧ Rfc8645.KeySize B.k) ∧
    (B.n = 128 ∨ B.n = 256 ↔ Rfc8645.GCM.BlockSize B.n) ∧
    (B.n = 64 ∨ B.n = 128 ∨ B.n = 256 ↔ Rfc8645.OMAC.BlockSize B.n) := by
  have := B.octets
  refine ⟨⟨fun h => ⟨⟨by omega⟩, ⟨by omega⟩⟩, fun h => ?_⟩, ⟨fun h => ⟨by simpa⟩, fun h => by simpa using h.mem⟩,
    ⟨fun h => ⟨by simpa⟩, fun h => by simpa using h.mem⟩⟩
  have := h.1.range; have := h.2.range; omega

/-- Outside these ranges, the second text gives no result. -/
theorem refused (h : ¬Sizes B) (ICN IV) (X : V m) (A : V a) (F l₁ l₂ L q S i Y Y' Y'' τ) :
    CTR_ACPKM B c N K ICN X ≠ .ok Y ∧ GCM_ACPKM.encrypt B c t N K ICN X A ≠ .ok Y' ∧
    GCM_ACPKM.decrypt B c t N K ICN A X τ ≠ .ok Y ∧ CTR_Master B c N T K ICN X ≠ .ok Y ∧
    GCM_Master.encrypt B c t N T K ICN X A ≠ .ok Y' ∧ GCM_Master.decrypt B c t N T K ICN A X τ ≠ .ok Y ∧
    CBC_Master.encrypt B N T K IV X ≠ .ok Y ∧ CBC_Master.decrypt B N T K IV X ≠ .ok Y ∧
    CFB_Master.encrypt B N T K IV X ≠ .ok Y ∧ CFB_Master.decrypt B N T K IV X ≠ .ok Y ∧
    OMAC_Master B N T K X ≠ .ok Y'' ∧ joint B c t N F l₁ l₂ L q S i ICN X A ≠ .ok Y' := by
  simp only [CTR_ACPKM, GCM_ACPKM.encrypt, GCM_ACPKM.decrypt, GCM_ACPKM.crypt, CTR_Master, GCM_Master.encrypt,
    GCM_Master.decrypt, GCM_Master.crypt, CBC_Master.encrypt, CBC_Master.decrypt, CFB_Master.encrypt,
    CFB_Master.decrypt, OMAC_Master, joint, blockKeys, ne_eq, bind_eq, require_eq, material_eq]
  grind

/-- Nor does it for other block sizes in GCM and OMAC, or for strings that the first text cannot express. -/
theorem refused' (ICN IV) (X : V m) (A : V a) (Y Y' Y'' τ) :
    (¬(B.n = 128 ∨ B.n = 256) → GCM_ACPKM.encrypt B c t N K ICN X A ≠ .ok Y' ∧
      GCM_ACPKM.decrypt B c t N K ICN A X τ ≠ .ok Y ∧ GCM_Master.encrypt B c t N T K ICN X A ≠ .ok Y' ∧
      GCM_Master.decrypt B c t N T K ICN A X τ ≠ .ok Y) ∧
    (¬(B.n = 64 ∨ B.n = 128 ∨ B.n = 256) → OMAC_Master B N T K X ≠ .ok Y'') ∧
    (¬B.n ∣ m → CBC_Master.encrypt B N T K IV X ≠ .ok Y ∧ CBC_Master.decrypt B N T K IV X ≠ .ok Y) ∧
    (m = 0 → CFB_Master.encrypt B N T K IV X ≠ .ok Y ∧ CFB_Master.decrypt B N T K IV X ≠ .ok Y ∧
      OMAC_Master B N T K X ≠ .ok Y'') := by
  simp only [GCM_ACPKM.encrypt, GCM_ACPKM.decrypt, GCM_ACPKM.crypt, GCM_Master.encrypt, GCM_Master.decrypt,
    GCM_Master.crypt, CBC_Master.encrypt, CBC_Master.decrypt, CFB_Master.encrypt, CFB_Master.decrypt, OMAC_Master,
    blockKeys, ne_eq, bind_eq, require_eq]
  grind

theorem stream (key : ℕ → V B.k) (key') (first : V B.n) (X : V m) (h) (e : ∀ i, i * N < m → key' i = bitsMsb (key i)) :
    (bitsMsb (counterMode B N key c first X)).toList =
      (Rfc8645.stream (lift B.E) key' c N (bitsMsb first) (bitsMsb X) h).toList :=
  List.ext_getElem (by simp) fun p hp _ => by
    simp at hp
    have : p / B.n * B.n / N = p / N := sectionOf_div N p
    simp [Rfc8645.stream, getMsbD_counterMode, hp, this, e _ ((Nat.div_mul_le_self ..).trans_lt hp), ← counter,
      lift_bits]

variable [Rfc8645.KeySize B.k]

section
variable [BlockSize B.n]

theorem ACPKM : bitsMsb (ACPKM B K) = Rfc8645.ACPKM (lift B.E) (bitsMsb K) :=
  join _ _ (fun i hi => by
    have : (Rfc8645.Ds B.n B.k)[i] = bitsMsb (piece B.n Rfc8645Second.D i) := by
      have this (p h) : Rfc8645.D[p]'h = Rfc8645Second.D.getMsbD p := by rw [← D, getElem_bits]
      ext j hj; simp [Rfc8645.Ds, this, hj, mul_comm B.n]
    simp [Sp80038a.sequence, term, this, lift_bits]) _

theorem keys (i : ℕ) : Rfc8645.keys (lift B.E) (bitsMsb K) i = bitsMsb (chain B K i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg _ ih).trans (ACPKM ..).symm

theorem CTR_ACPKM (ICN) (X Y : V m) : CTR_ACPKM B c N K ICN X = .ok Y ↔ ∃ h, (bitsMsb Y).toList =
    Rfc8645.CTR_ACPKM_Encrypt (lift B.E) c N (bitsMsb K) (bitsMsb ICN) (bitsMsb X) h := by
  have := (sizes B).1.2 ⟨‹_›, ‹_›⟩; have := N.2
  have valid : ForCTR B c ∧ 2 * m ≤ B.n * 2 ^ c ↔ Rfc8645.CTR_ACPKM.Valid B.n c N len(bitsMsb X) := by
    simp only [ForCTR, Rfc8645.CTR_ACPKM.Valid, Rfc8645.CTR_ACPKM.m_max, Vector.length_toList, eq_true ‹Sizes B›, *,
      true_and, and_congr_right_iff]
    intro h; rw [half c (by omega), Nat.mul_left_comm]; omega
  simp only [Rfc8645Second.CTR_ACPKM, bind_eq, require_eq, pure_eq, exists_const, ← and_assoc (c := _ = Y)]
  refine both valid fun h => same ?_
  rw [Rfc8645.CTR_ACPKM_Encrypt_eq, ← start _ (by omega), stream _ _ _ _ _ _ _ _ fun i _ => keys ..]

theorem ACPKM_Master (d l : ℕ) (Y) : ACPKM_Master B T K d l = .ok Y ↔
    ∃ h, bitsMsb Y = Rfc8645.ACPKM_Master (lift B.E) T (bitsMsb K) d l h := by
  have := BlockSize.range (n := B.n); have := T.2
  have ones : bitsMsb (.allOnes (B.n - B.n / 2)) = (Rfc8645.ones (B.n / 2)).cast (by omega) := by ext; simp [*]
  have zero : (bitsMsb (0 : V (d * l))).toList = zeros (d * l) := congrArg _ (by ext; simp)
  simp only [Rfc8645Second.ACPKM_Master, bind_eq, require_eq, exists_const, CTR_ACPKM, ones, ← Vector.toList_inj]
  rw [zero]
  exact ⟨fun ⟨_, h, e⟩ => ⟨by simp at h; bound, e⟩, fun ⟨h, e⟩ => ⟨h.1.1, by bound, e⟩⟩

/-- The limit on the key material is the first bound in each `m_max`. -/
theorem material (d : ℕ) : (∃ key, material B N T K d m = .ok key) ↔
    Rfc8645.Frequency B.n d T ∧ m ≤ N * (Rfc8645.material B.n / d) := by
  have := (sizes B).1.2 ⟨‹_›, ‹_›⟩; have := T.2
  simp only [material_eq, exists_and_left, exists_eq, and_true, Rfc8645.Frequency, ForCTR, eq_true ‹Sizes B›, *,
    true_and, and_assoc]
  refine and_congr_right fun hd => ?_
  rw [mul_comm N.val, ← Rfc8645.ceilDiv_le_iff (m := m), Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hd T.2.1),
    half (B.n / 2) (by omega), Nat.mul_left_comm B.n, mul_comm d, Rfc8645.material]
  omega

theorem masterKeys {d : ℕ} {key} (h : Rfc8645Second.material B N T K d m = .ok key) (i : ℕ) (hi : i * N < m) :
    Rfc8645.masterKeys (lift B.E) (bitsMsb K) T d i = bitsMsb (key i) := by
  simp only [Rfc8645Second.material, ← bind_pure_comp, bind_eq, pure_eq, ACPKM_Master] at h
  obtain ⟨Y, ⟨h, e⟩, rfl⟩ := h
  have : i < ceilDiv m N := not_le.1 fun e => (Rfc8645.ceilDiv_le_iff.1 e).not_gt hi
  ext j hj
  have lt : d * i + j < d * ceilDiv m N := by have := Nat.mul_le_mul_left d this; rw [Nat.mul_succ] at this; omega
  simp [Rfc8645.masterKeys, ← Rfc8645.getElem_ACPKM_Master _ _ _ _ _ h _ lt, ← e, hj]

theorem CTR_ACPKM_Master (ICN) (X Y : V m) : CTR_Master B c N T K ICN X = .ok Y ↔ ∃ h, (bitsMsb Y).toList =
    Rfc8645.CTR_ACPKM_Master_Encrypt (lift B.E) c N (bitsMsb K) T (bitsMsb ICN) (bitsMsb X) h := by
  have := (sizes B).1.2 ⟨‹_›, ‹_›⟩; have := N.2
  have ok := material (m := m) B N T K B.k
  simp only [CTR_Master, bind_eq, require_eq, pure_eq, exists_const, Rfc8645.CTR_ACPKM_Master_Encrypt_eq]
  constructor
  · rintro ⟨h, _, key, e, rfl⟩
    have := ok.1 ⟨_, e⟩
    exact ⟨by bound, by rw [← start _ (by omega), stream _ _ _ _ _ _ _ _ (masterKeys B N T K e)]⟩
  · rintro ⟨h, e⟩
    obtain ⟨key, e'⟩ := ok.2 (by bound)
    exact ⟨by bound, by bound, key, e', (same (by
      rw [← start _ (by omega), stream _ _ _ _ _ _ _ _ (masterKeys B N T K e')])).2 e⟩

/-- In the first text decryption is encryption. The second text has one function for both. -/
theorem CTR_Decrypt (E : Rfc8645.Cipher B.n B.k) (K ICN X) :
    (∀ h, Rfc8645.CTR_ACPKM_Decrypt E c N K ICN X h = Rfc8645.CTR_ACPKM_Encrypt E c N K ICN X h) ∧
    ∀ h, Rfc8645.CTR_ACPKM_Master_Decrypt E c N K T ICN X h = Rfc8645.CTR_ACPKM_Master_Encrypt E c N K T ICN X h :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem blockKeys_ok {d : ℕ} : (∃ key, blockKeys B N T K d m = .ok key) ↔
    0 < m ∧ Rfc8645.Frequency B.n d T ∧ m ≤ N * (Rfc8645.material B.n / d) := by
  simp only [← material B N T K, blockKeys, bind_eq, require_eq, pure_eq, exists_const]; grind

private theorem blockKeys_eq {d : ℕ} {key} (h : blockKeys B N T K d m = .ok key) (j : ℕ) (hj : j * B.n < m) :
    Rfc8645.masterKeys (lift B.E) (bitsMsb K) T d (j * B.n / N) = bitsMsb (key j) := by
  simp only [blockKeys, bind_eq, require_eq, pure_eq, exists_const] at h
  obtain ⟨_, key, e, rfl⟩ := h
  exact masterKeys B N T K e _ ((Nat.div_mul_le_self ..).trans_lt hj)

end

section
variable [Rfc8645.GCM.BlockSize B.n]

omit [Rfc8645.KeySize B.k] in
theorem tag (ICN) (A : V a) (C : V m) (C' : Bits) (e : (bitsMsb C).toList = C') (h) :
    bitsMsb (tag B c t K ICN A C) =
      Rfc8645.tag (lift B.E) (bitsMsb K) t (bitsMsb (Rfc8645Second.counter c ICN 1)) (bitsMsb A) C' h := by
  subst e
  have zero : zeros B.n = bitsMsb 0 := by ext; simp
  simp only [Vector.length_toList] at h
  refine (MSB t _ h.1).trans (congrArg (fun S : Vector Bool B.n => Standards.MSB t S (by simpa using h.1)) ?_)
  rw [xor, ← lift_bits, zero, lift_bits _ _ 0, GHASH]
  simp only [bitsMsb_append, Vector.toList_append, completed_eq, lengths h.2.2 h.2.1, List.append_assoc, zeros,
    Vector.toList_replicate, Vector.length_toList]

theorem GCM_ACPKM.GCTR (ICB) (X : V m) (h) : (bitsMsb (counterMode B N (chain B K) c ICB X)).toList =
    Rfc8645.GCM_ACPKM.GCTR (lift B.E) c N (bitsMsb K) (bitsMsb ICB) (bitsMsb X) h := by
  rw [Rfc8645.GCM_ACPKM.GCTR_eq, stream _ _ _ _ _ _ _ _ fun i _ => keys ..]

theorem GCM_ACPKM_Master.GCTR (ICB) (X : V m) (h) : ∃ Y, GCM_Master.GCTR B c N T K ICB X = .ok Y ∧ (bitsMsb Y).toList =
    Rfc8645.GCM_ACPKM_Master.GCTR (lift B.E) c N (bitsMsb K) T (bitsMsb ICB) (bitsMsb X) h := by
  obtain ⟨key, e⟩ := (material (m := m) B N T K B.k).2 ⟨h.2.2.1, Rfc8645.material_iff.2 (by simpa using h.2.2.2)⟩
  exact ⟨_, by rw [GCM_Master.GCTR, e]; rfl, by
    rw [Rfc8645.GCM_ACPKM_Master.GCTR_eq, stream _ _ _ _ _ _ _ _ (masterKeys B N T K e)]⟩

/-- Both texts limit `X` as in 6.3.1. -/
theorem GCM_ACPKM_Master.GCTR_ok (ICB) (X : V m) : (∃ Y, GCM_Master.GCTR B c N T K ICB X = .ok Y) ↔
    Rfc8645.ACPKM_Master.Valid B.n T B.k (ceilDiv m N) := by
  simp only [GCM_Master.GCTR, bind_eq, pure_eq, Rfc8645.ACPKM_Master.Valid, ← Rfc8645.material_iff,
    ← material B N T K]
  exact ⟨fun ⟨_, key, e, _⟩ => ⟨key, e⟩, fun ⟨key, e⟩ => ⟨_, key, e, rfl⟩⟩

private theorem crypt (ICN) (X Y : V m) : GCM_ACPKM.crypt B c t N K ICN a X = .ok Y ↔
    ∃ h : Rfc8645.GCM_ACPKM.Valid B.n c t N len(bitsMsb X) a, (bitsMsb Y).toList = Rfc8645.GCM_ACPKM.GCTR (lift B.E) c N
      (bitsMsb K) (bitsMsb (Rfc8645Second.counter c ICN 2)) (bitsMsb X) ⟨h.1, h.2.1⟩ := by
  have := (sizes B).1.2 ⟨inferInstance, ‹_›⟩; have := (sizes B).2.1.2 ‹_›; have := N.2
  have valid : ForGCM B c t ∧ 2 * (m + 2 * B.n) ≤ B.n * 2 ^ c ∧ Countable B a m ↔
      Rfc8645.GCM_ACPKM.Valid B.n c t N len(bitsMsb X) a := by
    have := Nat.two_pow_pos (B.n / 2)
    by_cases h : 2 ≤ c; swap; · simp; omega
    have := Nat.mul_le_mul_left B.n (Nat.pow_le_pow_right two_pos (show 1 ≤ c - 1 by omega))
    simp only [ForGCM, Rfc8645.GCM_ACPKM.Valid, Rfc8645.GCM_ACPKM.m_max, Vector.length_toList, Nat.mul_sub,
      half c (by omega), Nat.mul_left_comm B.n 2]
    omega
  simp only [GCM_ACPKM.crypt, bind_eq, require_eq, pure_eq, exists_const, ← and_assoc (c := _ = Y)]
  exact both valid fun h => same (GCM_ACPKM.GCTR B c N K ..)

private theorem crypt' (ICN) (X Y : V m) (K₁) : GCM_Master.crypt B c t N T K ICN a X = .ok (K₁, Y) ↔
    ∃ h : Rfc8645.GCM_ACPKM_Master.Valid B.n B.k c t N T len(bitsMsb X) a,
      bitsMsb K₁ = Rfc8645.masterKeys (lift B.E) (bitsMsb K) T B.k 0 ∧ (bitsMsb Y).toList =
        Rfc8645.GCM_ACPKM_Master.GCTR (lift B.E) c N (bitsMsb K) T (bitsMsb (Rfc8645Second.counter c ICN 2)) (bitsMsb X)
          ⟨h.1, h.2.2.1, h.2.1, Rfc8645.material_le (by bound)⟩ := by
  have := (sizes B).1.2 ⟨inferInstance, ‹_›⟩; have := (sizes B).2.1.2 ‹_›; have := N.2
  have pos := Nat.two_pow_pos (B.n / 2)
  have first (Z h) (e : bitsMsb Z = Rfc8645.ACPKM_Master (lift B.E) T (bitsMsb K) B.k 1 h) :
      bitsMsb (piece B.k Z 0) = Rfc8645.masterKeys (lift B.E) (bitsMsb K) T B.k 0 := by
    rw [← Rfc8645.ACPKM_Master_one _ _ _ h, ← e]; ext i hi; simp [hi]
  simp only [GCM_Master.crypt, bind_eq, require_eq, pure_eq, exists_const, Prod.mk.injEq, ACPKM_Master]
  constructor
  · rintro ⟨h, _, Z, ⟨hZ, eZ⟩, _, e, rfl, rfl⟩
    have : ∃ key, Rfc8645Second.material B N T K B.k m = .ok key := ((bind_eq ..).1 e).imp fun _ => And.left
    have := (material ..).1 this
    refine ⟨by simp only [Rfc8645.GCM_ACPKM_Master.Valid, Rfc8645.GCM_ACPKM_Master.m_max, Nat.mul_sub]; bound,
      first _ hZ eZ, ?_⟩
    obtain ⟨_, e', e''⟩ := GCM_ACPKM_Master.GCTR B c N T K _ X _
    cases e.symm.trans e'; exact e''
  · rintro ⟨h, e₁, e⟩
    obtain ⟨_, e', e''⟩ := GCM_ACPKM_Master.GCTR B c N T K _ X _
    have := Nat.mul_le_mul_left B.n (Nat.pow_le_pow_right two_pos (show 1 ≤ c by omega))
    refine ⟨by omega, by simp [Rfc8645.GCM_ACPKM_Master.Valid, Rfc8645.GCM_ACPKM_Master.m_max,
      Nat.mul_sub] at h; omega, _, ⟨⟨h.2.1, Rfc8645.le_material ..⟩, bitsMsb_natOfBitsMsb _⟩,
      _, e', bitsMsb_inj ((first _ _ (bitsMsb_natOfBitsMsb _)).trans e₁.symm), (same e'').2 e⟩

theorem GCM_ACPKM_Encrypt (ICN) (P : V m) (A : V a) (Y) : GCM_ACPKM.encrypt B c t N K ICN P A = .ok Y ↔
    ∃ h, (bitsMsb Y).toList =
      Rfc8645.GCM_ACPKM_Encrypt (lift B.E) c t N (bitsMsb K) (bitsMsb ICN) (bitsMsb P) (bitsMsb A) h := by
  have := BlockSize.range (n := B.n)
  simp only [GCM_ACPKM.encrypt, bind_eq, pure_eq, crypt]
  refine ⟨?_, fun ⟨h, e⟩ => ?_⟩
  · rintro ⟨C, ⟨h, e⟩, rfl⟩
    refine ⟨by simpa using h, ?_⟩
    rw [bitsMsb_append, Vector.toList_append, tag B c t K ICN A C _ e (by bound), e]
    simp only [(ICB₀ c ICN (by omega)).2, (ICB₀ c ICN (by omega)).1]
    exact Vector.toList_append.symm
  · have h' : Rfc8645.GCM_ACPKM.Valid B.n c t N len(bitsMsb P) a := by simpa using h
    have e' := GCM_ACPKM.GCTR B c N K (Rfc8645Second.counter c ICN 2) P ⟨h.1, h.2.1⟩
    refine ⟨_, ⟨h', e'⟩, (same ?_).2 e⟩
    rw [bitsMsb_append, Vector.toList_append, tag B c t K ICN A _ _ e' (by
      have := Nat.two_pow_pos (B.n / 2); simp [Rfc8645.GCM_ACPKM.Valid, Rfc8645.GCM_ACPKM.m_max] at h' ⊢; omega), e']
    simp only [(ICB₀ c ICN (by omega)).2, (ICB₀ c ICN (by omega)).1]
    exact Vector.toList_append.symm

theorem GCM_ACPKM_Master_Encrypt (ICN) (P : V m) (A : V a) (Y) : GCM_Master.encrypt B c t N T K ICN P A = .ok Y ↔
    ∃ h, (bitsMsb Y).toList =
      Rfc8645.GCM_ACPKM_Master_Encrypt (lift B.E) c t N (bitsMsb K) T (bitsMsb ICN) (bitsMsb P) (bitsMsb A) h := by
  have := BlockSize.range (n := B.n)
  have main (K₁ C) (e : GCM_Master.crypt B c t N T K ICN a P = .ok (K₁, C)) :
      ∃ h, (bitsMsb (C ++ Rfc8645Second.tag B c t K₁ ICN A C)).toList =
        Rfc8645.GCM_ACPKM_Master_Encrypt (lift B.E) c t N (bitsMsb K) T (bitsMsb ICN) (bitsMsb P) (bitsMsb A) h := by
    obtain ⟨h, e₁, e⟩ := (crypt' ..).1 e
    refine ⟨by simpa using h, ?_⟩
    rw [bitsMsb_append, Vector.toList_append, tag B c t K₁ ICN A C _ e (by bound), e, e₁,
      ← Rfc8645.ACPKM_Master_one _ _ _ ⟨h.2.1, Rfc8645.le_material ..⟩]
    simp only [(ICB₀ c ICN (by omega)).2, (ICB₀ c ICN (by omega)).1]
    exact Vector.toList_append.symm
  simp only [GCM_Master.encrypt, bind_eq, pure_eq, Prod.exists]
  refine ⟨by rintro ⟨K₁, C, e, rfl⟩; exact main K₁ C e, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨C, -, e'⟩ := GCM_ACPKM_Master.GCTR B c N T K (Rfc8645Second.counter c ICN 2) P
    ⟨h.1, h.2.2.1, h.2.1, Rfc8645.material_le (h.2.2.2.2.1.trans (min_le_left ..))⟩
  have := (crypt' B c t N T K ICN P C _ (a := a)).2 ⟨by simpa using h, bitsMsb_natOfBitsMsb _, e'⟩
  exact ⟨_, _, this, (same (main _ _ this).2).2 e⟩

/-- The first text takes a tag of any length, and refuses one that has not `t` bits. -/
theorem GCM_Decrypt (ICN) (A : V a) (C P : V m) (τ : V t) :
    (GCM_ACPKM.decrypt B c t N K ICN A C τ = .ok P ↔ ∃ h, (Rfc8645.GCM_ACPKM_Decrypt (lift B.E) c t N (bitsMsb K)
      (bitsMsb ICN) (bitsMsb A) (bitsMsb C) (bitsMsb τ) h).map (·.toList) = some (bitsMsb P).toList) ∧
    (GCM_Master.decrypt B c t N T K ICN A C τ = .ok P ↔ ∃ h, (Rfc8645.GCM_ACPKM_Master_Decrypt (lift B.E) c t N
      (bitsMsb K) T (bitsMsb ICN) (bitsMsb A) (bitsMsb C) (bitsMsb τ) h).map (·.toList) = some (bitsMsb P).toList) := by
  rw [(inverse_GCM B c t N T ..).1, (inverse_GCM ..).2, GCM_ACPKM_Encrypt, GCM_ACPKM_Master_Encrypt, bitsMsb_append,
    Vector.toList_append]
  simp (disch := simp) only [Rfc8645.GCM_ACPKM_Decrypt_eq_some, Rfc8645.GCM_ACPKM_Master_Decrypt_eq_some]
  exact ⟨⟨fun h => ⟨by simpa using h.1, h⟩, fun h => h.2⟩, fun h => ⟨by simpa using h.1, h⟩, fun h => h.2⟩

theorem joint (F : Expansion) (S : F.Key) (S' : Rfc8645.V B.k) (e : S'.toList = bitsOfBytesMsb S) (l₁ l₂ : F.Label)
    (L q i : ℕ) [NeZero q] (ICN) (P : V m) (A : V a) (Y) : joint B c t N F l₁ l₂ L q S i ICN P A = .ok Y ↔
    ∃ h₃ h₁ h₂, (bitsMsb Y).toList =
      Rfc8645.joint F.H l₁ l₂ (lift B.E) c t N q L S' (i + 1) (bitsMsb ICN) (bitsMsb P) (bitsMsb A) h₁ h₂ h₃ := by
  have pos := NeZero.pos q
  have index : ceilDiv (i + 1) q = i / q + 1 := by
    rw [ceilDiv, show i + 1 + (q - 1) = i + q by omega, Nat.add_div_right _ pos]
  obtain ⟨k, n, E, D, octets⟩ := B
  obtain rfl : k = 8 * F.κ := by simpa using congrArg List.length e
  have key (Z : F.Key) (Z' : Rfc8645.V (8 * F.κ)) (e : bitsOfBytesMsb Z = Z') :
      bitsMsb (.ofNat _ (natOfBytesBE Z)) = Z' := by rw [← natOfBitsMsb_bitsOfBytesMsb, e, bitsMsb_natOfBitsMsb]
  simp only [Rfc8645Second.joint, Rfc8645.joint, bind_eq, require_eq, exists_const, ExtSerialH F S S' e,
    GCM_ACPKM_Encrypt, index, pos, true_and, exists_prop (a := q * N ≤ L)]
  refine and_congr_right fun _ => ⟨fun ⟨Z, ⟨h₁, e₁⟩, h₂, e₂⟩ => ⟨⟨Nat.le_add_left .., h₁.2⟩, h₂,
    by rwa [key _ _ e₁] at e₂⟩,
    fun ⟨h₁, h₂, e₂⟩ => ?_⟩
  have e₁ := bitsOfBytesMsb_bytesOfBitsMsb (Rfc8645.ExtSerialH F.H l₁ l₂ S' (i / q + 1) ⟨Nat.le_add_left .., h₁.2⟩)
  exact ⟨_, ⟨_, e₁⟩, h₂, by rwa [key _ _ e₁]⟩

end

/-! ## CBC, CFB and OMAC -/

omit [Rfc8645.KeySize B.k] in
private theorem agree {x : Except Refusal (V m)} {Q : Prop} {Z : Q → Bits} (length : ∀ h, len(Z h) = m)
    (valid : ∀ Y, x = .ok Y → Q) (back : ∀ h Y, (bitsMsb Y).toList = Z h → x = .ok Y) (Y) :
    x = .ok Y ↔ ∃ h, (bitsMsb Y).toList = Z h := by
  refine ⟨fun e => ⟨valid Y e, ?_⟩, fun ⟨h, e⟩ => back h Y e⟩
  have := congrArg Vector.toList (bitsMsb_natOfBitsMsb (first m (Z (valid Y e)) (length _).ge))
  rw [toList_first, List.take_of_length_le (length _).le] at this
  exact (congrArg (bitsMsb · |>.toList) (Except.ok.inj (e.symm.trans (back _ _ this)))).trans this

omit [Rfc8645.KeySize B.k] in
private theorem pieces [NeZero n] {X : V m} {X' : Vector (Rfc8645.V n) b} {R : Bits}
    (e : (bitsMsb X).toList = X'.flatten.toList ++ R) (IV : V n) :
    (∀ j h, X'[j]'h = bitsMsb (piece n X j)) ∧ ∀ j h, (#v[bitsMsb IV] ++ X')[j]'h = bitsMsb (piece n (IV ++ X) j) := by
  have first (j h) : X'[j]'h = bitsMsb (piece n X j) := by
    ext i hi
    have := index_lt h hi
    have lt : j * n + i < m := by have := congrArg List.length e; simp at this; omega
    have := List.getElem_of_eq e (i := j * n + i) (by simpa)
    rw [List.getElem_append_left (by simpa)] at this
    simpa [hi, mul_comm n, add_comm (j * n), Nat.add_mul_div_right _ _ (NeZero.pos n), Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi] using this.symm
  refine ⟨first, fun j h => ?_⟩
  cases j with
  | zero => simp [(piece_append IV X 0).1]
  | succ j => simp [(piece_append IV X j).2, first]

omit [Rfc8645.KeySize B.k] in
private theorem last [NeZero n] {X : V m} {X' : Blocks n b r} (e : (bitsMsb X).toList = X'.toBits) :
    m = (b - 1) * n + r ∧ ∀ i h, X'.last[i]'h = X.getMsbD ((b - 1) * n + i) := by
  have length : m = (b - 1) * n + r := by simpa using congrArg List.length e
  refine ⟨length, fun i h => ?_⟩
  have := List.getElem_of_eq e (i := (b - 1) * n + i) (by simp; omega)
  rw [Vector.getElem_toList, getElem_bits] at this
  simpa [Blocks.toBits] using this.symm

section
variable [BlockSize B.n] (IV : V B.n) (X Y : V m)

theorem CBC_ACPKM_Master (X' : Vector (Rfc8645.V B.n) b) (e : (bitsMsb X).toList = X'.flatten) :
    (CBC_Master.encrypt B N T K IV X = .ok Y ↔ ∃ h, (bitsMsb Y).toList =
      (Rfc8645.CBC_ACPKM_Master_Encrypt (lift B.E) N (bitsMsb K) T (bitsMsb IV) X' h).flatten) ∧
    (CBC_Master.decrypt B N T K IV X = .ok Y ↔ ∃ h, (bitsMsb Y).toList =
      (Rfc8645.CBC_ACPKM_Master_Decrypt (lift B.E) (lift B.D) N (bitsMsb K) T (bitsMsb IV) X' h).flatten) := by
  obtain rfl : m = b * B.n := by simpa using congrArg List.length e
  have ok := blockKeys_ok (m := b * B.n) (d := B.k) B N T K
  have valid : (∃ key, blockKeys B N T K B.k (b * B.n) = .ok key) ↔ Rfc8645.CBC_ACPKM_Master.Valid B.n B.k N T b := by
    simp [ok, Rfc8645.CBC_ACPKM_Master.Valid, N.2, NeZero.pos, Nat.succ_le_iff, and_left_comm]
  have hX := pieces (e.trans (List.append_nil _).symm) IV
  constructor <;> refine agree (by simp) (fun Y e => valid.1 ?_) (fun h Y e => ?_) Y
  · exact ((CBC_iff ..).1 e).2.imp fun _ => And.left
  · obtain ⟨key, hk⟩ := valid.2 h
    have hY := pieces (e.trans (List.append_nil _).symm) IV
    refine (CBC_iff ..).2 ⟨Nat.dvd_mul_left .., key, hk, fun j hj => bitsMsb_inj ?_⟩
    rw [← hY.1 j (Nat.lt_of_mul_lt_mul_right hj), Rfc8645.CBC_ACPKM_Master_Encrypt_spec, hY.2, hX.1,
      blockKeys_eq B N T K hk j hj, ← xor, lift_bits]
  · simp only [CBC_Master.decrypt, bind_eq] at e; grind
  · obtain ⟨key, hk⟩ := valid.2 h
    have hY := pieces (e.trans (List.append_nil _).symm) IV
    simp only [CBC_Master.decrypt, bind_eq, require_eq, pure_eq, exists_const]
    refine ⟨Nat.dvd_mul_left .., key, hk, join_piece _ fun j hj => bitsMsb_inj ?_⟩
    rw [← hY.1 j (Nat.lt_of_mul_lt_mul_right hj)]
    simp only [Rfc8645.CBC_ACPKM_Master_Decrypt, Sp80038a.sequence, term, Vector.getElem_ofFn,
      Rfc8645.segments_ACPKM_Master, Rfc8645.section_eq h.1, Nat.add_sub_cancel, hX.2, blockKeys_eq B N T K hk j hj,
      lift_bits, ← xor, (piece_append ..).2]

private theorem cfb {P C : V m} {P' C' : Blocks B.n b r} (eP : (bitsMsb P).toList = P'.toBits)
    (eC : (bitsMsb C).toList = C'.toBits) (h : ∃ key, blockKeys B N T K B.k m = .ok key)
    (complete : ∀ j (hj : j < b - 1), C'.complete[j] = lift B.E (Rfc8645.masterKeys (lift B.E) (bitsMsb K) T B.k
      (j * B.n / N)) (#v[bitsMsb IV] ++ C'.complete)[j] ^^^ P'.complete[j])
    (final : C'.last = Standards.MSB r (lift B.E (Rfc8645.masterKeys (lift B.E) (bitsMsb K) T B.k
      ((b - 1) * B.n / N)) (#v[bitsMsb IV] ++ C'.complete)[b - 1]) (by simpa using P'.sizes.2.2) ^^^ P'.last) :
    CFB_Master.encrypt B N T K IV P = .ok C := by
  obtain ⟨key, hk⟩ := h
  have hP := pieces (eP.trans Vector.toList_append) IV; have hC := pieces (eC.trans Vector.toList_append) IV
  have := P'.sizes; have := (last eP).1; have := Nat.div_add_mod' ; have pos := NeZero.pos B.n
  refine (CFB_iff ..).2 ⟨key, hk, fun p hp => ?_⟩
  have lt := Nat.mod_lt p pos
  have key := blockKeys_eq B N T K hk (p / B.n) ((Nat.div_mul_le_self ..).trans_lt hp)
  by_cases h : p / B.n < b - 1
  · have := congrArg (·[p % B.n]) (complete _ h)
    simpa [hP.1, hC.1, hC.2, key, lift_bits, lt, Nat.div_add_mod, Bool.xor_comm] using this
  · have : p / B.n = b - 1 := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).2 (by
      rw [Nat.succ_mul]; omega))) (not_lt.1 h)
    have split := Nat.div_add_mod' p B.n
    rw [this] at key split ⊢
    have := congrArg (·[p % B.n]'(by omega)) final
    simpa [(last eP).2, (last eC).2, hC.2, key, lift_bits, split, Bool.xor_comm] using this

theorem CFB_ACPKM_Master (X' : Blocks B.n b r) (e : (bitsMsb X).toList = X'.toBits) :
    (CFB_Master.encrypt B N T K IV X = .ok Y ↔ ∃ h, (bitsMsb Y).toList =
      (Rfc8645.CFB_ACPKM_Master_Encrypt (lift B.E) N (bitsMsb K) T (bitsMsb IV) X' h).toBits) ∧
    (CFB_Master.decrypt B N T K IV X = .ok Y ↔ ∃ h, (bitsMsb Y).toList =
      (Rfc8645.CFB_ACPKM_Master_Decrypt (lift B.E) N (bitsMsb K) T (bitsMsb IV) X' h).toBits) := by
  have sizes := X'.sizes
  obtain rfl := (last e).1
  have valid : (∃ key, blockKeys B N T K B.k ((b - 1) * B.n + r) = .ok key) ↔
      Rfc8645.CFB_ACPKM_Master.Valid B.n B.k N T ((b - 1) * B.n + r) := by
    simp [blockKeys_ok, N.2, show 0 < r by omega]
  constructor <;> refine agree (by simp) (fun Y e => valid.1 ?_) (fun h Y e' => ?_) Y
  · exact ((CFB_iff ..).1 e).imp fun _ => And.left
  · have := Rfc8645.CFB_ACPKM_Master_Encrypt_spec (lift B.E) N (bitsMsb K) T (bitsMsb IV) X' h
    exact cfb B N T K IV e e' (valid.2 h) this.1 this.2
  · simp only [CFB_Master.decrypt, bind_eq] at e; grind
  · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    refine (inverse_CFB ..).2 (cfb B N T K IV e' e (valid.2 h) (fun j hj => ?_) ?_) <;>
      simp only [Rfc8645.CFB_ACPKM_Master_Decrypt, Sp80038a.sequence, term, Vector.getElem_ofFn,
        Rfc8645.segments_ACPKM_Master, Rfc8645.last_section h.1 sizes, Rfc8645.section_eq h.1] <;> ext <;> simp

end

section
variable [Rfc8645.OMAC.BlockSize n]

omit [Rfc8645.KeySize B.k] in
theorem R : bitsMsb (R n) = Rfc8645.R n := by
  have := Rfc8645.OMAC.BlockSize.mem (n := n)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl <;> simp only [Rfc8645.R, Nat.reduceEqDiff, ↓reduceDIte, Vector.cast_rfl] <;>
    decide +kernel

omit [Rfc8645.KeySize B.k] in
theorem Generate_Subkey (K1 : V n) (h) : bitsMsb (Generate_Subkey K1 r h) =
    Rfc8645.Generate_Subkey (bitsMsb K1) r h := by
  have := BlockSize.range (n := n)
  by_cases e : r = n
  · exact (congrArg _ (if_yes e ..)).trans (if_yes e ..).symm
  have shift : bitsMsb (K1 <<< 1) = Sp80038b.shiftLeft (bitsMsb K1) := by
    ext i hi; simp [Sp80038b.shiftLeft, List.getElem_append, hi, add_comm]
    exact fun h => by by_contra e; simp [BitVec.getMsbD_of_ge _ _ (not_lt.1 e)] at h
  have msb : Standards.MSB 1 (bitsMsb K1) = #v[K1.msb] := by ext i hi; simp [show i = 0 by omega, BitVec.msb]
  rw [(residue_bijective _).1 ((residue_subkey K1 (by omega) (by omega)).trans (residue_double ..).symm),
    Rfc8645.Generate_Subkey, if_no e, msb, ← shift, ← R, ← xor, double]
  cases K1.msb <;> simp

end

theorem OMAC_ACPKM_Master [Rfc8645.OMAC.BlockSize B.n] (M : V m) (M' : Blocks B.n b r)
    (e : (bitsMsb M).toList = M'.toBits) (Y) : OMAC_Master B N T K M = .ok Y ↔
    ∃ h, bitsMsb Y = Rfc8645.OMAC_ACPKM_Master (lift B.E) (bitsMsb K) N T M' h := by
  have hs := M'.sizes
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨rfl, final⟩ := last e
  have pos := NeZero.pos B.n
  have valid : (∃ key, blockKeys B N T K (B.k + B.n) ((b + 1 - 1) * B.n + r) = .ok key) ↔
      Rfc8645.OMAC_ACPKM_Master.Valid B.n B.k N T ((b + 1 - 1) * B.n + r) := by
    simp [blockKeys_ok, N.2, show 0 < r by omega]
  have count : ceilDiv ((b + 1 - 1) * B.n + r) B.n = b + 1 := (count_rest_unique rfl hs).1.symm
  have rest : (lastLength ((b + 1 - 1) * B.n + r) B.n).val = r := by
    rcases hs.2.2.eq_or_lt with rfl | h
    · simp [lastLength]
    · simp [lastLength, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt h, show r ≠ 0 by omega]
  have hM := (pieces (R := M'.last ++ [true]) (X := M ++ 1#1) (X' := M'.complete)
    (by simp [bitsMsb_append, e, Blocks.toBits]; rfl) 0).1
  simp only [OMAC_Master, bind_eq, require_eq, pure_eq, exists_const, (sizes B).2.2.2 ‹_›, true_and, count, rest]
  suffices ∀ key, blockKeys B N T K _ _ = .ok key → ∀ h, bitsMsb _ =
      Rfc8645.OMAC_ACPKM_Master (lift B.E) (bitsMsb K) N T M' h from
    ⟨fun ⟨key, hk, e⟩ => ⟨valid.1 ⟨_, hk⟩, e ▸ this key hk _⟩, fun ⟨h, e⟩ =>
      (valid.2 h).imp fun key hk => ⟨hk, bitsMsb_inj ((this key hk h).trans e.symm)⟩⟩
  intro key hk h
  have keys := blockKeys_eq B N T K hk
  simp only [Rfc8645.OMAC_ACPKM_Master, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, term,
    Vector.getElem_map, Rfc8645.segments_ACPKM_Master, Nat.add_sub_cancel, keys b (by simp; omega), feedback,
    ↓reduceIte, show ceilDiv (b * B.n + r) N = _ from
      (Rfc8645.last_section h.1 hs).trans (Rfc8645.section_eq h.1 b)]
  rw [← lift_bits, xor, xor, MSB, Generate_Subkey, LSB]
  congr 3
  · split <;> ext i hi
    · simp [final, hi, BitVec.getMsbD_append, mul_comm B.n, show ¬b * B.n + r ≤ b * B.n + i by omega]
    · simp only [Vector.getElem_cast, Vector.getElem_append]
      repeat' split
      all_goals simp [BitVec.getMsbD_append, mul_comm B.n, Nat.add_sub_add_left, *]
      all_goals first | omega | (split <;> omega)
  · refine (foldl_between (fun j C => C = bitsMsb (feedback 0 _ (j - 1))) _ (Nat.le_add_left ..)
      (by ext; simp [feedback]) fun j hj C ih => ?_).symm
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := Nat.mul_le_mul_right B.n (show j ≤ b by omega)
    simp only [ih, Nat.add_sub_cancel, feedback, Rfc8645.section_eq h.1, keys j (by simp; omega), hM,
      show ¬j + 1 = b + 1 by omega, ↓reduceIte]
    rw [← lift_bits B.E, MSB, xor, xor]
    congr 1; ext; simp [-getMsbD_piece]

end Standards.Rfc8645Second.Agree
