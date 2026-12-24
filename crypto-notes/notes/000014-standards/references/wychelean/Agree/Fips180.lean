import Agree.Bytes
import Standards.Fips180.Lemmas
import Wychelean.Hashes.SHA256.Basic
import Wychelean.Hashes.SHA512.Basic

/-! FIPS 180-4: SHA-256 and SHA-512. Their messages are `BitVec n`, whose most significant bit comes first. -/
namespace Agree.Fips180
open Standards Standards.Fips180
open Wychelean hiding Byte

variable {n : Nat}

theorem padding {l : Nat} (m : BitVec n) (k : Nat) (x : BitVec l) : (bitsMsb (m ++ 1#1 ++ 0#k ++ x)).toList =
    (bitsMsb m).toList ++ [1] ++ .replicate k 0 ++ (bitsMsb x).toList := by
  simp only [bitsMsb_append, Vector.toList_append]
  congr 2; exact List.ext_getElem (by simp) (by simp)

/-- A vector that is filled in order. -/
theorem fold_set {α β : Type} (c : α → β) (f : (t : Nat) → t < n → Vector α n → α) (init : Vector α n)
    (V : Vector β n) (h : ∀ t ht W, (∀ u (hu : u < t), c W[u] = V[u]) → c (f t ht W) = V[t]) :
    (Nat.fold n (init := init) fun t ht W => W.set t (f t ht W)).map c = V := by
  have (k : Nat) (hk : k ≤ n) (u : Nat) (hu : u < k) :
      c (Nat.fold k (init := init) fun t ht W => W.set t (f t (by omega) W))[u] = V[u] := by
    induction k generalizing u with
    | zero => omega
    | succ k ih =>
      rw [Nat.fold_succ, Vector.getElem_set]
      split
      · subst u; exact h _ _ _ (ih (by omega))
      · exact ih (by omega) u (by omega)
  ext1 u hu; simpa using this n (Nat.le_refl n) u hu

/-! ## SHA-256 -/

/-- Their words and their hash value, as ours. -/
abbrev words32 (v : Vector UInt32 n) : Vector (Word 32) n := v.map (·.toBitVec)
def state32 (s : Hashes.SHA256.State) : Vector (Word 32) 8 :=
  #v[s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec]

/-- Equations 4.2 to 4.7, on all words. -/
theorem sha256_functions (x y z : UInt32) :
    (Hashes.SHA256.Ch x y z).toBitVec = Ch x.toBitVec y.toBitVec z.toBitVec ∧
    (Hashes.SHA256.Maj x y z).toBitVec = Maj x.toBitVec y.toBitVec z.toBitVec ∧
    (Hashes.SHA256.upperSigma0 x).toBitVec = SHA256.Sigma0 x.toBitVec ∧
    (Hashes.SHA256.upperSigma1 x).toBitVec = SHA256.Sigma1 x.toBitVec ∧
    (Hashes.SHA256.lowerSigma0 x).toBitVec = SHA256.σ0 x.toBitVec ∧
    (Hashes.SHA256.lowerSigma1 x).toBitVec = SHA256.σ1 x.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 4.2.2. -/
theorem sha256_K : words32 Hashes.SHA256.K = SHA256.K := by decide +kernel

/-- 5.3.3. -/
theorem sha256_H0 : state32 Hashes.SHA256.H0 = SHA256.H0 := by decide +kernel

/-- 5.1.1, on every message that the standard admits. -/
theorem sha256_pad (m : BitVec n) (h) : (bitsMsb (Hashes.SHA256.padded m)).toList = pad512 (bitsMsb m) h := by
  obtain ⟨k, hk, hk', e⟩ := pad512_eq _ h
  obtain rfl : k = Hashes.SHA256.numZeros n := by
    simp only [Hashes.SHA256.numZeros, Hashes.SHA256.blockBits, Hashes.SHA256.lengthBits, Vector.length_toList] at *
    omega
  rw [e, Hashes.SHA256.padded, padding, Vector.length_toList]

/-- 5.2.1, on every string of whole blocks. -/
theorem sha256_parse (P : BitVec n) (h) :
    (Hashes.SHA256.parse P h).toList.map words32 = (parse512 (bitsMsb P)).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => Vector.ext fun j hj => bitsMsb_inj (Vector.ext fun k hk => ?_)
  have hi : i < n / 512 := by simpa using hi
  have h : n % 512 = 0 := h
  have hj : j < 16 := hj
  rw [Vector.getElem_toList, getElem_bitsMsb_parse512]
  simp [Hashes.SHA256.parse, Hashes.SHA256.bitsToBlock, ← BitVec.getLsbD_eq_getElem, show 31 - k < 32 by omega,
    show 512 - (j + 1) * 32 + (31 - k) < 512 by omega]
  congr 1; simp only [Hashes.SHA256.blockBits]; omega

/-- 6.2.2, step 1, on every block. -/
theorem sha256_schedule (M : Vector UInt32 16) :
    words32 (Hashes.SHA256.messageSchedule M) = SHA256.schedule (words32 M) 64 := by
  refine fold_set _ _ _ _ fun t ht W ih => ?_
  rw [SHA256.getElem_schedule]
  simp only [show t < Hashes.SHA256.blockWords ↔ t ≤ 15 from @Nat.lt_succ_iff t 15]
  split
  · simp
  · simp (disch := omega) only [← ih]; rfl

/-- 6.2.2, on every hash value and block. -/
theorem sha256_compress (s : Hashes.SHA256.State) (M : Vector UInt32 16) :
    state32 (Hashes.SHA256.compress s M) = SHA256.processBlock (state32 s) (words32 M) := by
  have := List.foldl_hom (fun s : Hashes.SHA256.State => (s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec,
      s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec))
    (g₁ := fun s (t : Fin 64) => Hashes.SHA256.round s Hashes.SHA256.K[t] (Hashes.SHA256.messageSchedule M)[t])
    (g₂ := fun s t => SHA256.round SHA256.K[t] (SHA256.schedule (words32 M) 64)[t] s) (l := List.finRange 64)
    (init := s) fun s t => by simp only [← sha256_K, ← sha256_schedule, Fin.getElem_fin, Vector.getElem_map]; rfl
  rw [SHA256.processBlock_eq, Hashes.SHA256.compress, Hashes.SHA256.rounds, Fin.foldl_eq_finRange_foldl]
  simp only [state32, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, this]
  exact Vector.ext fun | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => BitVec.add_comm ..

/-- 6.2.2, on every hash value and string of whole blocks. -/
theorem sha256_blocks (s : Hashes.SHA256.State) (P : BitVec n) (h) :
    state32 ((Hashes.SHA256.parse P h).foldl Hashes.SHA256.compress s) =
      SHA256.hashComputation (state32 s) (parse512 (bitsMsb P)) := by
  rw [SHA256.hashComputation_eq, ← sha256_parse P h, List.foldl_map, ← Vector.foldl_toList]
  exact (List.foldl_hom state32 fun s M => (sha256_compress s M).symm).symm

/-- 6.2, on every string of fewer than `2^64` bits. -/
theorem sha256_bits (m : BitVec n) (h : n < 2 ^ 64) :
    bitsMsb (Hashes.SHA256.sha256_bits m h) = SHA256 (bitsMsb m) := by
  have e := sha256_blocks Hashes.SHA256.H0 (Hashes.SHA256.padded m) (Hashes.SHA256.padded_aligned n)
  rw [sha256_pad m (by simpa), sha256_H0] at e
  simp only [SHA256, ← e, ← bitsMsb_append]; rfl

/-- 6.2, on every string of fewer than `2^61` bytes. -/
theorem sha256 (m : Vector UInt8 n) (h : 8 * n < 2 ^ 64) :
    bytes (Hashes.SHA256.sha256 m h) = SHA256.bytes (bytes m) (by bound) := by
  rw [Hashes.SHA256.sha256, toBytesBE, sha256_bits]; simp only [ofBytesBE]

/-! ## SHA-512 -/

/-- Their words and their hash value, as ours. -/
abbrev words64 (v : Vector UInt64 n) : Vector (Word 64) n := v.map (·.toBitVec)
def state64 (s : Hashes.SHA512.State) : Vector (Word 64) 8 :=
  #v[s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec]

/-- Equations 4.8 to 4.13, on all words. -/
theorem sha512_functions (x y z : UInt64) :
    (Hashes.SHA512.Ch x y z).toBitVec = Ch x.toBitVec y.toBitVec z.toBitVec ∧
    (Hashes.SHA512.Maj x y z).toBitVec = Maj x.toBitVec y.toBitVec z.toBitVec ∧
    (Hashes.SHA512.upperSigma0 x).toBitVec = SHA512.Sigma0 x.toBitVec ∧
    (Hashes.SHA512.upperSigma1 x).toBitVec = SHA512.Sigma1 x.toBitVec ∧
    (Hashes.SHA512.lowerSigma0 x).toBitVec = SHA512.σ0 x.toBitVec ∧
    (Hashes.SHA512.lowerSigma1 x).toBitVec = SHA512.σ1 x.toBitVec := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 4.2.3. -/
theorem sha512_K : words64 Hashes.SHA512.K = SHA512.K := by decide +kernel

/-- 5.3.5. -/
theorem sha512_H0 : state64 Hashes.SHA512.H0 = SHA512.H0 := by decide +kernel

/-- 5.1.2, on every message that the standard admits. -/
theorem sha512_pad (m : BitVec n) (h) : (bitsMsb (Hashes.SHA512.padded m)).toList = pad1024 (bitsMsb m) h := by
  obtain ⟨k, hk, hk', e⟩ := pad1024_eq _ h
  obtain rfl : k = Hashes.SHA512.numZeros n := by
    simp only [Hashes.SHA512.numZeros, Hashes.SHA512.blockBits, Hashes.SHA512.lengthBits, Vector.length_toList] at *
    omega
  rw [e, Hashes.SHA512.padded, padding, Vector.length_toList]

/-- 5.2.2, on every string of whole blocks. -/
theorem sha512_parse (P : BitVec n) (h) :
    (Hashes.SHA512.parse P h).toList.map words64 = (parse1024 (bitsMsb P)).toList := by
  refine List.ext_getElem (by simp) fun i hi _ => Vector.ext fun j hj => bitsMsb_inj (Vector.ext fun k hk => ?_)
  have hi : i < n / 1024 := by simpa using hi
  have h : n % 1024 = 0 := h
  have hj : j < 16 := hj
  rw [Vector.getElem_toList, getElem_bitsMsb_parse1024]
  simp [Hashes.SHA512.parse, Hashes.SHA512.bitsToBlock, ← BitVec.getLsbD_eq_getElem, show 63 - k < 64 by omega,
    show 1024 - (j + 1) * 64 + (63 - k) < 1024 by omega]
  congr 1; simp only [Hashes.SHA512.blockBits]; omega

/-- 6.4.2, step 1, on every block. -/
theorem sha512_schedule (M : Vector UInt64 16) :
    words64 (Hashes.SHA512.messageSchedule M) = SHA512.schedule (words64 M) 80 := by
  refine fold_set _ _ _ _ fun t ht W ih => ?_
  rw [SHA512.getElem_schedule]
  simp only [show t < Hashes.SHA512.blockWords ↔ t ≤ 15 from @Nat.lt_succ_iff t 15]
  split
  · simp
  · simp (disch := omega) only [← ih]; rfl

/-- 6.4.2, on every hash value and block. -/
theorem sha512_compress (s : Hashes.SHA512.State) (M : Vector UInt64 16) :
    state64 (Hashes.SHA512.compress s M) = SHA512.processBlock (state64 s) (words64 M) := by
  have := List.foldl_hom (fun s : Hashes.SHA512.State => (s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec,
      s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec))
    (g₁ := fun s (t : Fin 80) => Hashes.SHA512.round s Hashes.SHA512.K[t] (Hashes.SHA512.messageSchedule M)[t])
    (g₂ := fun s t => SHA512.round SHA512.K[t] (SHA512.schedule (words64 M) 80)[t] s) (l := List.finRange 80)
    (init := s) fun s t => by simp only [← sha512_K, ← sha512_schedule, Fin.getElem_fin, Vector.getElem_map]; rfl
  rw [SHA512.processBlock_eq, Hashes.SHA512.compress, Hashes.SHA512.rounds, Fin.foldl_eq_finRange_foldl]
  simp only [state64, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, this]
  exact Vector.ext fun | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => BitVec.add_comm ..

/-- 6.4.2, on every hash value and string of whole blocks. -/
theorem sha512_blocks (s : Hashes.SHA512.State) (P : BitVec n) (h) :
    state64 ((Hashes.SHA512.parse P h).foldl Hashes.SHA512.compress s) =
      SHA512.hashComputation (state64 s) (parse1024 (bitsMsb P)) := by
  rw [SHA512.hashComputation_eq, ← sha512_parse P h, List.foldl_map, ← Vector.foldl_toList]
  exact (List.foldl_hom state64 fun s M => (sha512_compress s M).symm).symm

/-- 6.4, on every string of fewer than `2^128` bits. -/
theorem sha512_bits (m : BitVec n) (h : n < 2 ^ 128) :
    bitsMsb (Hashes.SHA512.sha512_bits m h) = SHA512 (bitsMsb m) := by
  have e := sha512_blocks Hashes.SHA512.H0 (Hashes.SHA512.padded m) (Hashes.SHA512.padded_aligned n)
  rw [sha512_pad m (by simpa), sha512_H0] at e
  simp only [SHA512, SHA512.digest, ← e, ← bitsMsb_append]; rfl

/-- 6.4, on every string of fewer than `2^125` bytes. -/
theorem sha512 (m : Vector UInt8 n) (h : 8 * n < 2 ^ 128) :
    bytes (Hashes.SHA512.sha512 m h) = SHA512.bytes (bytes m) (by bound) := by
  rw [Hashes.SHA512.sha512, toBytesBE, sha512_bits]; simp only [ofBytesBE]

end Agree.Fips180
