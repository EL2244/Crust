import Agree.Fips202
import Standards.Fips203.Lemmas
import Wychelean.Hashes.SHA3.XOF

/-! Their incremental sponge at width 1600, against Algorithm 8 with pad10*1, over any two functions that agree. -/
namespace Agree.Fips202
open Standards Standards.Fips202
open Wychelean.Hashes Wychelean.Hashes.SHA3 Wychelean.Hashes.SHA3.Incremental

/-- The outputs of one call of `squeeze` for each length in a list, one after the other. -/
def squeezes {σ α : Type} (squeeze : σ → (d : Nat) → σ × Vector α d) : σ → List Nat → List α
  | _, [] => []
  | s, d :: ds => (squeeze s d).2.toList ++ squeezes squeeze (squeeze s d).1 ds

section
variable {r : Nat} (hr : 0 < r ∧ r < 1600)

/-- Their state `s` has absorbed `N`: step 6 has run on the whole blocks `P` of `N`, and the rest is pending. -/
def Absorbed (F : Vector Bool 1600 → Vector Bool 1600) (N : Bits) (s : sponge.absorbingState r) : Prop :=
  ∃ hr P, r ∣ P.length ∧ N = P ++ s.pending.toList ∧ bitsLsb s.S = Standards.Fips202.absorb F r hr P

/-- Their state `s` has absorbed and padded `N`, and given out `t` bits: `k` whole blocks and `s.x` bits more. -/
def Squeezed (F : Vector Bool 1600 → Vector Bool 1600) (N : Bits) (t : Nat) (s : sponge.squeezingState r) : Prop :=
  ∃ (_ : NeZero r) (hr : r < 1600) (k : Nat), t = r * k + s.x ∧
    bitsLsb s.S = Nat.repeat F k (Standards.Fips202.absorb F r hr (N ++ pad10s1 r N.length))

variable {F : Vector Bool 1600 → Vector Bool 1600} {f : BitVec 1600 → BitVec 1600}
  (hf : ∀ S, bitsLsb (f S) = F (bitsLsb S)) {N : Bits}

/-- Step 6 on one more block. -/
theorem absorb_block {P : Bits} (hP : r ∣ P.length) (X : Vector Bool r) : Standards.Fips202.absorb F r hr.2 (P ++ X) =
    F (Standards.Fips202.absorb F r hr.2 P ^^^ (X ++ zeros (1600 - r)).cast (by omega)) := by
  obtain ⟨k, hk⟩ := hP
  have e : (List.finRange ((P ++ X.toList).length / r)).map (block r (P ++ X.toList)) =
      (List.finRange (P.length / r)).map (block r P) ++ [X] :=
    List.ext_getElem (by simp [Nat.add_div_right _ hr.1]) fun i _ hi => Vector.toList_inj.1 (by
      have : i ≤ k := by simpa [hk, Nat.mul_div_cancel_left _ hr.1, Nat.lt_succ_iff] using hi
      by_cases h : i = k
      · simp [hk, h, Nat.mul_div_cancel_left _ hr.1, List.take_of_length_le]
      · have := Nat.mul_le_mul_left r (show i + 1 ≤ k by omega)
        have : i < P.length / r := by rw [hk, Nat.mul_div_cancel_left _ hr.1]; omega
        simp [List.getElem_append_left, this, List.drop_append, List.take_append,
          show r - (P.length - r * i) = 0 by rw [Nat.mul_succ] at *; omega])
  have := congrArg (List.foldl (fun S (Y : Vector Bool r) => F (S ^^^ (Y ++ zeros (1600 - r)).cast (by omega)))
    (zeros 1600)) e
  simpa only [Standards.Fips202.absorb, List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil] using this

/-- Step 5. -/
theorem init : Absorbed F [] (sponge.init r hr) :=
  ⟨hr.2, [], Nat.dvd_zero _, rfl, by
    ext; simp [sponge.init, Standards.Fips202.absorb, List.eq_nil_of_length_eq_zero (l := List.finRange (0 / r))]⟩

include hf

include hr in
theorem full {s : sponge.absorbingState r} (h : Absorbed F N s) {M : Bits} {X : Array Bool}
    (hX : X.toList = s.pending.toList ++ M) (len : X.size = r) {h'} :
    Absorbed F (N ++ M) (r := r) ⟨f (s.S ^^^ sponge.blockMask X), #[], h'⟩ := by
  obtain ⟨_, P, hP, rfl, hS⟩ := h
  subst len
  refine ⟨hr.2, P ++ X.toVector, by simpa using Nat.dvd_add hP (Nat.dvd_refl _), by simp [hX], ?_⟩
  rw [absorb_block hr hP, hf, ← hS, ← ofBitsLE X.toVector]
  refine congrArg F ?_; ext i hi
  by_cases h : i < X.size <;> simp [sponge.blockMask, h, BitVec.getLsbD_of_ge, Nat.not_lt.1]

/-- Steps 4 to 6, one bit at a time. -/
theorem absorbBit {s} (h : Absorbed F N s) (x : Bool) : Absorbed F (N ++ [x]) (sponge.absorbBit f r hr s x) := by
  simp only [sponge.absorbBit]
  split
  next len => exact full hr hf h (by simp) len
  next => obtain ⟨_, P, hP, rfl, hS⟩ := h; exact ⟨hr.2, P, hP, by simp, hS⟩

/-- Steps 4 to 6, for every string `M` that follows. -/
theorem absorb {s} (h : Absorbed F N s) (M : Bits) : Absorbed F (N ++ M) (sponge.absorb f r hr s M) := by
  fun_induction sponge.absorb f r hr s M generalizing N with
  | case1 => obtain ⟨_, P, hP, rfl, hS⟩ := h; exact ⟨hr.2, P, hP, by simp, hS⟩
  | case2 s M k chunk len X S ih =>
    have := s.h_pending
    have := ih (full hr hf h (M := chunk) (by simp [X]) (by simp [X, chunk, k] at *; omega))
    rwa [List.append_assoc, List.take_append_drop] at this

/-- Steps 1 to 7, for every suffix. -/
theorem finalize {s} (h : Absorbed F N s) (suffix : Bits) :
    Squeezed F (N ++ suffix) 0 (sponge.finalize f r hr s suffix) := by
  have : NeZero r := ⟨by omega⟩
  have h := absorb hr hf h suffix
  simp only [sponge.finalize]
  generalize sponge.absorb f r hr s suffix = s, N ++ suffix = N at h ⊢
  have pad : (Internal.«pad10*1» r s.pending.size).toBitsLE.toList = pad10s1 r N.length := by
    obtain ⟨_, _, ⟨k, hk⟩, rfl, _⟩ := h
    have e : (-((r * k + s.pending.size : Nat) : Int) - 2) % r = (-s.pending.size - 2) % r := by
      rw [← Int.add_mul_emod_self_left _ r k]; congr 1; simp; omega
    rw [toBitsLE, pad, List.length_append, hk]
    simp only [pad10s1, val_mod, Array.length_toList, Vector.toList_replicate, e]
  obtain ⟨_, P, hP, e, hS⟩ := absorb hr hf h (pad10s1 r N.length)
  rw [← pad] at e hS
  have := (pad10s1_isRule.multiple r N.length).2
  rw [← List.length_append, ← pad, e, List.length_append, ← Nat.dvd_add_iff_right hP] at this
  rw [List.length_eq_zero_iff.1 (Nat.eq_zero_of_dvd_of_lt this (sponge.absorbingState.h_pending _)),
    List.append_nil] at e
  exact ⟨_, hr.2, 0, rfl, by rw [hS, ← e, pad]; rfl⟩

omit hf in
theorem Squeezed.get {t} {s : sponge.squeezingState r} (h : Squeezed F N t s) {i d} (hi : s.x + i < r) (hd) :
    (SPONGE F pad10s1 r N d hr)[t + i]'hd = s.S.getLsbD (s.x + i) := by
  obtain ⟨_, _, k, rfl, hS⟩ := h
  simp [getElem_SPONGE, Nat.add_assoc, Nat.mul_add_div hr.1, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, ← hS,
    ← BitVec.getLsbD_eq_getElem]

theorem Squeezed.next {t} {s : sponge.squeezingState r} (h : Squeezed F N t s) (hx : s.x = r) :
    Squeezed F N t (r := r) ⟨f s.S, 0, Nat.zero_le r⟩ := by
  obtain ⟨_, hr, k, rfl, hS⟩ := h
  exact ⟨_, hr, k + 1, by simp [hx, Nat.mul_succ], by rw [hf, hS]; rfl⟩

omit hf in
theorem Squeezed.add {t} {s : sponge.squeezingState r} (h : Squeezed F N t s) (d x hx) (e : x = s.x + d) :
    Squeezed F N (t + d) (r := r) ⟨s.S, x, hx⟩ := by
  obtain ⟨_, hr, k, rfl, hS⟩ := h
  exact ⟨_, hr, k, by simp [e, Nat.add_assoc], hS⟩

/-- Steps 8 to 10, one bit at a time. -/
theorem squeezeBit {t s} (h : Squeezed F N t s) : Squeezed F N (t + 1) (sponge.squeezeBit f r hr s).1 ∧
    (sponge.squeezeBit f r hr s).2 = (SPONGE F pad10s1 r N (t + 1) hr)[t] := by
  have := s.hx
  unfold sponge.squeezeBit
  split
  next hx => exact ⟨(h.next hf hx).add 1 _ _ rfl, ((h.next hf hx).get hr (i := 0) hr.1 _).symm⟩
  next => exact ⟨h.add 1 _ _ rfl, (h.get hr (i := 0) (by omega) _).symm⟩

theorem squeezeList {t s} (h : Squeezed F N t s) (d : Nat) : Squeezed F N (t + d) (sponge.squeezeList f r hr s d).1 ∧
    ∀ e, t + d ≤ e → (sponge.squeezeList f r hr s d).2 = ((SPONGE F pad10s1 r N e hr).toList.drop t).take d := by
  have get {t} {s : sponge.squeezingState r} (h : Squeezed F N t s) (d e) (hd : s.x + d ≤ r) (he : t + d ≤ e) :
      sponge.outputBits s.S s.x d = ((SPONGE F pad10s1 r N e hr).toList.drop t).take d :=
    List.ext_getElem (by simp [sponge.outputBits]; omega) fun i hi _ => by
      have : i < d := by simpa [sponge.outputBits] using hi
      simp [sponge.outputBits, toBitsLE, h.get hr (show s.x + i < r by omega)]
  fun_induction sponge.squeezeList f r hr s d generalizing t with
  | case1 => exact ⟨h, by simp⟩
  | case2 s d _ hx ih => exact ih (h.next hf hx)
  | case3 s d _ _ k hd => have := s.hx; exact ⟨h.add d _ _ rfl, fun e => get h d e (by omega)⟩
  | case4 s d _ _ k hd Z s' Z' e ih =>
    have := s.hx
    have ih := ih (h.add k r _ (by omega))
    simp only [e, show t + k + (d - k) = t + d by omega] at ih
    refine ⟨ih.1, fun e he => ?_⟩
    rw [ih.2 e he, show Z = _ from get h k e (by omega) (by omega), ← List.drop_drop, ← List.take_add,
      Nat.add_sub_cancel' (by omega)]

/-- Steps 8 to 10: the next `d` bits of the output, for every `d`. -/
theorem squeeze {t s} (h : Squeezed F N t s) (d : Nat) : Squeezed F N (t + d) (sponge.squeeze f r hr s d).1 ∧
    (sponge.squeeze f r hr s d).2.toList = (SPONGE F pad10s1 r N (t + d) hr).toList.drop t :=
  ⟨(squeezeList hr hf h d).1, ((squeezeList hr hf h d).2 _ (Nat.le_refl _)).trans (List.take_of_length_le (by simp))⟩

theorem squeezes_eq {t s} (h : Squeezed F N t s) (ds : List Nat) :
    squeezes (sponge.squeeze f r hr) s ds = (SPONGE F pad10s1 r N (t + ds.sum) hr).toList.drop t := by
  induction ds generalizing t s with
  | nil => simp [squeezes]
  | cons d ds ih =>
    rw [squeezes, ih (squeeze hr hf h d).1, (squeeze hr hf h d).2]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    by_cases hi : i < d <;> simp [getElem_SPONGE, hi, Nat.add_assoc, Nat.add_sub_cancel', Nat.not_lt.1]

/-- Algorithm 8: any calls of absorb, then finalize, then any calls of squeeze give the output of one call. -/
theorem stream (Ms : List Bits) (suffix : Bits) (ds : List Nat) :
    squeezes (sponge.squeeze f r hr)
      (sponge.finalize f r hr (Ms.foldl (sponge.absorb f r hr) (sponge.init r hr)) suffix) ds =
    (SPONGE F pad10s1 r (Ms.flatten ++ suffix) ds.sum hr).toList := by
  have all {N s} (h : Absorbed F N s) : Absorbed F (N ++ Ms.flatten) (Ms.foldl (sponge.absorb f r hr) s) := by
    induction Ms generalizing N s with
    | nil => simpa using h
    | cons M Ms ih => simpa using ih (absorb hr hf h M)
  rw [squeezes_eq hr hf (finalize hr hf (all (init hr)) suffix), Nat.zero_add]; rfl

theorem squeezeBytes {t s} (h : Squeezed F N (8 * t) s) (ℓ : Nat) :
    Squeezed F N (8 * (t + ℓ)) (sponge.squeeze f r hr s (8 * ℓ)).1 ∧
      (bytes (Wychelean.bitsToBytes (sponge.squeeze f r hr s (8 * ℓ)).2)).toList =
        (bytesOfBitsLsb (SPONGE F pad10s1 r N (8 * (t + ℓ)) hr)).toList.drop t := by
  refine ⟨Nat.mul_add .. ▸ (squeeze hr hf h _).1, bitsOfBytesLsb_inj ?_⟩
  rw [bitsToBytes, bitsOfBytesLsb_drop, bitsOfBytesLsb_bytesOfBitsLsb, bitsOfBytesLsb_bytesOfBitsLsb,
    (squeeze hr hf h _).2, Nat.mul_add]

/-- The same on bytes, in the order of B.1. -/
theorem streamBytes (Ms : List (Array UInt8)) (suffix : Bits) (ℓs : List Nat) :
    (squeezes (fun s ℓ => (sponge.squeeze f r hr s (8 * ℓ)).map id Wychelean.bitsToBytes)
      (sponge.finalize f r hr (Ms.foldl (fun s M => sponge.absorb f r hr s (Wychelean.bytesToBits M.toVector).toList)
        (sponge.init r hr)) suffix) ℓs).map (·.toBitVec) =
    (bytesOfBitsLsb (SPONGE F pad10s1 r (bitsOfBytesLsb (Ms.flatMap fun M => bytes M.toVector) ++ suffix)
      (8 * ℓs.sum) hr)).toList := by
  have sum : (ℓs.map (8 * ·)).sum = 8 * ℓs.sum := by induction ℓs <;> simp_all [Nat.mul_add]
  have out (s) : bitsOfBytesLsb ((squeezes (fun s ℓ => (sponge.squeeze f r hr s (8 * ℓ)).map id
      Wychelean.bitsToBytes) s ℓs).map (·.toBitVec)) = squeezes (sponge.squeeze f r hr) s (ℓs.map (8 * ·)) := by
    clear sum; induction ℓs generalizing s with
    | nil => rfl
    | cons ℓ ℓs ih =>
      simp only [squeezes, List.map_append, List.map_cons, bitsOfBytesLsb_append, ih, ← Vector.toList_map,
        Prod.map_fst, Prod.map_snd, id]
      rw [← bytes, bitsToBytes, bitsOfBytesLsb_bytesOfBitsLsb]
  refine bitsOfBytesLsb_inj ?_
  rw [out, ← List.foldl_map, stream hr hf, sum, bitsOfBytesLsb_bytesOfBitsLsb]
  simp only [bytesToBits, bitsOfBytesLsb, List.flatMap_assoc]; rfl
end

/-! ## SHAKE on bytes -/

/-- Their state has absorbed the bytes `B`, and after that given out `t` bytes. -/
abbrev AbsorbedBytes (c : Nat) (B : Bytes) (s : sponge.absorbingState (1600 - c)) :=
  Absorbed (KECCAK_p 1600 24) (bitsOfBytesLsb B) s
abbrev SqueezedBytes (c : Nat) (B : Bytes) (t : Nat) (s : sponge.squeezingState (1600 - c)) :=
  Squeezed (KECCAK_p 1600 24) (bitsOfBytesLsb B ++ [1, 1, 1, 1]) (8 * t) s

variable {B : Bytes} {n t : Nat}

theorem SHAKE128.init : AbsorbedBytes 256 [] SHAKE128.init := Fips202.init _
theorem SHAKE128.absorb {s} (h : AbsorbedBytes 256 B s) (M : Vector UInt8 n) :
    AbsorbedBytes 256 (B ++ bytes M) (SHAKE128.absorb s M) := by
  rw [AbsorbedBytes, bitsOfBytesLsb_append, ← bytesToBits]; exact Fips202.absorb _ (keccak_f .w1600) h _
theorem SHAKE128.finalize {s} (h : AbsorbedBytes 256 B s) : SqueezedBytes 256 B 0 (SHAKE128.finalize s) :=
  Fips202.finalize _ (keccak_f .w1600) h _
theorem SHAKE128.squeeze {s} (h : SqueezedBytes 256 B t s) (ℓ : Nat) :
    SqueezedBytes 256 B (t + ℓ) (SHAKE128.squeeze s ℓ).1 ∧ (bytes (SHAKE128.squeeze s ℓ).2).toList =
      (bytesOfBitsLsb (Standards.Fips202.SHAKE128 (bitsOfBytesLsb B) (8 * (t + ℓ)))).toList.drop t :=
  squeezeBytes _ (keccak_f .w1600) h ℓ

/-- 6.2: for all byte strings absorbed and all lengths squeezed. -/
theorem SHAKE128.stream (Ms : List (Array UInt8)) (ℓs : List Nat) :
    (squeezes SHA3.SHAKE128.squeeze (SHA3.SHAKE128.finalize
      (Ms.foldl (SHA3.SHAKE128.absorb · ·.toVector) SHA3.SHAKE128.init)) ℓs).map (·.toBitVec) =
    (bytesOfBitsLsb (Standards.Fips202.SHAKE128
      (bitsOfBytesLsb (Ms.flatMap fun M => bytes M.toVector)) (8 * ℓs.sum))).toList :=
  streamBytes _ (keccak_f .w1600) Ms _ ℓs

/-- FIPS 203, Algorithm 2, on the same inputs. -/
theorem SHAKE128example (Ms : List (Array UInt8)) (ℓs : List Nat) :
    (squeezes SHA3.SHAKE128.squeeze (SHA3.SHAKE128.finalize
      (Ms.foldl (SHA3.SHAKE128.absorb · ·.toVector) SHA3.SHAKE128.init)) ℓs).map (·.toBitVec) =
    Fips203.SHAKE128example (Ms.map fun M => bytes M.toVector) ℓs := by
  rw [SHAKE128.stream, Fips203.SHAKE128example_eq]; rfl

theorem SHAKE256.init : AbsorbedBytes 512 [] SHAKE256.init := Fips202.init _
theorem SHAKE256.absorb {s} (h : AbsorbedBytes 512 B s) (M : Vector UInt8 n) :
    AbsorbedBytes 512 (B ++ bytes M) (SHAKE256.absorb s M) := by
  rw [AbsorbedBytes, bitsOfBytesLsb_append, ← bytesToBits]; exact Fips202.absorb _ (keccak_f .w1600) h _
theorem SHAKE256.finalize {s} (h : AbsorbedBytes 512 B s) : SqueezedBytes 512 B 0 (SHAKE256.finalize s) :=
  Fips202.finalize _ (keccak_f .w1600) h _
theorem SHAKE256.squeeze {s} (h : SqueezedBytes 512 B t s) (ℓ : Nat) :
    SqueezedBytes 512 B (t + ℓ) (SHAKE256.squeeze s ℓ).1 ∧ (bytes (SHAKE256.squeeze s ℓ).2).toList =
      (bytesOfBitsLsb (Standards.Fips202.SHAKE256 (bitsOfBytesLsb B) (8 * (t + ℓ)))).toList.drop t :=
  squeezeBytes _ (keccak_f .w1600) h ℓ

/-- 6.2: for all byte strings absorbed and all lengths squeezed. -/
theorem SHAKE256.stream (Ms : List (Array UInt8)) (ℓs : List Nat) :
    (squeezes SHA3.SHAKE256.squeeze (SHA3.SHAKE256.finalize
      (Ms.foldl (SHA3.SHAKE256.absorb · ·.toVector) SHA3.SHAKE256.init)) ℓs).map (·.toBitVec) =
    (bytesOfBitsLsb (Standards.Fips202.SHAKE256
      (bitsOfBytesLsb (Ms.flatMap fun M => bytes M.toVector)) (8 * ℓs.sum))).toList :=
  streamBytes _ (keccak_f .w1600) Ms _ ℓs

end Agree.Fips202
