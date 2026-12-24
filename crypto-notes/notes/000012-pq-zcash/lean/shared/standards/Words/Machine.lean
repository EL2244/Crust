import Words.Blake2b
import Words.Keccak

/-! KECCAK-p and BLAKE2b on lists of machine words and bytes, with the forms that compiled code runs. -/
namespace Words
open Standards Agree

/-- KECCAK-p[1600, n] on the lanes `l`. Missing lanes count as zero and further ones not at all. -/
def keccakU (n : Nat) (l : List UInt64) : List UInt64 := (keccakP n fun j => (l.getD j 0).toBitVec).map (⟨·⟩)

/-- The eight words of BLAKE2b's last state. -/
def blake2bU (nn : UInt8) (p₀ p₁ : UInt64) (s : List UInt8) : List UInt64 :=
  (blake2b nn.toBitVec p₀.toBitVec p₁.toBitVec (s.map (·.toBitVec))).toList.map (⟨·⟩)

theorem eq_map_mk {l : List UInt64} {y : List (BitVec 64)} (h : l.map (·.toBitVec) = y) : y.map (⟨·⟩) = l := by
  rw [← h, List.map_map]; exact List.map_id l

namespace Fast

def keccakConstants : List UInt64 := [1, 0x8082, 0x800000000000808A, 0x8000000080008000, 0x808B, 0x80000001, 0x8000000080008081,
  0x8000000000008009, 0x8A, 0x88, 0x80008009, 0x8000000A, 0x8000808B, 0x800000000000008B, 0x8000000000008089,
  0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800A, 0x800000008000000A, 0x8000000080008081,
  0x8000000000008080, 0x80000001, 0x8000000080008008]

/-- The last `n` of the 24 rounds. -/
def keccakRounds (n : Nat) (l : List UInt64) : List UInt64 :=
  let ro := fun (x k : UInt64) => x <<< k ||| x >>> (64 - k); let f := fun g => (Array.range 25).map g
  ((keccakConstants.drop (24 - n)).foldl (fun (a : Array UInt64) k =>
    let c := fun x => a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!
    let b := f fun j => let i := (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5); ro (a[i]! ^^^ c ((i + 4) % 5) ^^^ ro (c ((i + 1) % 5)) 1)
      #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14][i]!
    (f fun i => b[i]! ^^^ (~~~b[i / 5 * 5 + (i + 1) % 5]! &&& b[i / 5 * 5 + (i + 2) % 5]!)).modify 0 (· ^^^ k))
    (f (l.getD · 0))).toList

def keccakU (n : Nat) (l : List UInt64) : List UInt64 := if n ≤ 24 then keccakRounds n l else Words.keccakU n l

open Fips202 Lanes in
theorem keccakRounds_eq (n : Nat) (hn : n ≤ 24) (l : List UInt64) :
    lanes (bv (keccakRounds n l)) = KECCAK_p 1600 n (lanes (bv l)) := by
  have view (a : Array UInt64) : lanes (bv a.toList) = str fun j => ubit a[j]! := by
    rw [lanes_bv]; exact str_congr fun j _ _ _ => by simp [getElem!_def]; split <;> simp [*]; rfl
  have start : lanes (bv l) = str fun j => ubit ((Array.range 25).map (l.getD · 0))[j]! := by
    rw [lanes_bv]; exact str_congr fun j hj _ _ => by rw [getElem!_map_range _ hj]
  rw [keccakRounds, view, start]
  refine (foldl_eq (fun a j => ubit a[j]!) (·.toNat) _ (fun _ => True) (fun a k _ _ => ⟨trivial, ?_⟩) hn
    (by rw [List.map_drop]; rfl) _ trivial).2
  have rot : ∀ j < 25, (#[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14] :
      Array UInt64)[j]! = .ofNat (Keccak.offsets.getD j 0) := by decide
  refine word_round (fun x r => x <<< .ofNat r ||| x >>> (64 - .ofNat r)) (fun x r hr z hz => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) fun j hj => ?_
  · exact ubit_rot_ofNat x hr (toNat_sub hr) hz
  · have h1 : j / 5 * 5 + (j + 1) % 5 < 25 := by omega
    have h2 : j / 5 * 5 + (j + 2) % 5 < 25 := by omega
    rw [getElem!_modify _ _ (by simpa using hj)]
    simp only [← rot _ (source_lt _), getElem!_map_range _ hj, getElem!_map_range _ h1, getElem!_map_range _ h2]
    rfl

theorem length_keccakRounds (n l) : (keccakRounds n l).length = 25 := by
  rw [keccakRounds, Array.length_toList]
  exact List.foldlRecOn (motive := fun a : Array UInt64 => a.size = 25) _ _ (by simp) fun _ _ _ _ => by simp

/-- Little-endian words of a string, the last one filled with zeros. -/
def limbs (s : List UInt8) : List UInt64 := (List.range ((s.length + 7) / 8)).map fun i =>
  .ofNat (((s.drop (8 * i)).take 8).foldr (fun b n => b.toNat + 256 * n) 0)

/-- The chain with a counter of one word. -/
def blake2bLoop (nn : UInt8) (p₀ p₁ : UInt64) (s : List UInt8) : List UInt64 :=
  let iv : Array UInt64 := #[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]
  let n := (s.length - 1) / 128; let ro := fun (x k : UInt64) => x >>> k ||| x <<< (64 - k)
  ((List.range (n + 1)).foldl (fun (h : Array UInt64) j => let m := limbs ((s.drop (128 * j)).take 128)
    let v := (List.range 192).foldl (fun (v : Array UInt64) i =>
      let a := i / 2 % 4; let p := fun k => 4 * k + (a + k * (i / 8 % 2)) % 4
      let A := v[a]! + v[p 1]! + m.getD ([0xfedcba9876543210, 0x357b20c16df984ae, 0x491763eadf250c8b, 0x8f04a562ebcd1397,
        0xd386cb1efa427509, 0x91ef57d438b0a6c2, 0xb8293670a4def15c, 0xa2684f05931ce7bd, 0x5a417d2c803b9ef6,
        0x0dc3e9bf5167482a][i / 16 % 10]! / 16 ^ (i % 16) % 16) 0
      let D := ro (v[p 3]! ^^^ A) [32, 16][i % 2]!; let C := v[p 2]! + D
      (((v.set! a A).set! (p 1) (ro (v[p 1]! ^^^ C) [24, 63][i % 2]!)).set! (p 2) C).set! (p 3) D)
      (((h ++ iv).modify 12 (· ^^^ .ofNat (min s.length (128 * j + 128)))).modify 14 fun x => if j = n then ~~~x else x)
    h.mapIdx fun i x => x ^^^ v[i]! ^^^ v[i + 8]!)
    (((iv.modify 0 (· ^^^ 0x01010000 ^^^ nn.toUInt64)).modify 6 (· ^^^ p₀)).modify 7 (· ^^^ p₁))).toList

def blake2bU (nn : UInt8) (p₀ p₁ : UInt64) (s : List UInt8) : List UInt64 :=
  if s.length < 2 ^ 64 then blake2bLoop nn p₀ p₁ s else Words.blake2bU nn p₀ p₁ s

section
open Rfc7693 Blake2b
attribute [local instance] BLAKE2b

theorem limbs_eq (s : List UInt8) (i : Nat) (j : Fin 16) : ((limbs ((s.drop (128 * i)).take 128)).getD j 0).toBitVec =
    (Blake2b.block (s.map (·.toBitVec)) i)[j] := by
  have v (s : List UInt8) : natOfBytesLE (s.map (·.toBitVec)) = s.foldr (fun b n => b.toNat + 256 * n) 0 := by
    rw [natOfBytesLE, List.foldr_map]; rfl
  have e : (((s.drop (128 * i)).take 128).drop (8 * j)).take 8 = (s.drop (128 * i + 8 * j)).take 8 := by
    rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
  rw [Blake2b.block, Fin.getElem_fin, Vector.getElem_ofFn, ← List.map_drop, ← List.map_take, v, ← e, limbs]
  generalize (s.drop (128 * i)).take 128 = t
  by_cases c : j < (t.length + 7) / 8
  · simp [c]; rfl
  · simp [c, List.drop_eq_nil_of_le (show t.length ≤ 8 * j by omega)]

theorem blake2bLoop_eq (nn p₀ p₁) (s : List UInt8) (h : s.length < 2 ^ 64) : (blake2bLoop nn p₀ p₁ s).map (·.toBitVec) =
    (chain (personal (nn.toBitVec.setWidth 64) p₀.toBitVec p₁.toBitVec) (s.map (·.toBitVec))).toList := by
  have table : ∀ i < 192, ([0xfedcba9876543210, 0x357b20c16df984ae, 0x491763eadf250c8b, 0x8f04a562ebcd1397,
      0xd386cb1efa427509, 0x91ef57d438b0a6c2, 0xb8293670a4def15c, 0xa2684f05931ce7bd, 0x5a417d2c803b9ef6,
      0x0dc3e9bf5167482a][i / 16 % 10]! / 16 ^ (i % 16) % 16 : Nat) = (order i).val ∧
      ([32, 16][i % 2]! : UInt64) = .ofNat (if i % 2 = 0 then 32 else 16) ∧
      ([24, 63][i % 2]! : UInt64) = .ofNat (if i % 2 = 0 then 24 else 63) ∧ i / 2 % 4 = (place (i / 2 % 8) 0).val ∧
      ∀ k < 4, 4 * k + (i / 2 % 4 + k * (i / 8 % 2)) % 4 = (place (i / 2 % 8) k).val := by decide +kernel
  have apart : ∀ j < 8, (place j 0).val ≠ place j 1 ∧ (place j 0).val ≠ place j 2 ∧ (place j 0).val ≠ place j 3 ∧
    (place j 1).val ≠ place j 2 ∧ (place j 1).val ≠ place j 3 ∧ (place j 2).val ≠ place j 3 := by decide
  rw [blake2bLoop]
  dsimp only
  generalize hz : List.foldl _ _ (List.range (_ + 1)) = z
  suffices e : z.size = 8 ∧ vec 8 z = chain (personal (nn.toBitVec.setWidth 64) p₀.toBitVec p₁.toBitVec)
      (s.map (·.toBitVec)) by
    rw [← e.2]
    match z, e.1 with
    | ⟨[_, _, _, _, _, _, _, _]⟩, _ => rfl
  rw [← hz, ← List.length_map (·.toBitVec), show personal _ p₀.toBitVec p₁.toBitVec = vec 8 _ from ?_]
  refine chain_eq (by simpa using h) (by decide) (fun j v => (List.range 192).foldl _ v)
    (fun j v hv => (foldl_vec _ (fun v hv i hi => ⟨by simpa using hv, ?_⟩) v hv).2) _ (by simp)
  · obtain ⟨t1, t2, t3, t4, t5⟩ := table i (List.mem_range.1 hi)
    rw [t1, t2, t3, t5 1 (by omega), t5 2 (by omega), t5 3 (by omega), t4, step, half_eq _ _ _ _ (apart _ (by omega)),
      vec_set (by simp [hv]), vec_set (by simp [hv]), vec_set (by simp [hv]), vec_set hv, ← limbs_eq]
    have r (x) (a b : Nat) (ha : 0 < a ∧ a < 64) (hb : 0 < b ∧ b < 64) := ro_eq x (if i % 2 = 0 then a else b) (by split <;> omega)
    simp only [getElem_vec, ← r _ 32 16 (by omega) (by omega), ← r _ 24 63 (by omega) (by omega), ← UInt64.toBitVec_add,
      ← UInt64.toBitVec_xor, ro]
  · rfl

end
end Fast

@[csimp] theorem keccakU_eq_fast : @keccakU = @Fast.keccakU := funext fun n => funext fun l => by
  rw [Fast.keccakU]; split
  next h =>
    refine eq_map_mk (eq_keccakP (by rw [List.length_map, Fast.length_keccakRounds]) ?_)
    rw [string_eq]; exact (Fast.keccakRounds_eq n h l).trans (congrArg _ (Lanes.lanes_bv l))
  next => rfl

@[csimp] theorem blake2bU_eq_fast : @blake2bU = @Fast.blake2bU := by
  funext nn p₀ p₁ s
  rw [Fast.blake2bU]; split
  next h => rw [blake2bU, blake2b_eq]; exact eq_map_mk (Fast.blake2bLoop_eq nn p₀ p₁ s h)
  next => rfl

end Words
