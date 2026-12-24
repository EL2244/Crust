import Standards.Basic.Lsb
import Forms.KeccakLanes
import Forms.MlDsa
import MlDsaRelation
/-! The relation R holds, and the verifier accepts, for the key and the response that are zero. -/
namespace HiddenSigRelation.Example
open Standards Standards.Fips204 Words.Ball
open Agree.MlDsa (threeBytes getElem_G RejNTTPoly_iff ExpandA_iff toList_BytesToBits)
set_option maxRecDepth 100000

/-! SHAKE on lists, which the kernel runs. -/

def bytes : Nat → Bits → Bytes
  | 0, _ => []
  | n + 1, X => .ofNat 8 (natOfBitsLsb (X.take 8)) :: bytes n (X.drop 8)

section
open Fips202 Fips202.Fast
def add (s : Lanes) (X : Bits) : Lanes := .of fun x y => s.lane x y ^^^ .ofNat (natOfBitsLsb X >>> (64 * (5 * y + x)))

def out (s : Lanes) (k : Nat) : Bits :=
  if k ≤ 1600 then (List.range k).map ((List.range 25).foldr (fun i n => 2 ^ 64 * n + (s.lane i (i / 5)).toNat) 0).testBit
  else s.out k

def shake (c : Nat) [NeZero (1600 - c)] (M : Bits) (n : Nat) : Bytes :=
  let N := M ++ [true, true, true, true]
  bytes n (sponge (permute 24) add out (1600 - c) zero (N ++ pad10s1 (1600 - c) N.length) (8 * n))

theorem add_eq : add = Lanes.add := by
  funext s X
  have h (j) (hj : j < 25) : (packs 25 X).toArray.getD j 0 = .ofNat (natOfBitsLsb X >>> (64 * j)) := by
    rw [getD_packs _ _ hj]
    refine UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun z hz => ?_)
    rw [getLsbD_pack _ _ hz, UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, testBit_natOfBitsLsb]
    simp
  simp (disch := decide) only [add, Lanes.add, Lanes.of, h]

theorem out_eq : out = Lanes.out := by
  funext s k
  rw [out]; split
  next hk =>
    refine List.ext_getElem (by simp [Lanes.out]) fun i hi _ => ?_
    have hi : i < k := by simpa using hi
    have := Agree.Lanes.nat_foldr (f := fun i => (s.lane i (i / 5)).toNat) (n := 25) (fun _ _ => UInt64.toNat_lt _)
      (fun _ _ _ => rfl) (j := i / 64) (z := i % 64) (by omega) (by omega)
    rw [Agree.Lanes.nat, Nat.div_add_mod] at this
    simp only [Lanes.out, List.getElem_map, List.getElem_range, List.getElem_ofFn, this, bit_eq _ (Nat.mod_lt i (by decide))]
    simp [show i / 64 < 25 by omega, BitVec.getLsbD]
  next => rfl
end

def triples : Bytes → List (Option (Z q))
  | a :: b :: c :: r => CoeffFromThreeBytes a b c :: triples r
  | _ => []

theorem bytes_eq (n : Nat) (X : Bits) : bytes n X =
    (List.range n).map fun i => .ofNat 8 (natOfBitsLsb ((X.drop (8 * i)).take 8)) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => simp [bytes, ih, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]

theorem toList_bytes {n} (X : Vector Bool (8 * n)) : (bytesOfBitsLsb X).toList = bytes n X.toList := by
  rw [bytes_eq]
  refine List.ext_getElem (by simp) fun i h _ => ?_
  simp only [bytesOfBitsLsb, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, List.getElem_range]
  congr 2
  exact List.ext_getElem (by simp at h ⊢; omega) (by simp)

theorem bits_eq (M n) : (H.bits M n).toList = shake 512 M n := by
  rw [shake, add_eq, out_eq, Fips202.Fast.sponge_lanes _ _ _ (by decide)]; exact toList_bytes _
theorem H_eq (M n) : (H M n).toList = shake 512 (bitsOfBytesLsb M) n := bits_eq _ n
theorem G_eq (M n) : (G M n).toList = shake 256 (bitsOfBytesLsb M) n := by
  rw [shake, add_eq, out_eq, Fips202.Fast.sponge_lanes _ _ _ (by decide)]; exact toList_bytes _

theorem triples_eq (t : Nat) (s : Nat → Byte) : triples ((List.range (3 * t)).map s) =
    (List.range t).map fun t => CoeffFromThreeBytes (s (3 * t)) (s (3 * t + 1)) (s (3 * t + 2)) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have := ih fun i => s (i + 1 + 1 + 1)
    simp only [Nat.mul_succ, List.range_succ_eq_map, List.map_cons, List.map_map, triples, Function.comp_def,
      Nat.succ_eq_add_one, this]

theorem accepted_eq (M t) : Agree.MlDsa.accepted (threeBytes M) t =
    (triples (shake 256 (bitsOfBytesLsb M) (3 * t))).filterMap id := by
  rw [← G_eq, show (G M (3 * t)).toList = (List.range (3 * t)).map (Agree.MlDsa.stream G M) from
    List.ext_getElem (by simp) fun i _ _ => by simp [getElem_G], triples_eq, List.map_eq_flatMap, List.filterMap_flatMap]
  rfl

/-! The two loops end, at ML-DSA-65. -/

/-- The loop for entry (r, s) ends within 260 turns. -/
def Ends (r s : Nat) : Prop := 256 ≤ ((triples (shake 256
  (bitsOfBytesLsb (List.replicate 32 0 ++ [.ofNat 8 s, .ofNat 8 r])) (3 * 260))).filterMap id).length

section
set_option maxHeartbeats 0
theorem ends (r : Fin 6) (s : Fin 5) : Ends r s := by
  unfold Ends
  match r, s with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    decide +kernel

/-- On the challenge for the empty message, the sampler stops within one block. -/
theorem stops : (pick 207 (((shake 512 (bitsOfBytesLsb (shake 512 (bitsOfBytesLsb (shake 512 (bitsOfBytesLsb
    (shake 512 (.replicate (8 * 1952) false) 64)) 64) ++ .replicate 6144 false) 48)) 136).drop 8).map (·.toNat))).length = 49 := by
  decide +kernel
end

/-! Zero keys and responses. -/

theorem mul_zero (a : Z q) : a * 0 = 0 := Fin.ext (by simp [Fin.val_mul])

theorem NTT_zero : NTT 0 = 0 ∧ NTTinv 0 = 0 := by
  have e (x : Nat) : Agree.MlDsa.entry 0 x = 0 := by by_cases x < 256 <;> simp [Agree.MlDsa.entry, *]
  have l {len lo hi} (a : ∀ b, lo b 0 0 = 0) (b : ∀ b, hi b 0 0 = 0) : Agree.MlDsa.layer len lo hi 0 = 0 := by
    ext1; simp [Agree.MlDsa.layer, *]
  have f (n : Nat) : Agree.MlDsa.forward 0 n = 0 := l (by simp [mul_zero]) (by simp [mul_zero])
  have b (n : Nat) : Agree.MlDsa.backward 0 n = 0 := l (by simp) (by simp [mul_zero])
  simp only [Agree.MlDsa.NTT_eq, Agree.MlDsa.NTTinv_eq, List.foldl, f, b, true_and]
  ext1; simp [mul_zero]

theorem toList_zero (n : Nat) : (0 : 𝔹 n).toList = .replicate n 0 := Vector.toList_replicate

theorem bits_zeros (n : Nat) : bitsOfBytesLsb (.replicate n 0) = .replicate (8 * n) false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, bitsOfBytesLsb_cons, ih, Nat.mul_succ, Nat.add_comm, ← List.replicate_append_replicate]; rfl

section
variable [ParameterSet]

theorem r_zero (tr A c) : Expanded.r ⟨tr, A, 0⟩ 0 c = 0 := by
  have cz : R.cast 0 = 0 := by ext1; simp [R.cast]; rfl
  have mz (a) : MultiplyNTT a 0 = 0 := by ext1; simp [mul_zero]
  have pz : (0 : Fips204.R).map (· * 2 ^ d) = 0 := by ext1; simp
  have fz (l : List (Fin ℓ)) : l.foldl (fun (w : Tq) _ => w + 0) 0 = 0 := by
    have : (0 : Tq) + 0 = 0 := by ext1; simp
    induction l <;> simp only [List.foldl, *]
  ext1
  simp only [Expanded.r, Fips204.cast, Vector.getElem_map, Vector.getElem_sub, getElem_MatrixVectorNTT,
    getElem_ScalarVectorNTT, Fin.getElem_fin, Vector.getElem_zero, cz, mz, pz, fz, NTT_zero.1]
  exact (congrArg _ (by ext1; simp)).trans NTT_zero.2

theorem key_zero : pkDecode 0 = (0, 0) := by
  have z (n) : natOfBitsLsb (.replicate n false) = 0 := by induction n <;> simp_all [natOfBitsLsb, List.replicate_succ]
  obtain ⟨a, b⟩ := Agree.MlDsa.pkDecode_eq 0
  refine Prod.ext (Vector.toList_inj.1 (a.trans ?_)) (b.trans ?_)
  · simp only [toList_zero, List.take_replicate]; rw [Nat.min_eq_left (Nat.le_add_right ..)]
  · ext
    simp only [Agree.MlDsa.field, Agree.MlDsa.part, toList_zero, List.take_replicate, List.drop_replicate,
      bits_zeros, z, Vector.getElem_ofFn, Vector.getElem_zero]
    rfl

theorem R_zero (hγ) (h : 0 < γ₁ - β) {n tr A M'}
    (stop : (pick (256 - τ) (further (challenge hγ ⟨tr, A, 0⟩ M' 0) n)).length = τ) : R hγ n ⟨tr, A, 0⟩ M' 0 0 := by
  obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 ((capped_eq ..).trans (if_pos stop))
  have o : big 0 = .replicate k (.replicate 256 false) := by ext; simp [big]
  have z (m) {S} [InfinityNorm S] [Zero S] (e : ‖(0 : S)‖∞ = 0) : ‖(0 : Vector S m)‖∞ = 0 := by
    show ((Vector.replicate m (0 : S)).map (‖·‖∞)).foldl max 0 = 0
    rw [Vector.map_replicate, e, ← Vector.foldl_toList, Vector.toList_replicate]
    induction m <;> simp_all [List.replicate_succ]
  refine ⟨fun i j => by simp, ?_, by rwa [z _ (z _ rfl)], c, hc, fun i j => by simp [r_zero]⟩
  rw [o, ones, Vector.map_replicate, Vector.count_replicate]
  simp [show ¬ false = (1 : Bool) by decide]

theorem bits_w1Encode (w h) : bitsOfBytesLsb (w1Encode w h).toList = (List.finRange k).flatMap fun i =>
    w[i].toList.flatMap fun x => (List.range (bitlen ((q - 1) / (2 * γ₂) - 1))).map x.toNat.testBit := by
  simp only [w1Encode, Vector.toList_cast, Agree.MlDsa.toList_flatten, ← Agree.MlDsa.bits_SimpleBitPack _ _ (h _)]
  exact List.flatMap_assoc
end

attribute [local instance] ML_DSA_65
attribute [local irreducible] shake triples H H.bits G

theorem ends_of (ρ : 𝔹 34) (t) (h : 256 ≤ ((triples (shake 256 (bitsOfBytesLsb ρ.toList) (3 * t))).filterMap id).length) :
    ∃ a, RejNTTPoly ρ = some a := by
  rw [← accepted_eq] at h
  exact ⟨first 256 _ h, (RejNTTPoly_iff ..).2 ⟨t, List.take_prefix ..⟩⟩

theorem matrix : ∃ A, ExpandA 0 = some A := by
  have seed : ∀ (r : Fin 6) (s : Fin 5), ((0 : 𝔹 32) ++ IntegerToBytes s 1 ++ IntegerToBytes r 1).toList =
      List.replicate 32 0 ++ [BitVec.ofNat 8 s, .ofNat 8 r] := by decide +kernel
  obtain ⟨A, h⟩ := Classical.skolem.1 fun r : Fin 6 => Classical.skolem.1 fun s : Fin 5 =>
    ends_of _ 260 (by rw [seed r s]; exact ends r s)
  refine ⟨.ofFn fun r => .ofFn (A r), (ExpandA_iff ..).2 fun r s => (h r s).trans (congrArg some ?_)⟩
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]

theorem w1_zero (h) : bitsOfBytesLsb (w1Encode ((0 : Vector Fips204.R k).map (·.map fun e => -e % 16)) h).toList =
    .replicate 6144 false := by
  simp only [bits_w1Encode, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_zero]
  decide +kernel

theorem stop (A) : (pick (256 - τ) (further (challenge rfl ⟨H (0 : PublicKey) 64, A, 0⟩ [] 0) 128)).length = τ := by
  have e := stops
  rw [← bits_zeros 1952] at e
  rw [further, H_eq, challenge, H_eq, bitsOfBytesLsb_append, bits_eq, List.append_nil,
    toList_BytesToBits, show Expanded.tr _ = H _ 64 from rfl, H_eq, w1_zero, toList_zero]
  exact e

/-- The hypotheses of R_sound hold at ML-DSA-65, with the cap of one block. -/
theorem R_holds : ∃ x, expand 0 = some x ∧ R rfl 128 x [] 0 0 :=
  have ⟨A, hA⟩ := matrix
  ⟨_, by rw [expand, key_zero, hA]; rfl, R_zero rfl (by decide) (stop A)⟩

/-- So does that of R_complete. -/
theorem verifier_accepts : ∃ σ, ML_DSA.Verify_internal 0 [] σ = some true :=
  have ⟨_, e, r⟩ := R_holds
  have ⟨_, v⟩ := R_sound rfl e r
  ⟨_, v⟩

end HiddenSigRelation.Example
#print axioms HiddenSigRelation.Example.R_holds
#print axioms HiddenSigRelation.Example.verifier_accepts
