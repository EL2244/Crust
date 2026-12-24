import Words.Keccak

/-! KECCAK-p[1600, 12] of FIPS 202 on an array of lanes, under the format digests of the child verifiers. -/
namespace Words
open Standards Standards.Fips202 Agree Agree.Lanes

/-- The 25 lanes after 12 rounds. Missing lanes count as zero. -/
def keccak12 (A : Array (BitVec 64)) : Array (BitVec 64) := (keccakP 12 (A[·]!)).toArray

namespace Fast
def R (n : Nat) (f : Nat → BitVec 64) : List (BitVec 64) := (List.range n).map f
def RHO := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def RC : List Nat := [0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002,
  0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
def round (A : Array (BitVec 64)) (k : Nat) : Array (BitVec 64) :=
  let C := R 5 fun x => (R 5 (A[x + 5 * ·]!)).foldl (· ^^^ ·) 0
  let B := R 25 fun i => let x := (i % 5 + 3 * (i / 5)) % 5; let j := x + 5 * (i % 5)
    (A[j]! ^^^ C[(x + 4) % 5]! ^^^ C[(x + 1) % 5]!.rotateLeft 1).rotateLeft RHO[j]!
  (R 25 fun i => B[i]! ^^^ (~~~B[i / 5 * 5 + (i + 1) % 5]! &&& B[i / 5 * 5 + (i + 2) % 5]!) ^^^
    if i = 0 then .ofNat 64 k else 0).toArray
/-- The form that compiled programs run. -/
def keccak12 (A : Array (BitVec 64)) : Array (BitVec 64) := RC.foldl round A

theorem round_eq (A : Array (BitVec 64)) (c : Nat) : ∀ j < 25, ∀ z < 64,
    (round A c)[j]!.getLsbD z = Lanes.round (fun j => A[j]!.getLsbD) c j z := by
  have get {n j} (f : Nat → BitVec 64) (h : j < n) : (R n f)[j]! = f j := by simp [R, h]
  let C (x : Nat) := (R 5 (A[x + 5 * ·]!)).foldl (· ^^^ ·) 0
  have col (x z) : (C x).getLsbD z = column (fun j => A[j]!.getLsbD) x z := by
    simp [C, R, List.range_succ, column]
  have ro : ∀ j < 25, RHO[j]! = Keccak.offsets.getD j 0 := by decide
  refine round_of (t := fun j => (A[j]! ^^^ C ((j + 4) % 5) ^^^ (C ((j + 1) % 5)).rotateLeft 1).getLsbD)
    (b := fun j => ((A[source j]! ^^^ C ((source j + 4) % 5) ^^^ (C ((source j + 1) % 5)).rotateLeft 1).rotateLeft
      (Keccak.offsets.getD (source j) 0)).getLsbD) (fun j _ z hz => ?_)
    (fun j _ z hz => Keccak.getLsbD_rotateLeft _ (Keccak.offsets_lt _ (source_lt j)) hz) fun j hj z hz => ?_
  · simp only [BitVec.getLsbD_xor, Keccak.getLsbD_rotateLeft _ (show 1 < 64 by omega) hz, col, theta]
  · have h (d) : j / 5 * 5 + (j + d) % 5 < 25 := by omega
    have m (x) : x % 5 < 5 := by omega
    have e (a b d : Nat) : (a + 5 * b + d) % 5 = (a + d) % 5 := by omega
    simp only [round, List.getElem!_toArray, get _ hj, get _ (h _), get _ (m _), chi, ← ro _ (source_lt _),
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hz, decide_true, Bool.true_and]
    refine congr (congrArg _ (by simp only [C, source, e])) ?_
    cases j <;> simp [BitVec.getLsbD_ofNat, hz, -BitVec.getLsbD_eq_getElem]
end Fast

@[csimp] theorem keccak12_eq_fast : @keccak12 = @Fast.keccak12 := by
  funext A
  have view (A : Array (BitVec 64)) : lanes A.toList = str fun j => A[j]!.getLsbD :=
    str_congr fun j _ _ _ => by
      rw [← Array.getElem!_toList, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
  have len : ∀ B, (Fast.round B 0x8000000080008008).toList.length = 25 := fun B => by simp [Fast.round, Fast.R]
  have h := (foldl_eq (fun (A : Array (BitVec 64)) j => A[j]!.getLsbD) id _ (fun _ => True)
    (fun A c _ _ => ⟨trivial, Fast.round_eq A c⟩) (n := 12) (cs := Fast.RC) (by decide) (by decide) A trivial).2
  exact congrArg List.toArray (eq_keccakP (l := (Fast.keccak12 A).toList) (len _) ((view _).trans h)).symm

end Words
