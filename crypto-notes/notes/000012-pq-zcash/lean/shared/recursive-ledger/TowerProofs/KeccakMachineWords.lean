import TowerProofs.KeccakPermutation
/-! Keccak-f on machine words, proved equal to KeccakPerm.fL. -/
namespace TowerProofs.KeccakPerm
open TowerField
structure U where (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)
def U.l (s : U) : List K := [s.a0.toBitVec, s.a1.toBitVec, s.a2.toBitVec, s.a3.toBitVec, s.a4.toBitVec, s.a5.toBitVec, s.a6.toBitVec, s.a7.toBitVec, s.a8.toBitVec, s.a9.toBitVec, s.a10.toBitVec, s.a11.toBitVec, s.a12.toBitVec, s.a13.toBitVec, s.a14.toBitVec, s.a15.toBitVec, s.a16.toBitVec, s.a17.toBitVec, s.a18.toBitVec, s.a19.toBitVec, s.a20.toBitVec, s.a21.toBitVec, s.a22.toBitVec, s.a23.toBitVec, s.a24.toBitVec]
@[inline] def rl (x k : UInt64) : UInt64 := x <<< k ||| x >>> (64 - k)
def rnd (s : U) (c : Nat) : U :=
  let c0 := s.a0 ^^^ s.a5 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20; let c1 := s.a1 ^^^ s.a6 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21; let c2 := s.a2 ^^^ s.a7 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22; let c3 := s.a3 ^^^ s.a8 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23; let c4 := s.a4 ^^^ s.a9 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24; let r0 := rl c0 1; let r1 := rl c1 1; let r2 := rl c2 1; let r3 := rl c3 1; let r4 := rl c4 1
  let b0 := s.a0 ^^^ c4 ^^^ r1; let b1 := rl (s.a6 ^^^ c0 ^^^ r2) 44; let b2 := rl (s.a12 ^^^ c1 ^^^ r3) 43; let b3 := rl (s.a18 ^^^ c2 ^^^ r4) 21; let b4 := rl (s.a24 ^^^ c3 ^^^ r0) 14
  let b5 := rl (s.a3 ^^^ c2 ^^^ r4) 28; let b6 := rl (s.a9 ^^^ c3 ^^^ r0) 20; let b7 := rl (s.a10 ^^^ c4 ^^^ r1) 3; let b8 := rl (s.a16 ^^^ c0 ^^^ r2) 45; let b9 := rl (s.a22 ^^^ c1 ^^^ r3) 61
  let b10 := rl (s.a1 ^^^ c0 ^^^ r2) 1; let b11 := rl (s.a7 ^^^ c1 ^^^ r3) 6; let b12 := rl (s.a13 ^^^ c2 ^^^ r4) 25; let b13 := rl (s.a19 ^^^ c3 ^^^ r0) 8; let b14 := rl (s.a20 ^^^ c4 ^^^ r1) 18
  let b15 := rl (s.a4 ^^^ c3 ^^^ r0) 27; let b16 := rl (s.a5 ^^^ c4 ^^^ r1) 36; let b17 := rl (s.a11 ^^^ c0 ^^^ r2) 10; let b18 := rl (s.a17 ^^^ c1 ^^^ r3) 15; let b19 := rl (s.a23 ^^^ c2 ^^^ r4) 56
  let b20 := rl (s.a2 ^^^ c1 ^^^ r3) 62; let b21 := rl (s.a8 ^^^ c2 ^^^ r4) 55; let b22 := rl (s.a14 ^^^ c3 ^^^ r0) 39; let b23 := rl (s.a15 ^^^ c4 ^^^ r1) 41; let b24 := rl (s.a21 ^^^ c0 ^^^ r2) 2
  ⟨b0 ^^^ (~~~b1 &&& b2) ^^^ .ofNat c, b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4), b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1), b5 ^^^ (~~~b6 &&& b7), b6 ^^^ (~~~b7 &&& b8), b7 ^^^ (~~~b8 &&& b9), b8 ^^^ (~~~b9 &&& b5), b9 ^^^ (~~~b5 &&& b6), b10 ^^^ (~~~b11 &&& b12), b11 ^^^ (~~~b12 &&& b13), b12 ^^^ (~~~b13 &&& b14), b13 ^^^ (~~~b14 &&& b10), b14 ^^^ (~~~b10 &&& b11), b15 ^^^ (~~~b16 &&& b17), b16 ^^^ (~~~b17 &&& b18), b17 ^^^ (~~~b18 &&& b19), b18 ^^^ (~~~b19 &&& b15), b19 ^^^ (~~~b15 &&& b16), b20 ^^^ (~~~b21 &&& b22), b21 ^^^ (~~~b22 &&& b23), b22 ^^^ (~~~b23 &&& b24), b23 ^^^ (~~~b24 &&& b20), b24 ^^^ (~~~b20 &&& b21)⟩
theorem rol0 (x : K) : x.rotateLeft 0 = x := by simp [BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.ushiftRight_eq_zero]
theorem rnd_l (s c) : (rnd s c).l = chi c (lin s.l) := by
  simp only [chi, lin, col, U.l, List.range, List.range.loop, List.map, src, nx, rho, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, rol0, if_true, Nat.reduceEqDiff, if_false, BitVec.ofNat_eq_ofNat, BitVec.xor_zero]
  rfl
/-- Keccak-f on the first 25 lanes of a list -/
def kL (x : List K) : List K := fL ((List.range 25).map (x.getD · 0))
def kU (x : List K) : List K := let a := x.toArray; (RC.foldl rnd ⟨⟨a.getD 0 0⟩, ⟨a.getD 1 0⟩, ⟨a.getD 2 0⟩, ⟨a.getD 3 0⟩, ⟨a.getD 4 0⟩, ⟨a.getD 5 0⟩, ⟨a.getD 6 0⟩, ⟨a.getD 7 0⟩, ⟨a.getD 8 0⟩, ⟨a.getD 9 0⟩, ⟨a.getD 10 0⟩, ⟨a.getD 11 0⟩, ⟨a.getD 12 0⟩, ⟨a.getD 13 0⟩, ⟨a.getD 14 0⟩, ⟨a.getD 15 0⟩, ⟨a.getD 16 0⟩, ⟨a.getD 17 0⟩, ⟨a.getD 18 0⟩, ⟨a.getD 19 0⟩, ⟨a.getD 20 0⟩, ⟨a.getD 21 0⟩, ⟨a.getD 22 0⟩, ⟨a.getD 23 0⟩, ⟨a.getD 24 0⟩⟩).l
@[csimp] theorem kL_fast : @kL = @kU := by
  have : ∀ (r : List Nat) s, (r.foldl rnd s).l = r.foldl (fun a c => chi c (lin a)) s.l := fun r => by
    induction r with
    | nil => exact fun _ => rfl
    | cons c r ih => exact fun s => by rw [List.foldl_cons, ih, rnd_l]; rfl
  funext x; simp only [kU, this, kL, fL_eq_fast, Fast.fL, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]; rfl
theorem kL_f (x : List K) : (fun i : Fin 25 => (kL x).getD i 0) = f fun i => x.getD i 0 := rfl
#print axioms kL_fast
end TowerProofs.KeccakPerm
