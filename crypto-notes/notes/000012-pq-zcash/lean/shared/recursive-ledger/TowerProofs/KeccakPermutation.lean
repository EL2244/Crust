import BlakeMatrices.FieldsComputable
import Words.Keccak
/-! Keccak-f[1600] of FIPS 202 on lanes (lane x + 5 y), its rounds on words and its layer form on bits. -/
namespace TowerProofs.KeccakPerm
open TowerField
abbrev S := Fin 25 → K
def RC : List Nat := [0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a,
  0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]
def rho (i : Nat) : Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14].getD i 0
/-- the lane that pi moves to lane j -/
def src (j : Nat) : Nat := (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5)
def nx (j d : Nat) : Nat := j / 5 * 5 + (j + d) % 5
def col (a : List K) (x : Nat) : K := a.getD x 0 ^^^ a.getD (x + 5) 0 ^^^ a.getD (x + 10) 0 ^^^ a.getD (x + 15) 0 ^^^ a.getD (x + 20) 0
def lin (a : List K) : List K := (List.range 25).map fun j => (a.getD (src j) 0 ^^^ col a ((src j + 4) % 5) ^^^ (col a ((src j + 1) % 5)).rotateLeft 1).rotateLeft (rho (src j))
def chi (c : Nat) (b : List K) : List K := (List.range 25).map fun j => b.getD j 0 ^^^ (~~~b.getD (nx j 1) 0 &&& b.getD (nx j 2) 0) ^^^ if j = 0 then .ofNat 64 c else 0
/-- the 24 rounds on words -/
def Fast.fL (a : List K) : List K := RC.foldl (fun a c => chi c (lin a)) a
/-- one layer over any ring: a j z = bit z of lane j; B is additive, T = B + (B' + 1) B'' + constant -/
def colB {M} [Add M] (a : Nat → Nat → M) (x z : Nat) : M := a x z + a (x + 5) z + a (x + 10) z + a (x + 15) z + a (x + 20) z
def linB {M} [Add M] (a : Nat → Nat → M) (j z : Nat) : M := let u := (z + 64 - rho (src j)) % 64; a (src j) u + colB a ((src j + 4) % 5) u + colB a ((src j + 1) % 5) ((u + 63) % 64)
def layB {M} [Add M] [Mul M] (o n : M) (a : Nat → Nat → M) (c j z : Nat) : M := linB a j z + (linB a (nx j 1) z + n) * linB a (nx j 2) z + if j = 0 ∧ c.testBit z then n else o
theorem linB_map {M N} [Add M] [Add N] (φ : M → N) (h : ∀ x y, φ (x + y) = φ x + φ y) (a j z) : linB (fun j z => φ (a j z)) j z = φ (linB a j z) := by simp only [linB, colB, h]
theorem rol (x : K) (r z) (hr : r < 64) (hz : z < 64) : (x.rotateLeft r).getLsbD z = x.getLsbD ((z + 64 - r) % 64) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hr]
  by_cases h : z < r
  · simp only [h, ite_true]; congr 1; omega
  · simp only [h, ite_false, hz, decide_true, Bool.true_and]; congr 1; omega
def Rep (a : Nat → Nat → Bool) (l : List K) : Prop := ∀ j < 25, ∀ z < 64, a j z = (l.getD j 0).getLsbD z
theorem gm (g : Nat → K) {j} (h : j < 25) : ((List.range 25).map g).getD j 0 = g j := by simp [List.getD_eq_getElem?_getD, List.getElem?_range h]
theorem lin_rep {a l} (h : Rep a l) : Rep (@linB Bool ⟨xor⟩ a) (lin l) := fun j hj z hz => by
  have r : ∀ j < 25, rho (src j) < 64 ∧ src j < 25 := by decide
  have c : ∀ x < 5, ∀ z < 64, @colB Bool ⟨xor⟩ a x z = (col l x).getLsbD z := fun x _ z b => by
    simp only [col, BitVec.getLsbD_xor, ← h x (by omega) z b, ← h (x + 5) (by omega) z b, ← h (x + 10) (by omega) z b, ← h (x + 15) (by omega) z b, ← h (x + 20) (by omega) z b]; rfl
  rw [lin, gm _ hj, rol _ _ _ (r j hj).1 hz, BitVec.getLsbD_xor, BitVec.getLsbD_xor, rol _ _ _ (by omega) (by omega), ← c _ (by omega) _ (by omega), ← c _ (by omega) _ (by omega), ← h _ (r j hj).2 _ (by omega)]; rfl
theorem lay_rep {a l} (h : Rep a l) (c) : Rep (@layB Bool ⟨xor⟩ ⟨and⟩ false true a c) (chi c (lin l)) := fun j hj z hz => by
  have n : ∀ d, nx j d < 25 := fun d => by unfold nx; omega
  rw [chi, gm _ hj, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, ← lin_rep h _ hj _ hz, ← lin_rep h _ (n 1) _ hz, ← lin_rep h _ (n 2) _ hz]
  show ((_ ^^ ((_ ^^ true) && _)) ^^ _) = _
  by_cases e : j = 0 <;> simp [e, hz, BitVec.getLsbD_ofNat, -BitVec.getLsbD_eq_getElem]
/-- Keccak-f[1600] on the first 25 lanes; missing lanes are zero -/
def fL (a : List K) : List K := Words.keccakP 24 (a.getD · 0)
open Agree.Lanes in
@[csimp] theorem fL_eq_fast : @fL = @Fast.fL := funext fun a => by
  have := foldl_eq (fun (a : List K) j => (a.getD j 0).getLsbD) id (fun a c => chi c (lin a)) (fun _ => True)
    (fun a c _ _ => ⟨trivial, fun j hj z hz => ?_⟩) (Nat.le_refl 24) (cs := RC) (by decide) a trivial
  · have len : (RC.foldl (fun a c => chi c (lin a)) a).length = 25 := by
      rw [show RC = RC.take 23 ++ [RC.getD 23 0] by decide, List.foldl_append, List.foldl_cons, List.foldl_nil, chi, List.length_map, List.length_range]
    rw [fL, Fast.fL]; generalize RC.foldl _ a = o at *
    exact (Words.eq_keccakP (n := 24) (a := (a.getD · 0)) (l := o) len this.2).symm
  rw [← lay_rep (fun _ _ _ _ => rfl) c j hj z hz]
  have e : ∀ j, @linB Bool ⟨xor⟩ (fun j => (a.getD j 0).getLsbD) j z = rhoPi (theta fun j => (a.getD j 0).getLsbD) j z := fun j => rfl
  simp only [layB, e]
  show ((_ ^^ ((_ ^^ true) && _)) ^^ _) = _
  cases j <;> simp [round, Agree.Lanes.chi, nx]
def f (x : S) : S := fun i => (fL (List.ofFn x)).getD i 0
theorem vec0 : (fL (List.replicate 25 0)).take 2 = [0xF1258F7940E1DDE7#64, 0x84D5CCF933C0478A#64] := by rw [fL_eq_fast]; decide +kernel
/-- the 24 layers compute Keccak-f -/
theorem layers_rep {a l} (h : Rep a l) : Rep (RC.foldl (@layB Bool ⟨xor⟩ ⟨and⟩ false true) a) (fL l) := by
  rw [fL_eq_fast, Fast.fL]; generalize RC = r
  induction r generalizing a l with
  | nil => exact h
  | cons c r ih => exact ih (lay_rep h c)
#print axioms layers_rep
end TowerProofs.KeccakPerm
