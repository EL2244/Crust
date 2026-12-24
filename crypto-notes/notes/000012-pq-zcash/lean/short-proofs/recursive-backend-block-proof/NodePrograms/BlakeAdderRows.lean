import NodePrograms.SealProgramDefinition
import CellCircuit.RealBlake3World
/-! blake3_gates: the 336 adder rows of a block of the program layer make it a BLAKE3 call. -/
namespace NodeLayerPrograms
open BlakeCompression Leaf TowerField
def SCH : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8],[3,4,10,12,13,2,7,14,6,5,9,0,11,15,8,1],[10,7,12,9,14,3,13,15,4,0,11,2,5,8,1,6],[12,13,9,11,15,10,14,8,7,2,5,3,0,1,6,4],[9,14,11,5,8,12,15,1,13,3,0,10,2,6,4,7],[11,15,5,0,1,9,8,6,14,10,2,12,3,4,7,13]]
def GI : List (List Nat) := [[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]]
/-- 32 bit adder rows x + y = o -/
def Ad (x y o : W) : Prop := ((o ^^^ y) &&& 0x7fffffff#32) &&& ((o ^^^ x) &&& 0x7fffffff#32) = ((x ^^^ y ^^^ o) &&& 0x7fffffff#32) ^^^ (x ^^^ y ^^^ o).rotateRight 1
def Six (a0 b0 c0 d0 a2 b2 c2 d2 t1 t2 m₀ m₁ : W) : Prop :=
  let d1 := d2.rotateLeft 8 ^^^ a2; let b1 := b2.rotateLeft 7 ^^^ c2; let a1 := d1.rotateLeft 16 ^^^ d0; let c1 := b1.rotateLeft 12 ^^^ b0
  Ad a0 b0 t1 ∧ Ad t1 m₀ a1 ∧ Ad c0 d1 c1 ∧ Ad a1 b1 t2 ∧ Ad t2 m₁ a2 ∧ Ad c1 d2 c2
variable (z : Nat → W) (TR NU : Nat)
/-- state before half-round h -/
def sti (h i : Nat) : Nat := if h = 0 then (if i < 8 then i else NU + i - 8) else if h = 14 then 24 + i else TR + 16 * (h - 1) + i
def st (h i : Nat) : W := z (sti TR NU h i)
def Rows : Prop := ∀ h < 14, ∀ g < 4, let I := fun k => (GI.getD (h % 2 * 4 + g) []).getD k 0; let s := st z TR NU
  let m := fun e => z (8 + (SCH.getD (h / 2) []).getD (h % 2 * 8 + 2 * g + e) 0)
  ∃ t1 t2, Six (s h (I 0)) (s h (I 1)) (s h (I 2)) (s h (I 3)) (s (h + 1) (I 0)) (s (h + 1) (I 1)) (s (h + 1) (I 2)) (s (h + 1) (I 3))
    t1 t2 (m 0) (m 1)
theorem rr {x y o : W} {r} (h : r < 32) (e : x.rotateLeft r ^^^ y = o) : x = (y ^^^ o).rotateRight r := by
  rw [← e, BitVec.xor_comm, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt h]
  by_cases c : i < 32 - r
  · simp [c, show r + i < 32 by omega, -BitVec.getLsbD_eq_getElem]
  · simp [c, l, show i - (32 - r) < r by omega, show 32 - r + (i - (32 - r)) = i by omega, -BitVec.getLsbD_eq_getElem]
/-- the three-operand adder row: three places, the first with d = e -/
def Ad3 (x y z s : W) : Prop := let M := 0x7fffffff#32; let e := x ^^^ y ^^^ z ^^^ s; ∀ i < 32,
  ((((x ^^^ z) &&& M) <<< 1 &&& M).getLsbD i && (((y ^^^ z) &&& M) <<< 1 &&& M).getLsbD i && !e.getLsbD i ^^
   (((z <<< 1 ^^^ s) &&& M).getLsbD i && e.getLsbD i ^^ ((z <<< 1 ^^^ z ^^^ e) &&& M ^^^ e.rotateLeft 31).getLsbD i) ^^
   (((x ^^^ z) &&& M).getLsbD i && ((y ^^^ z) &&& M).getLsbD i)) = false
theorem ad3 {x y z s} (h : Ad3 x y z s) : s = x + y + z := by
  rw [← Word.csa, ← Word.add_iff]
  refine BitVec.eq_of_getLsbD_eq fun i l => ?_
  have := h i l
  have m : i - 1 < 32 := by omega
  simp only [Word.maj, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    Word.L_bit _ l, Word.L_bit _ m, Nat.reduceMod, Nat.reduceSub, Nat.add_sub_cancel_left, l, decide_true] at this ⊢
  by_cases c : i < 31
  · simp only [c, show 1 + i < 32 by omega, show ¬ 1 + i < 1 by omega, show i - 1 < 31 by omega, decide_true, decide_false, ite_true] at this ⊢
    revert this
    generalize (x.getLsbD (1 + i) ^^ _ ^^ _) = a, s.getLsbD (1 + i) = b, decide (i < 1) = d, x.getLsbD (i - 1) = x0, y.getLsbD (i - 1) = y0, z.getLsbD (i - 1) = z0,
      x.getLsbD i = x1, y.getLsbD i = y1, z.getLsbD i = z1, s.getLsbD i = s1
    revert a b d x0 y0 z0 x1 y1 z1 s1; decide +kernel
  · obtain rfl : i = 31 := by omega
    simpa using this
theorem six {a0 b0 c0 d0 a2 b2 c2 d2 t1 t2 m₀ m₁} (h : Six a0 b0 c0 d0 a2 b2 c2 d2 t1 t2 m₀ m₁) :
    let r := g [a0, b0, c0, d0] 0 1 2 3 m₀ m₁; a2 = rd r 0 ∧ b2 = rd r 1 ∧ c2 = rd r 2 ∧ d2 = rd r 3 := by
  simp only [Six, Ad, Word.add_iff] at h
  obtain ⟨rfl, h1, h2, rfl, h3, h4⟩ := h
  rw [h1] at h3; rw [h2] at h4
  have e1 := rr (by omega) h1
  rw [e1] at h2 h4
  have e2 := rr (by omega) h2
  rw [e2] at h3
  have e3 := rr (by omega) e1
  have e4 := rr (by omega) e2
  rw [BitVec.xor_comm] at e3 e4
  subst h3 e3 h4 e4
  exact ⟨rfl, rfl, rfl, rfl⟩
variable {z TR NU} (h : Rows z TR NU)
include h
theorem rounds_ok : (List.range 16).map (st z TR NU 14) = rounds 7 ((List.range 16).map (st z TR NU 0)) ((List.range 16).map fun i => z (8 + i)) := by
  have k : ∀ r < 7, (List.range 16).map (st z TR NU (2 * r + 1 + 1)) =
      round ((List.range 16).map (st z TR NU (2 * r))) ((List.range 16).map fun j => z (8 + (SCH.getD r []).getD j 0)) := fun r e => by
    have a := fun g y => six (h (2 * r) (by omega) g y).choose_spec.choose_spec
    have b := fun g y => six (h (2 * r + 1) (by omega) g y).choose_spec.choose_spec
    simp only [show 2 * r % 2 = 0 by omega, show (2 * r + 1) % 2 = 1 by omega, show 2 * r / 2 = r by omega, show (2 * r + 1) / 2 = r by omega] at a b
    generalize st z TR NU (2 * r + 1 + 1) = u, st z TR NU (2 * r + 1) = t, st z TR NU (2 * r) = s, SCH.getD r [] = m at a b ⊢
    obtain ⟨⟨a0, a4, a8, a12⟩, ⟨a1, a5, a9, a13⟩, ⟨a2, a6, a10, a14⟩, a3, a7, a11, a15⟩ := (⟨a 0 (by omega), a 1 (by omega), a 2 (by omega), a 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
    obtain ⟨⟨b0, b5, b10, b15⟩, ⟨b1, b6, b11, b12⟩, ⟨b2, b7, b8, b13⟩, b3, b4, b9, b14⟩ := (⟨b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
    clear a b e
    have e : ∀ f : Nat → W, (List.range 16).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15] := fun _ => rfl
    have p : (List.range 16).map t = g (g (g (g ((List.range 16).map s) 0 4 8 12 (z (8 + m.getD 0 0)) (z (8 + m.getD 1 0))) 1 5 9 13 (z (8 + m.getD 2 0)) (z (8 + m.getD 3 0))) 2 6 10 14 (z (8 + m.getD 4 0)) (z (8 + m.getD 5 0))) 3 7 11 15 (z (8 + m.getD 6 0)) (z (8 + m.getD 7 0)) := by
      rw [e, e]
      simp only [GI, g, rd, Nat.reduceMul, Nat.reduceAdd, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero,
        List.getD_cons_succ, List.cons.injEq, and_true] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ⊢
      exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
    have q : (List.range 16).map u = g (g (g (g ((List.range 16).map t) 0 5 10 15 (z (8 + m.getD 8 0)) (z (8 + m.getD 9 0))) 1 6 11 12 (z (8 + m.getD 10 0)) (z (8 + m.getD 11 0))) 2 7 8 13 (z (8 + m.getD 12 0)) (z (8 + m.getD 13 0))) 3 4 9 14 (z (8 + m.getD 14 0)) (z (8 + m.getD 15 0)) := by
      rw [e, e]
      simp only [GI, g, rd, Nat.reduceMul, Nat.reduceAdd, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero,
        List.getD_cons_succ, List.cons.injEq, and_true] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 ⊢
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    rw [q, p, BlakeCompression.round]; congr
  simp only [rounds]
  rw [k 6, k 5, k 4, k 3, k 2, k 1, k 0] <;> try omega
  iterate 7 refine congrArg₂ round ?_ rfl
  rfl
/-- words 0-9 of the block are the call's ten words; IV and counter words are V's constants -/
theorem blake3_gates {x : Nat → TowerProofs.Q} {t lf : K} (hx : ∀ g < 10, ∀ e < 4, z (4 * g + e) = BitVec.extractLsb' (32 * (e % 2)) 32 (hf (e / 2) (x g)))
    (hc : (List.range 8).map (fun i => z (NU + i)) = IV.take 4 ++ RowChecker.flat [t, lf]) :
    RealLg t lf (dg (x 0) (x 1)) (dg (x 2) (x 3)) (dg (x 4) (x 5)) (dg (x 6 + x 8) (x 7 + x 9)) (dg (x 8 + x 0) (x 9 + x 1)) := by
  have fl : ∀ g < 10, RowChecker.flat [hf 0 (x g), hf 1 (x g)] = [z (4 * g), z (4 * g + 1), z (4 * g + 2), z (4 * g + 3)] := fun g e => by
    rw [hx g e 1, hx g e 2, hx g e 3, show z (4 * g) = _ from hx g e 0 (by omega)] <;> first | omega | rfl
  have ad : ∀ j (a b : TowerProofs.Q), hf j (a + b) = hf j a ^^^ hf j b := fun _ _ _ => BitVec.extractLsb'_xor
  have jn : ∀ g < 10, ∀ j < 2, hf j (x g) = z (4 * g + (2 * j + 1)) ++ z (4 * g + 2 * j) := fun g e j p => by
    rw [hx g e _ (by omega), hx g e _ (by omega), show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega,
      show (2 * j + 1) % 2 = 1 by omega, show 2 * j % 2 = 0 by omega]; exact (RowChecker.join _).symm
  have cv : RowChecker.flat (dg (x 0) (x 1)).l = (List.range 8).map z := congrArg₂ (· ++ ·) (fl 0 (by omega)) (fl 1 (by omega))
  have ms : RowChecker.flat ((List.range 8).map (((dg (x 2) (x 3)).l ++ (dg (x 4) (x 5)).l).getD · 0)) = (List.range 16).map fun i => z (8 + i) :=
    congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (fl 2 (by omega)) (fl 3 (by omega))) (congrArg₂ (· ++ ·) (fl 4 (by omega)) (fl 5 (by omega)))
  have l0 : BitVec.ofNat 32 (lf.toNat % 2 ^ 32) = lf.extractLsb' 0 32 := BitVec.eq_of_toNat_eq (by simp)
  have l1 : BitVec.ofNat 32 (lf.toNat / 2 ^ 32) = lf.extractLsb' 32 32 := BitVec.eq_of_toNat_eq (by simp [Nat.shiftRight_eq_div_pow])
  have r := rounds_ok h
  rw [show (List.range 16).map (st z TR NU 0) = (List.range 8).map z ++ (List.range 8).map fun i => z (NU + i) from rfl, hc] at r
  unfold RealLg Leaf.cmp Cell.cmpHi compress compressIV
  simp only [cv, ms, l0, l1]
  refine ⟨Eq.trans ?_ (congrArg (fun s => ofL (RowChecker.unflat ((List.range 8).map fun i => rd s i ^^^ rd s (i + 8)))) r),
    Eq.trans ?_ (congrArg (fun s => ofL (RowChecker.unflat ((List.range 8).map fun i => rd s (i + 8) ^^^ rd ((List.range 8).map z) i))) r)⟩ <;>
  simp (disch := omega) only [dg, ad, jn] <;> exact Leaf.D.ext BitVec.xor_append BitVec.xor_append BitVec.xor_append BitVec.xor_append
end NodeLayerPrograms
#print axioms NodeLayerPrograms.blake3_gates
