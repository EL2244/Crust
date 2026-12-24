import SailArm.WP
import SailArm.Attr
/-! # Known bits of an instruction word, and normal forms of Sail's bit operations -/
namespace SailArm
open Sail Armv9 Lean Meta Simp

theorem reg_ne {r r' : Register} (h : Nat.beq r.ctorIdx r'.ctorIdx = false) : r ≠ r' := fun e => by
  subst e; simp at h

theorem slice_known {w M V : BitVec k} (hw : w &&& M = V) (lo n : Nat) (h : (M.toNat >>> lo) % 2 ^ n = 2 ^ n - 1) :
    w.extractLsb' lo n = BitVec.ofNat n (V.toNat >>> lo) := by
  subst hw; ext i hi
  have := congrArg (·.testBit i) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at this
  simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, hi, Nat.testBit_shiftRight, BitVec.getLsbD, this]

theorem slice_differs {w M V : BitVec k} (hw : w &&& M = V) (lo n : Nat) (c : BitVec n)
    (h : Nat.beq ((((V.toNat >>> lo) ^^^ c.toNat) &&& (M.toNat >>> lo)) % 2 ^ n) 0 = false) : (w.extractLsb' lo n == c) = false := by
  refine beq_false_of_ne fun e => ?_
  subst hw e
  apply Nat.ne_of_beq_eq_false h; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < n <;>
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi]
  all_goals (try (intro _; cases w.toNat.testBit (lo + i) <;> simp_all))

theorem and_false_l (a b : Bool) (h : a = false) : (a && b) = false := by simp [h]
theorem and_false_r (a b : Bool) (h : b = false) : (a && b) = false := by simp [h]

/-- a hypothesis w &&& M = V with literals M, V -/
def maskOf (w : Expr) : MetaM (Array (Expr × Nat × Nat)) := do
  unless w.isFVar do return #[]
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, v) := (← instantiateMVars d.type).eq? | continue
    unless l.isAppOfArity ``HAnd.hAnd 6 && l.getArg! 4 == w do continue
    let some ⟨_, m⟩ ← getBitVecValue? (l.getArg! 5) | continue
    let some ⟨_, v⟩ ← getBitVecValue? v | continue
    r := r.push (d.toExpr, m.toNat, v.toNat)
  return r

def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
def rflFalse : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)

def evalNat? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.rawNatLit? then return n
  if let some n ← getNatValue? e then return n
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  let .ok v := Kernel.whnf (← getEnv) {} e | return none
  if v.isConstOf ``Nat.zero then return some 0
  return v.rawNatLit?

dsimproc extractNorm (Sail.BitVec.extractLsb _ _ _) := fun e => do
  let_expr Sail.BitVec.extractLsb k x hi lo := e | return .continue
  let some h ← evalNat? hi | return .continue
  let some l ← evalNat? lo | return .continue
  return .visit (mkApp4 (mkConst ``BitVec.extractLsb') k (toExpr l) (toExpr (h - l + 1)) x)

dsimproc updateNorm (Sail.BitVec.updateSubrange _ _ _ _) := fun e => do
  let_expr Sail.BitVec.updateSubrange k x hi lo y := e | return .continue
  let some h ← evalNat? hi | return .continue
  let some l ← evalNat? lo | return .continue
  return .visit (mkApp5 (mkConst ``Sail.BitVec.updateSubrange') k x (toExpr l) (toExpr (h - l + 1)) y)

simproc sliceKnown (BitVec.extractLsb' _ _ _) := fun e => do
  let_expr BitVec.extractLsb' _ lo n w := e | return .continue
  let some l ← evalNat? lo | return .continue
  let some k ← evalNat? n | return .continue
  for (h, m, v) in ← maskOf w do
    if (m >>> l) % 2 ^ k == 2 ^ k - 1 then
      let p ← mkAppM ``slice_known #[h, lo, n]
      let r := toExpr (BitVec.ofNat k (v >>> l))
      return .done { expr := r, proof? := ← mkExpectedTypeHint (mkApp p (← mkEqRefl (toExpr (2 ^ k - 1)))) (← mkEq e r) }
  return .continue

/-- a proof of c = false, for a conjunction of tests of slices of a word with known bits -/
partial def patFalse? (c : Expr) : MetaM (Option Expr) := do
  match_expr c with
  | and a b =>
    if let some p ← patFalse? a then return mkApp3 (mkConst ``and_false_l) a b p
    if let some p ← patFalse? b then return mkApp3 (mkConst ``and_false_r) a b p
    return none
  | BEq.beq _ _ x lit =>
    let (w, l, k) ← match_expr x with
      | Sail.BitVec.extractLsb _ w hi lo =>
        let some h ← evalNat? hi | return none
        let some l ← evalNat? lo | return none
        pure (w, l, h - l + 1)
      | BitVec.extractLsb' _ lo n w =>
        let some l ← evalNat? lo | return none
        let some k ← evalNat? n | return none
        pure (w, l, k)
      | _ => return none
    let some ⟨_, c'⟩ ← getBitVecValue? lit | return none
    for (h, m, v) in ← maskOf w do
      if (((v >>> l) ^^^ c'.toNat) &&& (m >>> l)) % 2 ^ k != 0 then
        return mkApp (← mkAppM ``slice_differs #[h, toExpr l, toExpr k, toExpr (BitVec.ofNat k c'.toNat)]) rflFalse
    return none
  | _ => return none

simproc sliceDiffers (BitVec.extractLsb' _ _ _ == _) := fun e => do
  let some p ← patFalse? e | return .continue
  return .done { expr := mkConst ``false, proof? := ← mkExpectedTypeHint p (← mkEq e (mkConst ``false)) }

simproc getSet (get (set _ _ _) _) := fun e => do
  let_expr get s r' := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst && r'.isConst do return .continue
  if r == r' then return .done { expr := v, proof? := mkApp3 (mkConst ``get_set_same) σ r v }
  return .visit { expr := mkApp2 (mkConst ``get) σ r', proof? := mkApp5 (mkConst ``get_set_ne) σ r r' v (mkApp3 (mkConst ``reg_ne) r r' rflFalse) }

attribute [sail_simp] extractNorm updateNorm sliceKnown sliceDiffers getSet

@[sail_simp] theorem join1_access (x : BitVec n) (i : Nat) : (Sail.BitVec.join1 [Sail.BitVec.access x i] : BitVec 1) = x.extractLsb' i 1 := by
  ext j hj; have : j = 0 := by simp at hj; omega
  subst this
  by_cases h : i < n <;> simp [Sail.BitVec.join1, Sail.BitVec.access, BitVec.ofBoolListBE, h, ← BitVec.getLsbD_eq_getElem]
  exact BitVec.getLsbD_of_ge _ _ (by omega)
@[sail_simp] theorem slice_slice (x : BitVec n) (h : j + k ≤ m) : (x.extractLsb' i m).extractLsb' j k = x.extractLsb' (i + j) k := by
  ext t ht; simp [← BitVec.getLsbD_eq_getElem, ht, show j + t < m by omega, Nat.add_assoc]
@[sail_simp] theorem slice_whole (x : BitVec n) : x.extractLsb' 0 n = x := by simp

theorem getLsbD_update (x : BitVec w) (y : BitVec k) (lo i : Nat) :
    (BitVec.updateSubrange' x lo k y).getLsbD i = if lo ≤ i ∧ i < lo + k then (decide (i < w) && y.getLsbD (i - lo)) else x.getLsbD i := by
  simp only [BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases a : i < w <;> by_cases b : i < lo <;> by_cases c : i - lo < k <;> simp [a, b, c, show i < w → i - lo < w by omega] <;>
    first | omega | (split <;> first | omega | rfl | simp [BitVec.getLsbD_of_ge y _ (Nat.le_of_not_lt c)]) | (intros; exact BitVec.getLsbD_of_ge x _ (by omega))
theorem slice_update_same (x : BitVec w) (y : BitVec k) (h : lo + k ≤ w) : (BitVec.updateSubrange' x lo k y).extractLsb' lo k = y := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, getLsbD_update, hi]; omega
theorem slice_update_other (x : BitVec w) (y : BitVec k) (h : l + n ≤ lo ∨ lo + k ≤ l) : (BitVec.updateSubrange' x lo k y).extractLsb' l n = x.extractLsb' l n := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, getLsbD_update, hi]; omega
@[sail_simp] theorem access_eq (x : BitVec n) (i : Nat) : Sail.BitVec.access x i = x.extractLsb' i 1 := by
  rw [← join1_access]; generalize Sail.BitVec.access x i = b; revert b; decide
@[sail_simp] theorem join1_one (b : BitVec 1) : (Sail.BitVec.join1 [b] : BitVec 1) = b := by revert b; decide
@[sail_simp] theorem update_sym (x : BitVec w) (y : BitVec k) (h : hi - lo + 1 = k) :
    BitVec.updateSubrange x hi lo (y.setWidth (hi - lo + 1)) = BitVec.updateSubrange' x lo k y := by subst h; simp [BitVec.updateSubrange]
@[sail_simp] theorem extract_sym (x : BitVec w) (h : hi - lo + 1 = k) : (Sail.BitVec.extractLsb x hi lo).setWidth k = x.extractLsb' lo k := by
  subst h; simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
attribute [sail_simp] slice_update_same slice_update_other Sail.BitVec.update

attribute [sail_simp] Sail.BitVec.slice Sail.BitVec.length Sail.BitVec.zeroExtend Sail.BitVec.signExtend Sail.BitVec.truncate sign_extend
  Sail.BitVec.toNatInt Sail.BitVec.addInt Sail.BitVec.subInt BitVec.setWidth_eq BitVec.zeroExtend BitVec.truncate BitVec.zero_eq
  Int.toNat_natCast Int.ofNat_eq_natCast List.length_cons List.length_nil mem_set acc_set
  Bool.and_true Bool.true_and Bool.and_false Bool.false_and Bool.or_true Bool.true_or Bool.or_false Bool.false_or Bool.not_true Bool.not_false Bool.not_not
  Bool.false_eq_true Bool.true_eq_false Bool.and_self Bool.or_self ite_self ite_true ite_false decide_true decide_false beq_self_eq_true bne_self_eq_false
  eq_self ne_eq not_true_eq_false not_false_eq_true and_true true_and and_false false_and or_true true_or or_false false_or and_self
  Bool.not_eq_true Bool.not_eq_false Bool.not_eq_true' Bool.not_eq_false' bne
  beq_iff_eq beq_eq_false_iff_ne decide_eq_true_eq decide_eq_false_iff_not Bool.and_eq_true Bool.or_eq_true Bool.and_eq_false_iff Bool.or_eq_false_iff
  Decidable.not_not false_imp_iff true_imp_iff implies_true Nat.mod_one Nat.not_le Nat.not_lt Int.not_le Int.not_lt ge_iff_le gt_iff_lt

end SailArm
