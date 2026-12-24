import Lean
import Isa.IR
/-! # Small word functions as terms -/
namespace Isa

/-- `len` bits of `a` from `lo` on, below `rest`. -/
def piece (a : W) (lo len : Nat) (rest : Nat) : Nat := (a.toNat >>> lo) % 2 ^ len + 2 ^ len * rest

section
variable (a b c : W) (w : Nat)
theorem nat_add : (Op.add.eval a b c).toNat = (a.toNat + b.toNat) % 2 ^ 64 := by simp [Op.eval]
theorem nat_sub : (Op.sub.eval a b c).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by simp [Op.eval, BitVec.toNat_sub]
theorem nat_mul : (Op.mul.eval a b c).toNat = (a.toNat * b.toNat) % 2 ^ 64 := by simp [Op.eval]
theorem nat_and : (Op.and.eval a b c).toNat = a.toNat &&& b.toNat := by simp [Op.eval]
theorem nat_or : (Op.or.eval a b c).toNat = a.toNat ||| b.toNat := by simp [Op.eval]
theorem nat_xor : (Op.xor.eval a b c).toNat = a.toNat ^^^ b.toNat := by simp [Op.eval]
theorem nat_adc : (Op.adc.eval a b c).toNat = (a.toNat + b.toNat + c.toNat % 2) % 2 ^ 64 := by simp [Op.eval]
theorem nat_sbb : (Op.sbb.eval a b c).toNat = (2 ^ 65 - b.toNat - c.toNat % 2 + a.toNat) % 2 ^ 64 := by
  have := a.isLt; have := b.isLt
  simp [Op.eval, BitVec.toNat_sub]; omega
theorem nat_ofBool (x : Prop) [Decidable x] : (W.ofBool (decide x)).toNat = if x then 1 else 0 := by
  by_cases h : x <;> simp [W.ofBool, h]
theorem nat_borrow : ((Op.borrow w).eval a b c).toNat =
    if a.toNat % 2 ^ w < b.toNat % 2 ^ w + c.toNat % 2 then 1 else 0 := nat_ofBool _
theorem nat_carry : ((Op.carry w).eval a b c).toNat =
    if 2 ^ w ≤ a.toNat % 2 ^ w + b.toNat % 2 ^ w + c.toNat % 2 then 1 else 0 := nat_ofBool _
theorem nat_eqz : (Op.eqz.eval a b c).toNat = if a.toNat = 0 then 1 else 0 := by
  rw [Op.eval, nat_ofBool]; simp [BitVec.toNat_eq]
theorem nat_ltu : (Op.ltu.eval a b c).toNat = if a.toNat < b.toNat then 1 else 0 := nat_ofBool _
theorem nat_mux : (Op.mux.eval a b c).toNat = if a.toNat = 0 then c.toNat else b.toNat := by
  rw [Op.eval]; by_cases h : a = 0 <;> simp [h, BitVec.toNat_eq] at * <;> simp [h]
theorem ne_zero_nat : a ≠ 0 ↔ a.toNat ≠ 0 := by simp [BitVec.toNat_eq]
end

/-- Words as numbers. -/
macro "word_nat " loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [nat_add, nat_sub, nat_mul, nat_and, nat_or, nat_xor, nat_adc, nat_sbb, nat_borrow, nat_carry, nat_eqz,
    nat_ltu, nat_mux, ne_zero_nat, piece, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.div_one, Nat.reduceDiv, Nat.reduceSub, Nat.pow_zero,
    List.map_cons, List.map_nil, List.cons.injEq, and_true] $[$loc]?)

open Lean Elab Term Meta

def wordLit (v : W) : Expr := toExpr v

/-- The nodes of a function without calls, as terms, and its assumptions. -/
def fnTerms (f : Fn) (xs : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let mut v := xs.extract 0 f.nIn
  if v.size < f.nIn then throwError "inputs are missing"
  let mut as := #[]
  for s in f.body do
    let at_ : Atom → Expr := fun | .c w => wordLit w | .n i => v[i]!
    match s with
    | .op o a b c =>
      let oe ← match o with
        | .carry w => pure (mkApp (mkConst ``Op.carry) (toExpr w))
        | .borrow w => pure (mkApp (mkConst ``Op.borrow) (toExpr w))
        | .ovfAdd w => pure (mkApp (mkConst ``Op.ovfAdd) (toExpr w))
        | .ovfSub w => pure (mkApp (mkConst ``Op.ovfSub) (toExpr w))
        | .tern w => pure (mkApp (mkConst ``Op.tern) (toExpr w))
        | .sext w => pure (mkApp (mkConst ``Op.sext) (toExpr w))
        | .ext x y => pure (mkApp2 (mkConst ``Op.ext) (toExpr x) (toExpr y))
        | o => pure (mkConst (toString (repr o)).toName)
      v := v.push (mkApp4 (mkConst ``Op.eval) oe (at_ a) (at_ b) (at_ c))
    | .cat l =>
      let n := l.foldr (fun x r => mkApp4 (mkConst ``piece) (at_ x.src) (toExpr x.lo) (toExpr x.len) r) (toExpr 0)
      v := v.push (mkApp2 (mkConst ``BitVec.ofNat) (toExpr 64) n)
    | .assert a => as := as.push (at_ a)
    | _ => throwError "calls and selections are not unfolded"
  pure (f.outs.toArray.map (fun | .c w => wordLit w | .n i => v[i]!), as)

def Fn.asserts (F : Calls) (f : Fn) (x : List W) : List W :=
  f.body.filterMap fun | .assert a => some (a.eval (f.nodes F.fn x)) | _ => none

theorem Fn.pre_of (F : Calls) (f : Fn) (x : List W) (h : f.body.all (fun | .app .. => false | _ => true) = true)
    (k : ∀ w ∈ f.asserts F x, w ≠ 0) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s with
  | assert a => exact k _ (List.mem_filterMap.2 ⟨_, hs, rfl⟩)
  | app => cases this
  | _ => trivial

def listOf (e : Expr) : MetaM (Array Expr) := do
  let some (_, l) := e.listLit? | throwError "a list of inputs is expected"
  pure l.toArray

simproc_decl reduceFnEval (Fn.eval _ _ _) := fun e => do
  let #[_, f, x] := e.getAppArgs | return .continue
  let some (_, xs) := x.listLit? | return .continue
  let fn ← unsafe evalExpr Fn (mkConst ``Fn) f
  let (o, _) ← fnTerms fn xs.toArray
  let r ← mkListLit (mkConst ``W) o.toList
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e r)) }

simproc_decl reduceFnAsserts (Fn.asserts _ _ _) := fun e => do
  let #[_, f, x] := e.getAppArgs | return .continue
  let some (_, xs) := x.listLit? | return .continue
  let fn ← unsafe evalExpr Fn (mkConst ``Fn) f
  let (_, a) ← fnTerms fn xs.toArray
  let r ← mkListLit (mkConst ``W) a.toList
  return .visit { expr := r, proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e r)) }

end Isa
