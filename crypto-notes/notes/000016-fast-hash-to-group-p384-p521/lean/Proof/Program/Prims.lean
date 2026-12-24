import Gen.Programs
import Spec.Points
/-! # What the operations of field.h do in the field, and a tactic that opens a program -/
namespace HashToGroup.Program
open Standards HashToGroup
open Rfc8017 (OS2IP I2OSP)
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p]

structure Prims (L : ℕ) (D : Key → Rel (GF p)) : Prop where
  mask_not : ∀ {a r}, D .mask_not [a] [r] → r.m = !a.m
  mask_and : ∀ {a b r}, D .mask_and [a, b] [r] → r.m = (a.m && b.m)
  mask_or : ∀ {a b r}, D .mask_or [a, b] [r] → r.m = (a.m || b.m)
  mask_xor : ∀ {a b r}, D .mask_xor [a, b] [r] → r.m = (a.m != b.m)
  mask_select : ∀ {u v c r}, D .mask_select [u, v, c] [r] → r.m = CMOV u.m v.m c.m
  mul : ∀ {a b r}, D .fe_mul [a, b] [r] → r.f = a.f * b.f
  sqr : ∀ {a r}, D .fe_sqr [a] [r] → r.f = a.f ^ 2
  sqrn : ∀ {a n r}, D .fe_sqrn [a, n] [r] → r.f = a.f ^ 2 ^ n.n
  add : ∀ {a b r}, D .fe_add [a, b] [r] → r.f = a.f + b.f
  sub : ∀ {a b r}, D .fe_sub [a, b] [r] → r.f = a.f - b.f
  neg : ∀ {a r}, D .fe_neg [a] [r] → r.f = -a.f
  cmov : ∀ {u v c r}, D .fe_cmov [u, v, c] [r] → r.f = CMOV u.f v.f c.m
  carry : ∀ {a r}, D .fe_carry [a] [r] → r.f = a.f
  mul_small : ∀ {a k r}, D .fe_mul_small [a, k] [r] → r.f = .ofNat p k.n * a.f
  is_zero : ∀ {a r}, D .fe_is_zero [a] [r] → r.m = decide (a.f = 0)
  is_odd : ∀ {a r}, D .fe_is_odd [a] [r] → r.m = odd a.f
  is_square : ∀ {a r}, D .fe_is_square [a] [r] → a.f ≠ 0 → r.m = IS_SQUARE a.f
  is_square2 : ∀ {a b r s}, D .fe_is_square2 [a, b] [r, s] →
    (a.f ≠ 0 → r.m = IS_SQUARE a.f) ∧ (b.f ≠ 0 → s.m = IS_SQUARE b.f)
  inv : ∀ {a r}, D .fe_inv [a] [r] → a.f ≠ 0 → r.f = a.f⁻¹
  inv_is_square : ∀ {a r s}, D .fe_inv_is_square [a] [r, s] → a.f ≠ 0 → r.f = a.f⁻¹ ∧ s.m = IS_SQUARE a.f
  from_bytes : ∀ {a r}, D .fe_from_bytes [a] [r] → r.f = half a.b
  from_wide : ∀ {a r}, D .fe_from_wide [a] [r] → r.f = .ofNat p (OS2IP a.b)
  top_bit : ∀ {a r}, D .top_bit [a] [r] → r.m = (a.b.headD 0).msb
  to_bytes : ∀ {a r}, D .fe_to_bytes [a] [r] → (I2OSP a.f.val L).map (·.toList) = some r.b
  load2 : ∀ {a b r}, D .fe2_load [a, b] [r] → r.f = a.f ∧ r.g = b.f
  store2 : ∀ {x a b}, D .fe2_store [x] [a, b] → a.f = x.f ∧ b.f = x.g
  mul2 : ∀ {x y r}, D .fe2_mul [x, y] [r] → r.f = x.f * y.f ∧ r.g = x.g * y.g
  sqrn2 : ∀ {x n r}, D .fe2_sqrn [x, n] [r] → r.f = x.f ^ 2 ^ n.n ∧ r.g = x.g ^ 2 ^ n.n
  put_words : ∀ {a r}, D .put_words [a] [r] → r.f = a.f

/-- The powers of one element, and the addition chains on pairs, have their exponents. -/
structure Chains (D : Key → Rel (GF p)) : Prop where
  p1d4 : ∀ {a r}, D .pow_p1d4 [a] [r] → r.f = a.f ^ ((p + 1) / 4)
  m3d4 : ∀ {a r}, D .pow_m3d4 [a] [r] → r.f = a.f ^ ((p - 3) / 4)
  p1d8 : ∀ {a r}, D .pow_p1d8 [a] [r] → r.f = a.f ^ ((p + 1) / 8)
  m7d8 : ∀ {a r}, D .pow_m7d8 [a] [r] → r.f = a.f ^ ((p - 7) / 8)
  p1d4' : ∀ {a r}, D .chain2_p1d4 [a] [r] → r.f = a.f ^ ((p + 1) / 4) ∧ r.g = a.g ^ ((p + 1) / 4)
  m3d4' : ∀ {a r}, D .chain2_m3d4 [a] [r] → r.f = a.f ^ ((p - 3) / 4) ∧ r.g = a.g ^ ((p - 3) / 4)
  p1d8' : ∀ {a r}, D .chain2_p1d8 [a] [r] → r.f = a.f ^ ((p + 1) / 8) ∧ r.g = a.g ^ ((p + 1) / 8)
  m7d8' : ∀ {a r}, D .chain2_m7d8 [a] [r] → r.f = a.f ^ ((p - 7) / 8) ∧ r.g = a.g ^ ((p - 7) / 8)

/-- The two further powers of P-384. -/
structure Pows12 (D : Key → Rel (GF p)) : Prop where
  p1d12 : ∀ {a r}, D .pow_p1d12 [a] [r] → r.f = a.f ^ ((p + 1) / 12)
  m11d12 : ∀ {a r}, D .pow_m11d12 [a] [r] → r.f = a.f ^ ((p - 11) / 12)

/-- The functions of the C text on one curve, seen in the field. -/
structure Sem (E : Weierstrass (GF p)) (L : ℕ) (w : Which) where
  D : Key → Rel (GF p)
  κ : Cst → GF p
  prims : Prims L D
  chains : Chains D
  common : Unfolds D κ (Gen.common w)
  zero : κ .ZERO = 0
  one : κ .ONE = 1
  three : κ .THREE = 3
  b : κ .B = E.b
  eta : κ .ETA = ETA E
  x0 : κ .X0 = X0 E
  x1 : κ .X1 = X1 E

/-- The value of a constant, from its limbs in radix 2^r. -/
def kappa (p : ℕ) [NeZero p] (r : ℕ) (cs : List (Cst × List Isa.W)) (c : Cst) : GF p :=
  .ofNat p (NistP.Shell.val r ((cs.lookup c).getD []))

abbrev κ384 := kappa Sp800186.P384.p 64 consts384
abbrev κ521 := kappa Sp800186.P521.p 58 consts521

theorem Unfolds.at {K : Type} [Zero K] {D : Key → Rel K} {κ : Cst → K} {T} (U : Unfolds D κ T) {k xs ys} (h : D k xs ys)
    {P} (e : T.lookup k = some P) : P.Does D κ xs ys := by
  induction T with
  | nil => cases e
  | cons x r ih =>
    rw [List.lookup_cons] at e
    split at e
    · rename_i q
      exact Option.some.inj e ▸ U x (List.mem_cons_self ..) xs ys (eq_of_beq q ▸ h)
    · exact ih (fun y hy => U y (List.mem_cons_of_mem _ hy)) e

open Lean Meta Elab Tactic

/-- The key of the first premise of the form `D key xs ys`. -/
def keyOf (e : Expr) : MetaM (Option Name) := do
  forallTelescope (← inferType e) fun xs _ => do
    for x in xs do
      let t ← inferType x
      if let some k := t.getAppArgs.find? (·.isConst) then
        if (``Key).isPrefixOf k.constName! then return some k.constName!
    return none

/-- `prog U h [l₁, …]`, for `U : Unfolds D κ T` and `h : D key xs ys`, brings in the registers `ρ`, substitutes operands and
results, and names the fact on the call that fills register `i` `hi`.  A call is replaced by the conclusion of the lemma
(or member of a structure of lemmas) for its key. -/
elab "prog " U:term:max h:term:max " [" ls:term,* "]" : tactic => withMainContext do
  let mut table : Array (Name × Expr) := #[]
  for l in ls.getElems do
    let e ← Term.elabTerm (← if l.raw.isIdent then `(@$l) else pure l) none
    let e := (← abstractMVars (← instantiateMVars e)).expr
    let t ← whnfR (← inferType e)
    let parts ← match t.getAppFn.constName? with
      | some s => if isStructure (← getEnv) s then (getStructureFields (← getEnv) s).mapM (mkProjection e ·) else pure #[e]
      | none => pure #[e]
    for p in parts do
      if let some k ← keyOf p then table := table.push (k, p)
  let [ρ, hin, hout, hs, rf] := [`ρ, `hin, `hout, `hs, `rfl].map mkIdent | unreachable!
  evalTactic (← `(tactic| obtain ⟨$ρ, $hin, $hout, $hs⟩ := Unfolds.at $U $h rfl))
  withMainContext do
    let some P := (← instantiateMVars (← getLocalDeclFromUserName `hs).type).getAppArgs.back? | throwError "prog"
    let some c := P.find? fun e => e.isConst && (`HashToGroup.Program.Gen).isPrefixOf e.constName! | throwError "prog {P}"
    let c := mkIdent c.constName!
    evalTactic (← `(tactic| simp only [$c:ident, regs, Sat, Ref.eval, List.map, List.cons.injEq, and_true, Nat.reduceAdd,
      Nat.zero_add] at $hin:ident $hout:ident $hs:ident))
  evalTactic (← `(tactic| (
    repeat (first | (obtain ⟨$rf:ident, $hin⟩ := $hin) | subst $hin)
    repeat (first | (obtain ⟨$rf:ident, $hout⟩ := $hout) | subst $hout))))
  let mut more := true
  while more do
    more ← withMainContext do
      let g ← getMainGoal
      let d ← getLocalDeclFromUserName `hs
      let t ← instantiateMVars d.type
      let (call, prf, rest) ← match t.and? with
        | some (a, _) => pure (a, ← mkAppM ``And.left #[d.toExpr], some (← mkAppM ``And.right #[d.toExpr]))
        | none => pure (t, d.toExpr, none)
      let args := call.getAppArgs
      let first := (args.back!.getArg! 1).appArg!
      let name := Name.mkSimple s!"h{first.nat?.getD 0}"
      let prf ← match table.find? (fun x => args.contains (mkConst x.1)) with
        | some (_, l) => do
          let (xs, bs, _) ← forallMetaTelescope (← inferType l)
          let mut n := 0
          for x in xs do
            n := n + 1
            let ty ← instantiateMVars (← inferType x)
            if ty.getAppArgs.any (fun a => a.isConst && (``Key).isPrefixOf a.constName!) then
              unless ← isDefEq ty call do throwError "prog: {ty} does not fit {call}"
              x.mvarId!.assign prf
              break
          for (x, b) in (xs.extract 0 n).zip bs do
            if b.isInstImplicit && !(← x.mvarId!.isAssigned) then x.mvarId!.assign (← synthInstance (← inferType x))
          instantiateMVars (mkAppN l (xs.extract 0 n))
        | none => pure prf
      let ty ← dsimp (← instantiateMVars (← inferType prf)).headBeta (← Simp.mkContext (simpTheorems := #[
        ← [``Val.fe, ``Val.num, ``Val.mask].foldlM (·.addDeclToUnfold ·) {}]))
      let (_, g) ← (← g.assert name ty.1 prf).intro1P
      let g ← match rest with
        | some r => do let (_, g) ← (← g.assert `hs (← inferType r) r).intro1P; g.clear d.fvarId
        | none => g.clear d.fvarId
      replaceMainGoal [g]
      pure rest.isSome

end HashToGroup.Program
