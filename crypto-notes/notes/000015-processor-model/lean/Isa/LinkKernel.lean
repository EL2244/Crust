import Isa.LinkHoles
import Isa.Sym.KernelCheck
/-! # The check of the link, in the form that the kernel evaluates fastest: `part.k`, `partOk.k`, `piece.k` and `pieceOk.k`, each with its `k_eq` -/
namespace Isa.Link
open Lean Meta Elab Core
set_option maxRecDepth 100000

-- copies of what lies outside this namespace are named below it, so that other modules may make their own
run_cmd Kernelize.scope.set `Isa.Link

/-- The decoder asks for the number of bytes that it is given, so it is given no more than it can read. -/
def short (a64 : Bool) (bs : List Byte) : Option (Instr × Nat) :=
  if a64 then
    match bs with
    | a :: b :: c :: d :: _ => (A64.decode (d ++ c ++ b ++ a)).map (·, 4)
    | _ => none
  else X86.decode (bs.take 15)
theorem short_eq : short = decode := funext fun a64 => funext fun bs => by
  cases a64
  · have (l : List Nat) (h : ∀ n ∈ l, n ≤ 15) : (l.findSome? fun n => (X86.look ((bs.take 15).take n)).filter fun y => y.2 == n && n ≤ (bs.take 15).length) =
        l.findSome? fun n => (X86.look (bs.take n)).filter fun y => y.2 == n && n ≤ bs.length := by
      induction l with
      | nil => rfl
      | cons n l ih =>
        have := h n (.head _)
        rw [List.findSome?_cons, List.findSome?_cons, ih fun k m => h k (.tail _ m), List.take_take, Nat.min_eq_left this, show decide (n ≤ (bs.take 15).length) = decide (n ≤ bs.length) by
          rw [List.length_take]; exact decide_eq_decide.2 (by omega)]
    exact this _ (by decide)
  · rfl
kernelize short
noncomputable def decode.k := short.k
theorem decode.k_eq : decode.k = decode := short.k_eq.trans short_eq
kernelize noSym
kernelize exprs
kernelize mapE
kernelize normAll
kernelize sameAll
kernelize names
kernelize off
kernelize fill

/-- A copy of f that calls the copies of what it names, where they exist, and is unchanged otherwise. -/
elab "rewire " f:ident : command => Command.liftTermElabM do
  let d ← getConstInfoDefn (← realizeGlobalConstNoOverload f)
  let env ← getEnv
  let cs ← d.value.getUsedConstants.filterM fun c => return env.contains (← Kernelize.eqName c) && (`Isa).isPrefixOf c && !(`Isa.Kernelize).isPrefixOf c
  for x in ← Kernelize.copy d d.value (cs.map (mkConst ·)) do addDecl x
  modifyEnv (addNoncomputable · (d.name ++ `k))

rewire pads._f
rewire pads
rewire aim
rewire one
rewire row
rewire rows._f
rewire rows
rewire part
rewire Owed.ok
rewire partOk
rewire Object.from
rewire piece
rewire pieceOk

end Isa.Link
