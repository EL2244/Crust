import Gen.Field
import NistP.Arith.CertElab
import NistP.Arith.CertSound
import NistP.Arith.Hint.Field
import NistP.Arith.SlpEquivFind
import NistP.Cert.Field.Bridge
import NistP.Spec.Params
/-! # The products and squares of code/c/field/portable.c

Note 000002's search finds a certificate for each routine, and the kernel runs the checker on it. -/
namespace HashToGroup.Field
open NistP Isa NistP.Arith Lean Elab Command

set_option maxRecDepth 1000000
set_option exponentiation.threshold 600

/-- The routine f maps the side inp to the side out and acts as the chain modulo m. -/
structure Job where
  m : ℕ
  inp : Side
  out : Side
  f : Fn
  chain : Chain

/-- k elements of n limbs in radix 2^r, with upper bounds on the first words. -/
def side (r n k : ℕ) (bounds : List ℕ) (sums : List (Fe × Rng) := []) : Side where
  words := bounds.zipIdx.map fun (b, i) => (i, ⟨0, b⟩)
  sums := sums
  elems := (List.range k).map fun j => limbsFrom r 1 (j * n) n

def times : Chain := ⟨2, [(⟨2, [.mul (.var 0) (.var 1)], [2]⟩, [.var 0, .var 1])], [.var 2]⟩
def square : Chain := ⟨1, [(⟨1, [.sq (.var 0)], [1]⟩, [.var 0])], [.var 1]⟩

def canonical : Side := side 64 6 1 (.replicate 6 (2 ^ 64 - 1)) [(limbsFrom 64 1 0 6, ⟨0, params384.p - 1⟩)]
def magnitude (m : ℕ) : List ℕ := .replicate 8 (m * (2 ^ 58 + 2 ^ 16)) ++ [m * (2 ^ 57 + 2 ^ 16)]

def Mul384 : Job := ⟨params384.p, side 64 6 2 [], canonical, code.fastp384_fe_mul_portable, times⟩
def Sqr384 : Job := ⟨params384.p, side 64 6 1 [], canonical, code.fastp384_fe_sqr_portable, square⟩
def Mul521 : Job :=
  ⟨params521.p, side 58 9 2 (magnitude 8 ++ magnitude 8), side 58 9 1 (magnitude 1), code.fastp521_fe_mul_portable, times⟩
def Sqr521 : Job := ⟨params521.p, side 58 9 1 (magnitude 8), side 58 9 1 (magnitude 1), code.fastp521_fe_sqr_portable, square⟩

def Job.Holds (j : Job) : Prop := ∀ F : Calls, Refines j.m j.inp j.out (j.f.eval F) (j.f.Pre F) j.chain.eval

theorem Job.holds (j : Job) (c : Cert) (h : c.check j.m j.inp j.out [] j.f j.chain = true) : j.Holds :=
  fun F => Cert.refines h F calls_nil

/-- Defines `name` as the certificate that the search finds. -/
def Job.certify (j : Job) (name : Name) : CoreM Unit := do
  let r ← ofExcept (Hint.search ⟨j.m, j.inp, j.out, ⟨j.inp.elems.length, [], []⟩⟩ true [] (fun _ _ => []) j.f)
  let h := EquivFind.find j.m r.spec.prog j.chain
  let prog := mkApp3 (mkConst ``Slp.mk) (toExpr r.spec.prog.nIn) (← addPieces (name ++ `lines) r.spec.prog.lines.toArray)
    (toExpr r.spec.prog.outs)
  addPlain name (mkConst ``Cert) (mkApp4 (mkConst ``Cert.mk) prog (← addPieces (name ++ `cmds) r.cert.toArray) (toExpr r.final)
    (mkApp3 (mkConst ``EquivHints.mk) (toExpr h.keep) (← addPieces (name ++ `hints) h.lines.toArray) (toExpr h.outs)))

run_cmd liftCoreM do
  for (j, name) in [(Mul384, ``Mul384), (Sqr384, ``Sqr384), (Mul521, ``Mul521), (Sqr521, ``Sqr521)] do j.certify (name ++ `cert)

theorem mul384 : Mul384.Holds := Mul384.holds Mul384.cert (by decide +kernel)
theorem sqr384 : Sqr384.Holds := Sqr384.holds Sqr384.cert (by decide +kernel)
theorem mul521 : Mul521.Holds := Mul521.holds Mul521.cert (by decide +kernel)
theorem sqr521 : Sqr521.Holds := Sqr521.holds Sqr521.cert (by decide +kernel)

end HashToGroup.Field
