import Isa.Reach
/-! # Public functions that save and restore MXCSR without clearing -/
namespace Isa
open Core X86

/-- `SysVPublic` for callers whose MXCSR is below 2^16 (no bit above the sixteenth set, AMD's MM in bit 17 among them). -/
def SysVCall (env : Env) (p : Program) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  ∀ s u, g.Pre env p s → (s.reg Loc.mxcsr).toNat < 2 ^ 16 →
    ∃ n s' tr, run env n u s = some (s', tr) ∧ g.Post s s' ∧
      spec (g.bufs false s.reg s.mem) (s'.reg rax) (g.bufs true s.reg s'.mem) ∧ ∀ e ∈ tr, g.Safe env p s.reg e

/-- `abiCheck`, where MXCSR may come back from its saved low half. -/
def abiCheckP (g : Sig) (nD m r : Nat) (c1 c2 : Contract) : Bool :=
  let k1 := c1.after (g.atCall nD)
  let k2 := c2.after k1
  g.args.length ≤ 6 && g.stack % 8 == 0 &&
  c1.entry == g.entry && c1.exit == .code c2.entry &&
  c1.regions == g.regions1 nD && c2.regions == g.regions2 nD &&
  c1.pub == [] && c2.pub == [] &&
  (c1.aligns ++ c2.aligns).all (fun a => a.1 == nD && m % a.2.1 == 0 && a.2.2 < a.2.1 && (a.2.2 + g.stack) % a.2.1 == r % a.2.1) &&
  inpsDistinct c1.pre && inpsDistinct c2.pre &&
  c1.pre.all (fun e => e.1.ok g nD (!·.out) && (e.2.inp?.isSome || (g.pre1 nD).contains e)) &&
  c1.post.all (fun e => e.1.ok g nD (fun _ => false)) &&
  c2.pre.all (fun e => e.1.ok g nD (fun a => a.out || !g.alias) &&
    (e.2.inp?.isSome || (e.1.own nD && (c2.known k1 e.2).clean nD && c2.known k1 e.2 == k1 e.1))) &&
  c2.post.all (fun e => e.1.ok g nD (·.out)) &&
  c2.known k1 c2.exit == .init (.cell nD (g.stack / 8)) &&
  k2 (.reg rsp) == .ptr nD (BitVec.ofNat 64 (g.stack + 8)) &&
  g.saved.all (fun l => k2 (.reg l) == g.atCall nD (.reg l) || (l == Loc.mxcsr && k2 (.reg l) == .low (.reg l) 0)) &&
  (!g.clears || c1.post.all (fun e => !e.1.own nD || e.1 == .reg rax || (k2 e.1).clean nD) &&
    c2.post.all (fun e => !e.1.own nD || e.1 == .reg rax || (c2.known k1 e.2).clean nD)) &&
  (g.cells nD false c1.pre).all (·.1.all (·.inp?.isSome)) &&
  (g.cells nD true c2.post).all (·.1.all (·.pure)) &&
  (c1.post ++ c2.post).all fun e => match e.1 with | .reg l => l < Loc.count | _ => true

end Isa
