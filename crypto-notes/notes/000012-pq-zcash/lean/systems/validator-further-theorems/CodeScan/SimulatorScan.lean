import CodeScan.CodeScan
import Hiding.HidingTheorem
/-! What the simulators read and reach. -/
namespace ByteValidator.Mk
/-- The simulator of a wallet proof reads the ports through one field element only, an affine function of their 113 words. -/
theorem sim_ports (f x po po' cs) (h : let T := tbOf f x.br x.step; let n := T.cn ((T.coS cs).take T.n6); let A := T.aw T.pre n x
    dot A.la (kws (le 1808 po) 113) 113 = dot A.la (kws (le 1808 po') 113) 113) : simB f x po cs = simB f x po' cs := by
  funext τ; simp only [simB, aim]; rw [h]
end ByteValidator.Mk
#print axioms ByteValidator.Mk.sim_ports
open Lean ByteValidator ScanKit.Scan in
run_cmd do
  let env ← getEnv
  for r in [``Mk.simB, ``ApprovalWords.expand] do
    let a := (closure env [r]).toList.filter (ours env)
    let uses := fun k => (a.filter fun n => (((env.find? n).get!.value? true).map (·.getUsedConstants.contains k)).getD false).toArray.qsort Name.lt
    _root_.IO.println s!"{r}: {a.length} own constants; flags {a.filterMap fun n => let f := flags env n; if f.isEmpty then none else some (n, f)}"
    for k in [``H, ``xof, ``perm, ``sponge, ``aes, ``sbox, ``Log, ``WellFounded.fix, ``Classical.choice, ``List.find?, ``Array.find?, ``Loop.forIn] do
      _root_.IO.println s!"  {k} is named in {uses k}"
