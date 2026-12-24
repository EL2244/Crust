import Isa.Sym.Chunks
import Isa.Kernelize
/-! # The symbolic executor in the form that the kernel evaluates fastest (for `sym_extract .. kernel`) -/
namespace Isa.Sym
open Core X86

set_option maxRecDepth 100000

kernelize startT
kernelize runT
kernelize finishN
kernelize wfTake

theorem Reach.startK {code data p j r} (e : startT.k data p j = some r) : Reach code data p j 0 r :=
  .start (startT.k_eq ▸ e)

theorem Reach.stepK {code data p j n m r r'} (H : Reach code data p j n r)
    (e : runT.k code p j m r H.ok = some r') : Reach code data p j (n + m) r' := H.step (runT.k_eq ▸ e)

theorem wfTakeK {n i l j r} (e : wfTake.k n i l = some (j, r)) (w : wfBody j r = true) : wfBody i l = true :=
  wfTake_sound (wfTake.k_eq ▸ e) w

theorem Reach.checkK {code data p j r c fn} (hc : code = Trie.ofList p.code) (hd : data = SMem.init p.data)
    (H : Reach code data p j j.steps r) (e : finishN.k p j r H.ok = some (c, fn)) (w : wfBody fn.nIn fn.body = true) :
    Sym.check p j = some (c, fn) :=
  H.check hc hd (finishN_wf (finishN.k_eq ▸ e) w)

end Isa.Sym
