import Validator.ValidatorParts.More
import Validator.ValidatorParts.Coin
import Validator.ValidatorParts.SealItems
/-! The validator, from its parts. -/
namespace ByteValidator
/-- Any data, fixed before G. -/
structure Files (X : Type) where
  net : Net
  rules : Rules
  (fd aty : Str)
  tb : Tables
  x : X
/-- ok tests the files, with V's coins; entry is the number of the entry of a list, ver its verifier, which outputs the shape of
its first tree (root empty); keep reads the first six coins. -/
structure Mods (X : Type) where
  ok : Cfg → Files X → Coin → Bool
  entry : Files X → List Item → Nat
  ver : Files X → List Item → XP Seal
  pass : Seal → Nat → Str → Bool
  keep : Files X → Str → Str → Str → Nat → Str → Bool
def orE {α : Type} (e : String) : Option α → Except String α
  | some a => pure a
  | none => throw e
variable {X : Type} (M : Mods X) (c : Cfg) (fl : Files X) (g : Log)
def mkItem (co : Str) (x : Stmt) : Option Item := if x.step = 0 ∧ x.pid = c.pid ∧ x.K = fl.tb.K then
  (if x.g < x.R then acOf g fl.aty x else some []).map fun ac => ⟨x.cut, co, ac⟩ else none
/-- An octet, what the report shows of it, its items. -/
def itemsOf (o : Oc) : Option (Octet × List Item) := (fl.tb.coins 0 o.ans).bind fun co =>
  (o.xs.mapM (mkItem c fl g co)).map (o.pub (placesOf 40 (co.drop fl.tb.n6)) (co.take fl.tb.n6), ·)
/-- One seal: its first tree and last state. -/
def sealV (its : Array Item) (z : List Nat × Str) : Except String (Seal × Str) := do
  let l0 := z.1.map (its[·]!)
  let l := l0.filter (·.pair) ++ l0.filter (!·.pair)
  let _ ← orE "fit" (test (ListOk fl.tb.nco l))
  let sid ← orE "log" ((Tm.sid fl.fd fl.aty (M.entry fl l) l).eval g)
  let r ← orE "seal" ((M.ver fl l).verify g sid z.2)
  let rt ← orE "seal" r.2.1.head?
  pure ({r.1 with root := rt}, r.2.2)
/-- The proofs of a block. -/
def proofs (k : Blk) : Except String (Report × List Str) := do
  let os ← orE "zero" (k.ys.mapM fun y => octets g y.st)
  let u ← orE "coin" (os.flatten.mapM (itemsOf c fl g))
  let its := (u.flatMap (·.2)).toArray
  let w := ((rlog k.cols).map (·.1)).getD []
  let _ ← orE "items" (test ((w.flatMap (·.1)).mergeSort = List.range its.size))
  let zs ← w.mapM (sealV M fl g its)
  pure (⟨zs.map (·.1), u.map (·.1)⟩, zs.map (·.2))
/-- The state, the report so far, the last states of the last block's seals. -/
structure VS where
  s : LS
  m : MS
  R : Report
  last : List Str
def VS.step (v : VS) (b : Str) : Except String VS := do
  let r ← orE "ledger" (v.s.step c fl.net g b)
  let m ← more c fl.net fl.rules g v.s r.1 v.m b r.2
  let p ← proofs M c fl g r.2
  let R : Report := ⟨p.1.seals ++ v.R.seals, p.1.octets ++ v.R.octets⟩
  let _ ← orE "brief" (test (R.seals.length ≤ 2 ^ 33 ∧ R.octets.length ≤ 2 ^ 41))
  pure ⟨r.1, m, R, p.2⟩
def VS.init (r : Coin) : Option VS := if M.ok c fl r then (LS.init c g).map (⟨·, .init, ⟨[], []⟩, []⟩) else none
/-- The state after the blocks bs. -/
def after (r : Coin) (bs : List Str) : Option VS := (VS.init M c fl g r).bind fun v => (bs.foldlM (VS.step M c fl g) v).toOption
theorem after_nil (r) : after M c fl g r [] = VS.init M c fl g r := by unfold after; cases VS.init M c fl g r <;> rfl
/-- The run may go block by block. -/
theorem after_snoc (r bs b) : after M c fl g r (bs ++ [b]) = (after M c fl g r bs).bind fun v => (v.step M c fl g b).toOption := by
  unfold after
  cases VS.init M c fl g r with
  | none => rfl
  | some v =>
    simp only [Option.bind_some, List.foldlM_append, List.foldlM_cons, List.foldlM_nil, bind_pure]
    cases bs.foldlM (VS.step M c fl g) v <;> rfl
def mkV : Validator where
  Files := Files X
  run c fl r g bs := (after M c fl g r bs).map (·.R)
  pass z := M.pass {z with root := []}
  keep fl o := M.keep fl o.ctx
  ze := ZE.toList.take 16
  wt := WC.toList
  tf := TF.toList
  om := CB.toList.take 26
end ByteValidator
