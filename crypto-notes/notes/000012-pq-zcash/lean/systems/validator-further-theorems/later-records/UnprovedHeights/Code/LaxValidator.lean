import Authority.ApprovalTables.Plain
/-! V, but at heights A: no proof is tested, columns 8-10 and the header's digest of columns are unread (only their sizes, below 2^28). -/
namespace ByteValidator
def refit (b : Str) (u : List Str) : Str := b.take 164 ++ (hc 12 (u.zipIdx.flatMap fun z => hc z.2 z.1) ++ u.flatMap fun x => lebE 5 x.length ++ x)
def put3 (u : List Str) (x y z : Str) : List Str := ((u.set 8 x).set 9 y).set 10 z
variable {X : Type} (M : Mods X) (c : Cfg) (nf : Nets X) (g : Log) (A : Nat → Bool)
def Form.stubs (f : Form) : Nat := let C := (f.n + 1) / 2
  420 * ((C + 7) / 8) + 180 * if f.w / 2 ^ 66 % 4 = 3 then f.x / 4096 + 1 else min C (c.br f.t).rs
/-- Blank stubs, one list of all groups, one empty seal. -/
def blank (t : Nat) (u : List Str) : List Str := let l := ((forms c t (u.getD 1 []).length).run' u).getD []; let n := lebE 5 (l.map fun f => (f.n + 1) / 2).sum
  if l = [] then u else put3 u (zero (l.map (·.stubs c)).sum) ([1, 0, 0, 0, 0] ++ (n ++ n)) [0]
def VS.other (v : VS) (b : Str) : Except String VS := do
  let u ← orE "cols" (cols b); let e := put3 u [] [] []; let w := blank c v.s.len e
  let _ ← orE "size" (test (∀ x ∈ u ++ w, x.length < 2 ^ 28))
  let r ← orE "ledger" (v.s.step c nf.net g (refit b w))
  let m ← more c nf.net (nf.kit r.2.br).rules g v.s r.1 v.m (refit b e) {r.2 with cols := e, lists := []}
  pure ⟨r.1, {m with hh := hc 13 ((c.br v.s.len).bd ++ b.take 196)}, v.R, []⟩
def VS.either (v : VS) (b : Str) : Except String VS := if A v.s.len then v.other c nf g b else v.step M c nf g b
def afterO (r : Coin) (bs : List Str) : Option VS := (VS.init M c nf g r).bind fun v => (bs.foldlM (VS.either M c nf g A) v).toOption
def laxO (c : Cfg) (x : (Nat → Bool) × List ByteArray) (r : Coin) (g : Log) (bs : List Str) : Option Report := let f := Raws.of x.2
  (f.check c g).bind fun D => (afterO theM c f.load g x.1 r bs).map (·.R.wider D)
end ByteValidator
