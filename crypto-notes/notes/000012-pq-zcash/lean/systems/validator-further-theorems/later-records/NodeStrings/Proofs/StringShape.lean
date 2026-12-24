import NodeStrings.Code.Node
import NodeStrings.Proofs.Widths
/-! What the node's strings are. -/
namespace ByteValidator.NodeStrings
open ExecLedger
variable {X : Type} (c : Cfg) (nf : Nets X) (g : Log)
/-- What the load test gives. -/
structure Tidy : Prop where
  life : 0 < c.life
  ru : ∀ i, (nf.kit i).rules.r[4]! < 2 ^ 64 ∧ (nf.kit i).rules.r[7]! ≤ 2 ^ 14
def named (ch : Chain) : List (ℕ × Str) := ch.forms.flatMap fun x => (x.filed c).map (x.t, ·)
def acts (l : List Form) : ℕ := (l.map (·.n)).sum
/-- L holds all strings written on the blocks bs, which parse as ch and take V to v. -/
structure Rep (bs : List Str) (v : CS) (L : List Str) (ch : Chain) : Prop where
  led : parse c bs = some ch ∧ ∃ ks, ledgerV c nf.net g bs = some (v.s, ks)
  hd : bs.length < 2 ^ 32 ∧ rest bs.length v <+: L
  all : ∀ e ∈ L, ht e ≤ bs.length ∧ e ≠ [] ∧ tag e < 7 ∧ (tag e < 5 → e.length < [38, 79, 93, 44, 110][(tag e).1]!)
  s0 : sel 0 L = ((named c ch).map fun z => ev 0 (z.1 + 1) z.2).reverse
  s1 : sel 1 L = (ch.mints.map fun m => ev 1 (m.t + 1) (le 2 m.i ++ (le 7 m.v ++ m.ow))).reverse
  s2 : ∀ e ∈ sel 2 L, ∃ m ∈ ch.moves, ∃ n r, e ∈ mvE n r m
  co : (v.s.purse = pur (held L) ∧ v.m.coins = mapOf coinD (held L) ∧ ((held L).map cid).Nodup) ∧ Bal L [] ∧
    (sel 3 L).map cid = (ch.moves.flatMap (·.2.ids)).reverse ∧ (sel 2 L).map cid = (made ch.moves).reverse
  s4 : v.s.anc = ((sel 4 L).take c.life).map (fun e => ((dat e).drop 40, (dat e).take 40)) ∧ (sel 4 L).map ht = (List.range (bs.length + 1)).reverse
  s5 : (files0 c g).bind ((sel 5 L).foldrM (fileD g)) = some v.s.files ∧ 2 ^ 14 * sz (sel 5 L) + v.s.cur.length ≤ 2 ^ 22 * v.s.files.size + acts ch.forms
  s6 : (sel 6 L).map ht = (List.range (bs.length + 1)).reverse ∧ ∀ e ∈ sel 6 L, e.length = 1765
  names : (∀ z, z ∈ v.s.names ↔ live c ch.len z.1 ∧ ∃ y ∈ named c ch, z = (c.era y.1, some y.2)) ∧ ∃ l : List Str, v.s.cur = l.map ([·])
  wf : (∀ x ∈ v.s.fr, x.length = 64) ∧ (∀ a ∈ v.s.anc, a.1.length = 64 ∧ a.2.length = 40) ∧ v.m.hh.length = 32 ∧ acts ch.forms ≤ 2 ^ 14 * bs.length
  num : (0 ≤ v.s.pool ∧ v.s.pool ≤ bs.length * 2 ^ 70) ∧ v.m.pool = v.s.pool ∧ v.n.1 ≤ 2 ^ 44 ∧ v.n.2.1 ≤ 2 ^ 44 ∧ v.n.2.2 ≤ 2 ^ 44
/-- What a node holds after the moves that give y: A is written above the deepest undo lo, B up to it. -/
def Has (δ : ℕ) (y : Ghost) (s : List Str) : Prop := let nf := (Raws.of y.fl).load; let lo := y.top - δ; (∃ r, loads y.c g y.fl r) ∧ Tidy y.c nf ∧
  (lo ≤ y.bs.length ∧ y.bs.length ≤ y.top ∧ y.top < 2 ^ 32) ∧ ∃ v v0 A B ch c0, Rep y.c nf g y.bs v (A ++ B) ch ∧ Rep y.c nf g (y.bs.take lo) v0 B c0 ∧
    (∀ e ∈ A, lo < ht e) ∧ Bal A (held B) ∧ s = le 4 y.bs.length :: le 4 y.top :: (A ++ base y.c lo B)
def HasI : Prop := ∀ δ g m, ∀ s ∈ theNode.after δ g m, m ≠ [] → Has g δ (ghost m) s
end ByteValidator.NodeStrings
