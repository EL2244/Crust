import Validator.Statement
import Validator.ValidatorParts.RoundPoints
import Validator.ValidatorProofs.LedIface
import Validator.ValidatorProofs.Know
import Validator.ValidatorProofs.Unif
/-! What the join takes. The join of the supply reduction proves Supply from Parts. -/
open Classical
namespace ByteValidator
open Core
/-- The strings of one group: c_1 (key, nx, ports, cr), rt (pc, tops), the messages of rounds 1..6 (from 0), columns by place. -/
structure Body where
  (c1 rt : Str)
  (m col : ℕ → Str)
def Body.ms (b : Body) (i : ℕ) : List Str := (List.range i).map fun k => b.m (k + 1)
def Octet.Sp (o : Octet) (S : Str → Prop) (j : ℕ) (b : Body) : Prop := o.Under S 0 j [] b.c1 ∧ o.Under S 0 j [1760] b.rt ∧
  (∀ i < 6, o.Msg S j (i + 1) (b.m (i + 1))) ∧ ∀ p ∈ o.places, o.Col S j p (b.col p)
/-- All that is fixed before the first coin: the bare statements of the octet, the place of the group, its first strings. -/
structure Hd where
  xs : List Stmt
  j : ℕ
  (c1 rt : Str)
def Oc.bare (o : Oc) : List Stmt := o.xs.map (·.bare)
def Oc.an (o : Oc) (i : ℕ) : Ans := o.ans.getD i default
def Oc.six (o : Oc) : List Ans := (List.range 6).map o.an
/-- The ledger's Bound, with so = bare of stmtOf. -/
def Bnd (pid : Str) (so : Str → List Str → Str → Str → ℕ → Stmt) (g : Log) (x : Stmt) : Prop := ∃ p q, dig g 1 rNx x.pre = some (x.nx, p) ∧
  nrOf g pid x.recs.reverse = some (x.nr, q) ∧ x.deps = p ++ q ∧ x.bare = so x.pre x.recs x.nx x.nr x.g
variable (V : Validator) (c : Cfg) (fl : V.Files)
/-- The interface of the wallet proof. ok admits an answer of G (its grinding bits are zero and its challenges parse); chk is the five checks, formats and the tests of the tables.
Reading.safe with Safe.mono gives know. -/
structure Leaf where
  ok : List Stmt → ℕ → Ans → Prop
  places : Ans → List ℕ
  ctx : List Stmt → List Ans → Str
  keep : Str → Str → Str → ℕ → Str → Bool
  chk : Hd → List Str → List Ans → Prop
  ports : Str → Ports
  keep_eq : ∀ o, V.keep fl o = keep o.ctx
  places_ok : ∀ a, places a ≠ [] ∧ ∀ p ∈ places a, p < 2 ^ 16
  know : ∀ (h : Hd) (f : ℕ → Str), Core.Safe mL (ok h.xs) (fun ms as => ∀ T : Finset ℕ,
    (∀ p ∈ T, p < 2 ^ 16 ∧ keep (ctx h.xs as) ms[0]! ms[5]! p (f p)) → mL < (U Ans).P (fun a => ok h.xs 6 a ∧ ∀ p ∈ places a, p ∈ T) → chk h ms as →
    ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows V T f) s → Kn s) → ∃ w, Rel c Kn h.xs[h.j]! (ports h.c1) w) 6 [] []
variable {V c fl} (L : Leaf V c fl)
def Leaf.pub (o : Oc) : Octet := o.pub (L.places (o.an 6)) (L.ctx o.bare o.six)
/-- V derived o on the log g. -/
def Leaf.Der (so : Str → List Str → Str → Str → ℕ → Stmt) (g : Log) (o : Oc) : Prop :=
  (∃ st no, octet g st no = some o) ∧ (∀ x ∈ o.xs, Bnd c.pid so g x) ∧ ∀ i < 7, L.ok o.bare i (o.an i)
/-- What a seal shows of group j: its strings lie in S, pass the checks and the test of each opened column, and tie. -/
def Leaf.Shows (S : Str → Prop) (o : Oc) (j : ℕ) : Prop := ∃ b : Body, (L.pub o).Sp S j b ∧ L.chk ⟨o.bare, j, b.c1, b.rt⟩ (b.ms 6) o.six ∧
  (∀ p ∈ L.places (o.an 6), L.keep (L.ctx o.bare o.six) (b.m 1) (b.m 6) p (b.col p)) ∧ Tie S o.xs[j]! (L.ports b.c1)
variable (V c fl) in
/-- For one coin r of V. -/
structure Parts (r : Coin) where
  L : Leaf V c fl
  so : Str → List Str → Str → Str → ℕ → Stmt
  I : ℕ → Log → Prop
  start : I 0 fun _ => none
  old : ∀ n g, I n g → I (n + 1) g
  new : ∀ n g p, I n g → g p = none → (U Ans).P (fun a => ¬ I (n + 1) (@Function.update _ _ (fun _ _ => propDecidable _) g p (some a))) ≤
    1 / 2 ^ 133 + (4 * n + 3) / 2 ^ 256
  glue : ∀ g bs R, V.run c fl r g bs = some R → ∃ ch ys, ∃ os : List Oc, (parse c bs = some ch ∧ c.Ok ∧ Valid c ch ys) ∧
    R.octets = os.map L.pub ∧ (∀ o ∈ os, L.Der so g o) ∧ (∀ y ∈ ys, ∀ x ∈ y.st, ∃ o ∈ os, x ∈ o.xs) ∧
    ∀ n, I n g → ∀ o ∈ os, ∀ j < o.xs.length, L.Shows (Spelled 3 fun a => ∃ z ∈ R.seals, z.Read V g a) o j
end ByteValidator
