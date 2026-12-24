import Validator.ValidatorProofs.CoreIface
import Validator.ValidatorProofs.Sim
import Validator.ValidatorParts.Main
/-! What the glue takes from leaf, seal and ledger, item by item (glue proves Parts from it). -/
open Classical
namespace ByteValidator
open _root_.ByteValidator.Core
/-- The statement less all that the relation does not read; it keeps Fits. -/
def Stmt.norm (x : Stmt) : Stmt := {x with step := 0, pre := [], deps := [], stub := zero 420, as := []}
def Tables.okA (T : Tables) (i : ℕ) (a : Ans) : Prop := zbits i a ∧ (T.coin i a).isSome
def Tables.co6 (T : Tables) (as : List Ans) : Str := (T.coins 0 as).getD []
/-- The digests of the stub, the places and the first six coins of an item, as an octet. -/
def Item.oct (T : Tables) (i : Item) : Octet :=
  ⟨(List.range 7).map fun k => zero 64 ++ sl i.st.stub (60 * k) 60, [], 8, placesOf 40 (i.co.drop T.n6), i.co.take T.n6⟩
variable {X : Type} (M : Mods X) (c : Cfg) (fl : Files X)
/-- The leaf. chk x co c1 rt ms: the five checks and formats, on the first six coins co. -/
structure LeafI where
  chk : Stmt → Str → Str → Str → List Str → Prop
  ports : Str → Ports
  know : ∀ (x : Stmt) (c1 rt : Str) (f : ℕ → Str), x.Fits → x.pid = c.pid → x.K = fl.tb.K → Safe mL fl.tb.okA (fun ms as => ∀ T : Finset ℕ,
    (∀ p ∈ T, p < 2 ^ 16 ∧ M.keep fl (fl.tb.co6 as) ms[0]! ms[5]! p (f p)) → mL < (U Ans).P (fun a => fl.tb.okA 6 a ∧ ∀ p ∈ places a, p ∈ T) →
    chk x (fl.tb.co6 as) c1 rt ms → ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows (mkV M) T f) s → Kn s) → ∃ w, Rel c Kn x (ports c1) w) 6 [] []
variable {M c fl} (L : LeafI M c fl)
/-- What a seal shows of an item. -/
def LeafI.Shows (S : Str → Prop) (i : Item) : Prop := let o := i.oct fl.tb; ∃ b : Body, o.Sp S (i.st.g % 8) b ∧
  L.chk i.st.norm o.ctx b.c1 b.rt (b.ms 6) ∧ (∀ p ∈ o.places, M.keep fl o.ctx (b.m 1) (b.m 6) p (b.col p)) ∧ Tie S i.st (L.ports b.c1)
/-- The columns of the first tree. -/
def Seal.cols (z : Seal) (Us : List Orc) (q : ℕ) : Str := ((Us[0]?.getD default : Orc) (lg z.n, (16 * z.w + 87) / 88, q)).getD []
/-- The seal, for ANY list of items in format: coins are any bytes, so ver tests what it needs of them. -/
def LeafI.Sealed : Prop := ∀ l, ListOk fl.tb.nco l →
  (M.ver fl l).Safe (fun z Us => ∀ i ∈ l, L.Shows (Spelled 3 (z.Holds (mkV M) (z.cols Us))) i) []
/-- The ledger. -/
def LedgerV : Prop := ∀ c net g bs s ks, ledgerV c net g bs = some (s, ks) → (parse c bs = some s.ch ∧ c.Ok ∧ Valid c s.ch (ks.flatMap (·.ys))) ∧
  ∀ k ∈ ks, ∀ y ∈ k.ys, ∀ x ∈ y.st, Bound c net g x
/-- The glue (proved as ByteValidator.glue). -/
def Glue : Prop := LedgerV → ∀ {X} (M : Mods X) c fl r, (M.ok c fl r → ∃ L : LeafI M c fl, L.Sealed) → Nonempty (Parts (mkV M) c fl r)
end ByteValidator
