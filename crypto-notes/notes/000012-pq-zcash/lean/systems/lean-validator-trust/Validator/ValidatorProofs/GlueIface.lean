import Validator.ValidatorProofs.CoreIface
import Validator.ValidatorProofs.Sim
import Validator.ValidatorParts.Main
/-! What Glue.lean needs from the wallet proof, the block proof and the ledger, item by item, in order to compose them. -/
open Classical
namespace ByteValidator
open _root_.ByteValidator.Core
/-- The statement less all that the relation does not read; it keeps Fits. -/
def Stmt.norm (x : Stmt) : Stmt := {x with step := 0, br := 0, pre := [], deps := [], stub := zero 420, as := []}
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
  know : ∀ (x : Stmt) (c1 rt : Str) (f : ℕ → Str), x.Fits → x.pid = c.pid → x.K = fl.tb.K → Core.Safe mL fl.tb.okA (fun ms as => ∀ T : Finset ℕ,
    (∀ p ∈ T, p < 2 ^ 16 ∧ M.keep fl (fl.tb.co6 as) ms[0]! ms[5]! p (f p)) → mL < (U Ans).P (fun a => fl.tb.okA 6 a ∧ ∀ p ∈ places a, p ∈ T) →
    chk x (fl.tb.co6 as) c1 rt ms → ∀ Kn : Str → Prop, (∀ s, Spelled 0 (Rows (mkV M) T f) s → Kn s) → ∃ w, Rel c Kn x (ports c1) w) 6 [] []
theorem safe_true {ok} {fin : List Str → List Ans → Prop} (h : ∀ ms as, fin ms as) : ∀ n ms as, Core.Safe mL ok fin n ms as
  | 0, _, _ => h _ _
  | n + 1, _, _ => (mul_le_mul_of_nonneg_left ((TapeTheorems.Law.P_mono _ fun _ x => x.2 fun _ => safe_true h n _ _).trans (TapeTheorems.Law.P_false _).le) (by norm_num)).trans
      (by rw [mL]; norm_num)
/-- The columns of the trees. -/
def Seal.cols (z : Seal) : List Orc → ℕ → ℕ → Str := colsL z.trees
end ByteValidator
