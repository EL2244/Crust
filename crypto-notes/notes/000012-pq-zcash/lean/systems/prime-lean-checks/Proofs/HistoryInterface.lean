import Proofs.ProofBase
import LedgerSpec.HistoryDemands
/-! What the proofs use of a history instance. -/
namespace PrimeDesign
abbrev Blk := List (W × List W)
def Blk.words (b : Blk) : List W := b.flatMap (·.2)
variable (c : Cfg) (Hi : Hist) (E : Env) (C : Ev → Prop)
/-- s is the validator's history state after the blocks B. -/
inductive Run : List Blk → Hi.St → Prop
  | nil {s} : Ok E C Hi.init s → Run [] s
  | snoc {B s b s'} : Run B s → B.length < 2 ^ 32 → (∀ x ∈ b, Ok E C (name c .tg x.2) x.1 ∧ x.2 ≠ [] ∧ x.2.Pairwise (· ≤ ·)) →
      Ok E C (Hi.tick s B.length b) s' → Run (B ++ [b]) s'
/-- x is filed in block t. -/
def Filed (B : List Blk) (t : Nat) (x : W) : Prop := ∃ b, B[t]? = some b ∧ x ∈ b.words
/-- At a l e: the word a is a position of the real chain B, fixed by the first l blocks, of index e. Inv: what every derived object meets. -/
structure Laws (B : List Blk) (At : W → Nat → Nat → Prop) (Inv : Hi.Ob → Prop) : Prop where
  adm : ∀ l s e a, l ≤ B.length → Run c Hi E C (B.take l) s → (e, a) ∈ Hi.seen s → At a l e ∧ e ≤ c.ep l
  step : ∀ w l r o, (∀ x ∈ l, Inv x) → (∀ x ∈ r, Inv x) → Ok E C (Hi.step w l r) o → Inv o
  lift : ∀ o w a a' l e, (∀ x ∈ o, Inv x) → Ok E C (Hi.lift o w a) a' → At a' l e → At a l e
  born : ∀ w cm e0 e a l e', Ok E C (Hi.born w cm e0) (e, a) → At a l e' → e = e' ∧ e ≤ e0 ∧ ∃ t, t < l ∧ c.ep t = e0 ∧ Filed B t cm
  absent : ∀ o w x y l e', (∀ x ∈ o, Inv x) → Ok E C (Hi.absent o w x) y → At y.hi l e' →
    e' = y.e + 1 ∧ At y.lo l y.e ∧ ∀ t, c.ep t = y.e → ¬ Filed B t x
  member : ∀ o w x y l e', (∀ x ∈ o, Inv x) → Ok E C (Hi.member o w x) y → At y.hi l e' →
    e' = y.e + 1 ∧ At y.lo l y.e ∧ ∃ t, t < l ∧ c.ep t = y.e ∧ Filed B t x
  cross : ∀ a e hi l e', Ok E C (Hi.cross a (e + 1)) hi → e < 2 ^ 32 → At hi l e' → At a l e
  kind : ∀ o y, Ok E C (Hi.head o) y → ∃ t r, y.1 = t :: r ∧ t < 8
  head : ∀ o o' y y', Ok E C (Hi.head o) y → Ok E C (Hi.head o') y' → (∀ n ∈ y.1, n < 2 ^ 72) → (∀ n ∈ y'.1, n < 2 ^ 72) →
    y.1.map num ++ y.2 = y'.1.map num ++ y'.2 → o = o'
/-- The obligation of an instance. -/
def HistOK : Prop := ∀ (E : Env) (C : Ev → Prop), Good E C → ∀ B s, Run c Hi E C B s → ∃ At Inv, Laws c Hi E C B At Inv
end PrimeDesign
