import Vrf.Hash.SelfSalt.Statement
import Vrf.Hash.SelfSalt.Statement.Secrecy
/-! # Uses and variants that lose the games on bias, outsiders and secrecy -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core
variable {X Msg : Type} {w : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X)

/-! ## Bias -/
/-- The owner reads its output at slot 2 before it registers, and writes it into a second key. It skips slot 1. -/
def early (m : Msg) : Owner X w 2 Unit where
  σ := Unit
  first := do
    let v ← step (oracle e) 0 2 0 0; let u ← step (oracle e) 0 1 v 0; let y ← output (oracle e) ⟨0, u, v⟩ 2 0 m
    pure (![⟨0, u, v⟩, ⟨0, cut w y hw.out, 0⟩], ())
  rest _ _ := pure [(0, [.jump 0 0 0], ())]
def foretold (k : Fin 2 → Key w) (_ : Node) (l : List (Shown 2 2 Unit)) : Prop :=
  ∃ y ∈ {y | cut w y hw.out = (k 1).u}, (0, 1, (), y) ∈ l
/-- **A message must name the beacon.** -/
def NoBeacon : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) (m : Msg),
  Allowed 2 (foretold (w := w)) (31 / 256 ^ w) ∧ Calls (early e m).first 3 ∧ (∀ σ β, Calls ((early e m).rest σ β) 0) ∧
  steers e 2 (fun _ _ _ => m) foretold 1 (early e m) = 1
/-- One key in two accounts. -/
def twice : Owner X w 2 Unit where
  σ := Unit
  first := do let u ← step (oracle e) 0 1 0 0; pure (fun _ => ⟨0, u, 0⟩, ())
  rest _ _ := pure [(0, [.next 0], ()), (1, [.next 0], ())]
def equal (_ : Fin 2 → Key w) (_ : Node) (l : List (Shown 2 1 Unit)) : Prop := ∃ y, (0, 0, (), y) ∈ l ∧ (1, 0, (), y) ∈ l
/-- **A message must name the account.** -/
def NoAccount : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) (inp : Node → Msg),
  Allowed 1 (equal (w := w)) (31 ^ 2 / 2 ^ 256) ∧ Calls (twice e).first 1 ∧ (∀ σ β, Calls ((twice e).rest σ β) 0) ∧
  steers e 1 (fun _ β _ => inp β) equal 0 (twice e) = 1

/-! ## Outsiders -/
/-- Takes the last value of each proof, and checks nothing. -/
def lax (_ : Key w) (r : List (Move (Str w))) : Code X (Option (List (Str w))) :=
  pure (some (r.map fun | .next z => z | .jump _ _ z => z))
/-- The values of key i, and another one after j proofs, in the proof `last`. -/
def forge {n : ℕ} (i : Fin n) (j : ℕ) (last : Str w → Move (Str w)) (k : Fin n → Key w × List (Str w)) :
    Code X (Fin n × List (Move (Str w))) :=
  pure (i, (((k i).2.drop 2).take j).map .next ++ [last ((k i).2.getD (j + 2) 0 + 1)])
/-- **A follower that checks nothing** takes another value at any slot of any key, also by a proof that uses the budget of skips. -/
def LaxLoses : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) (n N s : ℕ) i, ∀ j < N, 0 < w →
  intrudes e lax n N 0 (forge i j .next) = 1 ∧ intrudes e lax n N (s + 1) (forge i j (.jump s 0)) = 1

/-! ## Secrecy -/
/-- The output leaves out the slot's value. -/
@[reducible] def bare (n N : ℕ) : System X fun _ => Node :=
  { system e n N with output := fun k c _ => some <$> output (oracle e) (k c.1) (c.2.1 + 1) 0 c.2.2 }
/-- Has slot 1 opened, and compares the challenge at slot 2 with one hash. -/
def peer (m : Msg) : (bare e 1 2).Tester := fun k => .ask (.inr (.inl (.act (0, 0)))) fun _ =>
  .ask (.inr (.inr (0, 1, m))) fun y => .ask (.inl (e (.output (k 0) (ix 2) 0 m))) fun y' => .ret (y = some y')
/-- **An output without x(j) is not pseudorandom,** and a slot stays closed when the one before it opens. -/
def BareLoses : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) (m : Msg),
  (∀ k, Law.Calls Sum.isLeft (peer e m k) 1) ∧ 1 - 1 / 2 ^ 256 ≤ (bare e 1 2).pseudorandom (rom X) (fun _ => unif Node) (peer e m)
end Vrf.Hash.SelfSalt
