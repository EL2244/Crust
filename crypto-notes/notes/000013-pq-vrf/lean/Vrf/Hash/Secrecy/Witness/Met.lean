import Vrf.Hash.Secrecy.Witness.Pins
/-! # Each system has a simulator, and each system has attackers that the bounds cover -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
variable {Q : Type} {R : Q → Type}
/-- The simulator that runs the honest parties on the true oracle. It keeps the answer to an act until it is due. -/
def mimic (S : System Q R) : S.Sim where
  τ := S.Pub × S.σ × ((a : S.Act) → Option (S.Ans a))
  Z := Empty
  V _ := Unit
  ν _ := .pure ()
  start := (fun y => (y.1, y.1, y.2, fun _ => none)) <$> left (left S.start)
  oracle x t := (·, t) <$> left (left (call x))
  defined e t := Option.isSome <$> left (left (S.output t.1 e t.2.1))
  agrees a t := (fun r => (S.done a r.1, t.1, r.2, Function.update (fun _ => none) a (some r.1))) <$> left (left (S.act t.1 a t.2.1))
  act a _ t := (t.2.2 a).elim ((fun r => (r.1, t.1, r.2, t.2.2)) <$> left (left (S.act t.1 a t.2.1))) fun r => pure (r, t)
  peek p t := left (left (S.peek t.1 p t.2.1))
  keeps a t := by
    generalize left (left (S.act t.1 a t.2.1)) = p
    induction p with
    | ret r => simp only [Law.map_eq, Prog.bind, Leaves, Function.update_self, Option.elim]; exact rfl
    | draw μ k ih => exact ih
    | ask x k ih => exact ih
/-- Hashes x, asks for the output of y, and compares. -/
def compares {X : Type} (S : System X fun _ => Node) (x : X) (y : S.Entry) (f : Node → S.Out) : S.Player Prop := fun _ =>
  .ask (.inl x) fun a => .ask (.inr (.output y)) fun b => .ret (b = some (f a))
/-- The same with y as a challenge. -/
def tests {X : Type} (S : System X fun _ => Node) (x : X) (y : S.Entry) (f : Node → S.Out) : S.Tester := fun _ =>
  .ask (.inl x) fun a => .ask (.inr (.inr y)) fun b => .ret (b = some (f a))
/-- Each system has a simulator. An attacker and a tester with one hash and one request are played with one classical call. -/
theorem covered : (∀ (Q : Type) (R : Q → Type) (S : System Q R), Nonempty S.Sim) ∧
    ∀ (X : Type) (S : System X fun _ => Node) x y f, Plays Sum.isLeft 0 0 1 (compares S x y f) ∧ Plays Sum.isLeft 0 0 1 (tests S x y f) :=
  ⟨fun _ _ S => ⟨mimic S⟩, fun _ _ _ _ _ => ⟨(playsAll ..).1 _ 1 fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    (playsAll ..).1 _ 1 fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
/-- 2^40 chain trees of 1,024 chains of length 1,024, at the byte map and with corruption. -/
abbrev trees := chainSystem (⟨Point.bytes, fun x y => (separated 32 32 x y).1⟩ : Point Node Node Bytes ↪ Bytes)
  ⟨10, 1024, by decide, by decide⟩ (2 ^ 40) true
/-- These attackers meet the premises on chain trees at the page's sizes, with δ = 2^-196. -/
theorem atPage : ((2 ^ 40 : ℕ) * 2 ^ 10 * (1024 : ℕ) / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 196 ∧
    Plays Sum.isLeft 0 0 1 (compares trees [] (0, (0, ⟨0, by decide⟩), []) id) ∧
    Plays Sum.isLeft 0 0 1 (tests trees [] (0, (0, ⟨0, by decide⟩), []) id) := ⟨by norm_num, covered.2 ..⟩
end Vrf.Hash.Secrecy.Witness
