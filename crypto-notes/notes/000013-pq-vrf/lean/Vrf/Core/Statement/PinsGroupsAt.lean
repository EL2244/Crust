import Vrf.Core.Statement.Groups
/-! # Pins on the witnesses for many users, tags and committees: what they play, and their claims at numbers -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Quantum

/-- The bound at small numbers. Users fall to corruption, and an entry opens by a corruption or a proof of its own. The committee's
entry opens once each member is corrupt or voted on that input, under the rule of corruption that is given. -/
def GroupRules : Prop := guessBound 3 (Fin 4) (Fin 5) 10 2 8 9 = 39 ∧
  ∀ (n N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] i x,
    (∀ pk s, (users n N K C Y).act pk (.corrupt i) s = pure (some (s i).2, s)) ∧
    (∀ l, System.Opened (S := users n N K C Y) l (i, x) ↔ (.corrupt i, true) ∈ l ∨ (.prove i x (), true) ∈ l) ∧
    ∀ [AddCommGroup Y] may, (rules n N K C Y may).may = may ∧
      (∀ k l, (Threshold.system (rules n N K C Y may)).opens l (k, x) ↔ ∀ j, (.corrupt j, true) ∈ l ∨ (.vote j x, true) ∈ l) ∧
      ∀ (v : Fin n → Option Y) y, total v = some y ↔ ∃ f, v = some ∘ f ∧ y = ∑ j, f j
/-- The two reductions pass oracle calls on as they are. `links` makes at most one request for a request and none at its ends, and
`subtracts` at most `n` for a request, none at the start and `m n` at the end. -/
def GroupCosts : Prop := ∀ (n N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y],
  let ask := call (R := Two (Answer N K C Y) (users n N K C Y).Reply)
  (∀ α, let c := links n N K C Y α
    (∀ k, Law.Calls (fun _ => true) (c.first k) 0) ∧ (∀ z s, c.host (.inl z) s = (·, s) <$> ask (.inl z)) ∧
      (∀ z s, Law.Calls (fun _ => true) (c.host (.inr z) s) 1) ∧ ∀ a s, c.last a s = pure a) ∧
  ∀ [AddCommGroup Y] [NeZero n] may m, let c := subtracts n N K C Y may m
    (∀ k, Law.Calls (fun _ => true) (c.first k) 0) ∧ (∀ z s, c.host (.inl z) s = (·, s) <$> ask (.inl z)) ∧
      (∀ z s, Law.Calls (fun _ => true) (c.host (.inr z) s) n) ∧ ∀ a s, Law.Calls (fun _ => true) (c.last a s) (m * n)
/-- **The claims at numbers:** 2^10 parties, 2^20 inputs, seeds and outputs of 256 bits and hashes of 768 bits. Prediction is
against 2^64 queries of each kind in as many rounds, 2^40 requests and 2^40 guesses, hits against 2^64 classical calls and
moves, and the rest against all programs. -/
def GroupsAt : Prop := ∀ (n N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y],
  n = 2 ^ 10 → N = 2 ^ 20 → Fintype.card K = 2 ^ 256 → Fintype.card C = 2 ^ 768 → Fintype.card Y = 2 ^ 256 →
  let E := rom N K C Y; let ε : ℝ := 1 / 2 ^ 236
  let hides (S : System _ _) :=
      ∀ A : Attacker _ _ _ _, A.Caps Sum.isLeft 1 (2 ^ 64) (2 ^ 64) (2 ^ 64) → Sends Sum.isLeft A.shadow (2 ^ 40) →
    S.chance E (S.predicts (2 ^ 40)) A.shadow ≤ 1 / 2 ^ 50
  hides (users n N K C Y) ∧
  (let T := tag N K C Y; hides (T.system n) ∧ (∀ xs, T.gapAt E xs = 0) ∧ ∀ A, T.wrong E (truth N K C Y) A ≤ ε ∧ T.forks E A ≤ ε ∧
    ∀ W, (∀ c x, mass (unif Y) (W c x) ≤ 1 / 2 ^ 256) → Law.Calls (fun _ => true) (A ()) (2 ^ 64) → T.hits E W A ≤ 1 / 2 ^ 191) ∧
  ∀ [AddCommGroup Y] [NeZero n] may, let T := committee n N K C Y; let ρ := rules n N K C Y may; let S := Threshold.system ρ
    hides S ∧ (∀ A, S.chance E (Threshold.unkeyed ρ fun _ _ => True) A = 0) ∧ (∀ A, S.chance E (Threshold.differs ρ) A = 0) ∧
    (∀ A, S.chance E (Threshold.mutes ρ fun _ _ => True) A = 0) ∧ (∀ A, S.chance E (Threshold.stalls ρ (Threshold.atLeast n ∅)) A ≤ ε) ∧
    (∀ A, S.chance E (Threshold.lies ρ) A ≤ ε) ∧ (∀ A, S.chance E (Threshold.parts ρ) A ≤ ε) ∧
    (∀ A, T.wrong E (sumTruth n N K C Y) A ≤ ε) ∧ ∀ A, T.forks E A ≤ ε
end Vrf.Core.Table
