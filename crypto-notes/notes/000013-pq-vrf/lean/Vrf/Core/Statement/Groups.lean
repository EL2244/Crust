import Vrf.Core.Statement.Table
import Vrf.Core.Statement.Reductions
/-! # A tag and a committee that meet their games on gaps, uniqueness and prediction at once

Both are made of the table of hashed seeds (`Table`), and prediction against them reduces to prediction against its users.
`Statement/RealGroups.lean` has δ, and a committee in which fewer than all members vote. -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Quantum
variable (n N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]

/-- `n` users, who may be corrupted. -/
abbrev users := (vrf N K C Y).system ((vrf N K C Y).lasting n true)
/-- The bound on `m` guesses against `n` users: `n` times the bound for one user, at `c` classical calls. -/
def guessBound (m q d c : ℕ) : ℝ := n * (2 * √(work q d c / Fintype.card K) + m / Fintype.card Y)
/-- **Prediction against many users,** by a quantum attacker with `M` requests. The reduction to one
user makes the other keys and outputs. -/
def Many : Prop := ∀ m q d h M (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow M →
  (users n N K C Y).chance (rom N K C Y) ((users n N K C Y).predicts m) A.shadow ≤ guessBound n K Y m q d (n * N + M + h)

/-! ## The tag -/
/-- Public proofs as tags: request and reply are empty, the verifier keeps the public key, and a link never closes. -/
@[reducible] def tag : Tag (Point N K C) (Answer N K C Y) :=
  { PK := Fin N → C, SK := Fin N → K, In := Fin N, Out := Y, Proof := K, Aux := Unit, Leak := Unit, Told := Unit, Req := Unit,
    Rep := Unit, Wait := Fin N → C, VK := Fin N → C, Link := Unit, keygen := (vrf N K C Y).keygen, eval := (vrf N K C Y).eval,
    request := fun k => pure ((), k), reply := fun s _ => pure ((some ((), ()), ()), s), check := fun k _ => pure (some k, ()),
    prove := fun s _ x _ => pure ((some (s x), ()), s, ()),
    verify := fun k x p => (fun y => ((y, ()), some k)) <$> (vrf N K C Y).verify k x p }
/-- **A player against owners as one against users.** It keeps the links, and passes on outputs and proofs on open links. -/
def links (α : Type) : Code (Fin n → Fin N → C) (Two (Answer N K C Y) ((tag N K C Y).system n).Reply) α
    (Fin n → Fin N → C) (Two (Answer N K C Y) (users n N K C Y).Reply) α :=
  let ask := call (R := Two (Answer N K C Y) (users n N K C Y).Reply)
  ⟨Fin n → List Unit, fun k => pure (k, fun _ => []), fun
    | .inl x, s => (·, s) <$> ask (.inl x)
    | .inr (.output e), s => (·, s) <$> ask (.inr (.output e))
    | .inr (.act (.reply i _)), s => pure ((some (), ()), Function.update s i (s i ++ [()]))
    | .inr (.act (.prove i j x a)), s => (s i)[j]?.elim (pure (none, s)) fun _ => (some ·, s) <$> ask (.inr (.act (.prove i x a)))
    | .inr (.peek p), _ => p.elim, fun a _ => pure a⟩
/-- **No gaps, uniqueness against all programs, rare sets against `q` classical calls and moves, and
prediction against quantum attackers.** -/
def Tags : Prop := let T := tag N K C Y; let E := rom N K C Y; let S := T.system n
  (∀ xs, T.gapAt E xs = 0) ∧ (∀ A, T.wrong E (truth N K C Y) A ≤ clash N K C) ∧ (∀ A, T.forks E A ≤ clash N K C) ∧
  (∀ (q : ℕ) W ε A, 0 ≤ ε → (∀ c x, mass (unif Y) (W c x) ≤ ε) → Law.Calls (fun _ => true) (A ()) q → T.hits E W A ≤ 2 * q * ε) ∧
  (∀ m A, S.chance E (S.predicts m) A ≤ (users n N K C Y).chance E ((users n N K C Y).predicts m) ((links n N K C Y _).run A)) ∧
  ∀ m q d h M (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow M →
    S.chance E (S.predicts m) A.shadow ≤ guessBound n K Y m q d (n * N + M + h)

/-! ## The committee -/
variable [AddCommGroup Y] {n Y} in
/-- The sum of the parts, if none is missing. -/
def total (v : Fin n → Option Y) : Option Y := if ∀ i, (v i).isSome then some (∑ i, (v i).getD 0) else none
variable [AddCommGroup Y]
/-- All `n` members must vote. The key lists the members' keys, a vote is a member's proof, and the output is the sum of their outputs. -/
@[reducible] def committee : Threshold (Point N K C) (Answer N K C Y) n :=
  { PK := Fin n → Fin N → C, In := Fin N, Out := Y, Proof := Fin n → K, Pub := Fin n → Fin N → C,
    St := (Fin n → Fin N → C) × (Fin N → K), World := Fin n → Fin N → C, Vote := K, Msg := Unit, Leak := Unit,
    verify := fun k x p => total <$> each n fun i => (vrf N K C Y).verify (k i) x (p i),
    setup := (fun k => (fun i => (fun j => (k j).1, (k i).2), fun j => (k j).1)) <$> each n fun _ => (vrf N K C Y).keygen,
    board := id, step := fun _ s w _ => pure ((), s, w), use := fun _ w _ => pure ((), w), key := fun s => some s.1,
    vote := fun s w x => pure ((some (s.2 x), ()), s, w), valid := fun _ k i x v => Option.isSome <$> (vrf N K C Y).verify (k i) x v,
    combine := fun _ _ _ v => pure (if h : ∀ i, (v i).isSome then some fun i => (v i).get (h i) else none) }
/-- An input is open once each member is corrupt or voted on it. `may` is any rule of corruption. -/
@[reducible] def rules (may : List (committee n N K C Y).Act → Fin n → Prop) : (committee n N K C Y).Rules :=
  ⟨fun s k x => total <$> each n fun i => (vrf N K C Y).eval (k i) (s.st i).2 x, Threshold.atLeast n, fun _ _ => False, may⟩
/-- The true output under any key: the sum of the true outputs under its parts. -/
def sumTruth : (committee n N K C Y).Truth := ⟨fun k x => total <$> each n fun i => (truth N K C Y).at' (k i) x,
  fun k x => Hop.noDraw_map _ (Hop.noDraw_each fun i => (truth N K C Y).plain (k i) x)⟩
variable [NeZero n] (may : List (committee n N K C Y).Act → Fin n → Prop)
/-- A member that is not corrupt and did not vote on `x`, if there is one. -/
def silent (l : List (committee n N K C Y).Act) (x : Fin N) : Fin n := epsilon fun j => .corrupt j ∉ l ∧ .vote j x ∉ l
/-- **A predictor against the committee as one against its members as users.** It keeps the key and the acts. For each of the first `m`
guesses it asks for the outputs of all members but a silent one, and subtracts them. -/
def subtracts (m : ℕ) : Code (Fin n → Fin N → C) (Two (Answer N K C Y) (Threshold.system (rules n N K C Y may)).Reply)
    (List (((Fin n → Fin N → C) × Fin N) × Y)) (Fin n → Fin N → C) (Two (Answer N K C Y) (users n N K C Y).Reply)
    (List ((Fin n × Fin N) × Y)) :=
  let ask := call (R := Two (Answer N K C Y) (users n N K C Y).Reply)
  ⟨(Fin n → Fin N → C) × List (committee n N K C Y).Act, fun k => pure (k, k, []), fun
    | .inl x, s => (·, s) <$> ask (.inl x)
    | .inr (.output e), s => if e.1 = s.1 ∧ ∃ i, .corrupt i ∉ s.2 then
        (total ·, s) <$> each n fun i => ask (.inr (.output (i, e.2))) else pure (none, s)
    | .inr (.act (.send i u)), s => pure ((), s.1, .send i u :: s.2)
    | .inr (.act (.use u)), s => pure ((), s.1, .use u :: s.2)
    | .inr (.act (.vote i x)), s => (·, s.1, .vote i x :: s.2) <$> ask (.inr (.act (.prove i x ())))
    | .inr (.act (.corrupt i)), s => if may s.2 i then
        (fun r => (r.map (s.1, ·), s.1, .corrupt i :: s.2)) <$> ask (.inr (.act (.corrupt i))) else pure (none, s)
    | .inr (.peek p), _ => p.elim,
   fun l s => (l.take m).foldr (fun g w => do
     let j := silent n N K C Y s.2 g.1.2
     let v ← each n fun i => if i = j then pure none else ask (.inr (.output (i, g.1.2)))
     (((j, g.1.2), g.2 - ∑ i, (v i).getD 0) :: ·) <$> w) (pure [])⟩
/-- **Keys and votes never fail, outputs are unique against all programs,** beside honest members and under any key. -/
def Sound : Prop := let T := committee n N K C Y; let E := rom N K C Y; let ρ := rules n N K C Y may; let S := Threshold.system ρ
  let ε := clash N K C
  (∀ due A, S.chance E (Threshold.unkeyed ρ due) A = 0) ∧ (∀ A, S.chance E (Threshold.differs ρ) A = 0) ∧
  (∀ due A, S.chance E (Threshold.mutes ρ due) A = 0) ∧ (∀ A, S.chance E (Threshold.stalls ρ (· = .univ)) A ≤ ε) ∧
  (∀ A, S.chance E (Threshold.lies ρ) A ≤ ε) ∧ (∀ A, S.chance E (Threshold.parts ρ) A ≤ ε) ∧
  (∀ A, T.wrong E (sumTruth n N K C Y) A ≤ ε) ∧ ∀ A, T.forks E A ≤ ε
/-- **Prediction,** by a quantum attacker with `M` requests. -/
def Hidden : Prop := let E := rom N K C Y; let S := Threshold.system (rules n N K C Y may)
  (∀ m A, S.chance E (S.predicts m) A ≤ (users n N K C Y).chance E ((users n N K C Y).predicts m) ((subtracts n N K C Y may m).run A)) ∧
  ∀ m q d h M (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft A.shadow M →
    S.chance E (S.predicts m) A.shadow ≤ guessBound n K Y m q d (n * N + n * M + m * n + h)
/-- At 2^10 parties, 2^20 inputs, seeds and outputs of 256 bits and hashes of 768 bits, the bounds are small at 2^40 requests, 2^40
guesses and 2^64 queries of each kind in as many rounds. The count of calls is the committee's, which is the largest. -/
def GroupSizes : Prop := guessBound (2 ^ 10) (Fin (2 ^ 256)) (Fin (2 ^ 256)) (2 ^ 40) (2 ^ 64) (2 ^ 64)
    (2 ^ 10 * 2 ^ 20 + 2 ^ 10 * 2 ^ 40 + 2 ^ 40 * 2 ^ 10 + 2 ^ 64) ≤ 1 / 2 ^ 50 ∧
  clash (2 ^ 20) (Fin (2 ^ 256)) (Fin (2 ^ 768)) = 1 / 2 ^ 236 ∧ 2 * ((2 ^ 64 : ℕ) : ℝ) * (1 / Fintype.card (Fin (2 ^ 256))) = 1 / 2 ^ 191
/-- Controls: with one seed, one call predicts an output of the tag, and `n` calls predict an output of the committee. -/
def GroupNeeds : Prop := ∀ (x : Fin N), let E := rom N Unit C Y
  (let S := (tag N Unit C Y).system n
   S.chance E (S.predicts 1) (fun c => (fun y => [((0, x), y)]) <$> left (right (call ((c 0, x), ())))) = 1) ∧
  ∀ may, let S := Threshold.system (rules n N Unit C Y may)
    S.chance E (S.predicts 1) (fun c => (fun v => [((c, x), ∑ i, v i)]) <$> each n fun i => left (right (call ((c i, x), ())))) = 1
def GroupClaim : Prop := (∀ (n N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y],
  Many n N K C Y ∧ Tags n N K C Y ∧ ∀ [AddCommGroup Y] [NeZero n],
    (∀ may, Sound n N K C Y may ∧ Hidden n N K C Y may) ∧ GroupNeeds n N C Y) ∧ GroupSizes
end Vrf.Core.Table
