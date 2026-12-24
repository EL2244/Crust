import WalkingOut.Definitions.Conversation

/-!
# Walks on other staircases (Sections 9.1 and 9.2)

The group `G` acts on the right, as in the paper. In Mathlib this is an action of `Gᵐᵒᵖ`, and `xg` is written `x <• g`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography
open scoped RightActions

/-- Bob's plans on a staircase of `L` steps. He takes the last step in private, so he relays only at the others. -/
abbrev StairPlan (L : ℕ) : Type := Plan (stopsAndRelays (L - 1))

/-- The number `Λ = 4L - 3` of these plans. -/
def totalWeight (L : ℕ) : ℕ := 4 * L - 3

/-- The number of runs, `N = 8 λ Λ²`. -/
def stairRuns (L lam : ℕ) : ℕ := 8 * lam * totalWeight L ^ 2

/-! ## Runs in general -/

/-- Any run with the strategies Stop, Relay and Read. It is given by the distribution of the transcript for each
strategy and each value `a` of Alice's bit. -/
structure Behavior (V : Type) where
  /-- `Stop_j^a`. -/
  stop : ℕ → Bool → Law V
  /-- `Relay_j^a`. -/
  relay : ℕ → Bool → Law V
  /-- The transcript of Read, together with its guess. -/
  read : Bool → Law (V × Bool)

/-- One run, with a uniform bit for Alice and a uniform plan for Bob. Stop guesses 1 and Relay guesses 0. -/
def Behavior.run {V : Type} (B : Behavior V) (L : ℕ) : Law (Outcome V) :=
  (unif Bool).bind fun a => (unif (StairPlan L)).bind fun plan =>
    match plan.strategy with
    | .stop j => (B.stop j a).map fun τ => ⟨τ, a, true⟩
    | .relay j => (B.relay j a).map fun τ => ⟨τ, a, false⟩
    | _ => (B.read a).map fun (τ, s) => ⟨τ, a, s⟩

/-! ## Staircases -/

/-- The data of a staircase with `D` moves and `L` steps (Definition 9.1). -/
structure Staircase (G X : Type) [Group G] (D L : ℕ) where
  /-- The public point. -/
  x : X
  /-- The subgroup of masks. -/
  H : Subgroup G
  /-- The moves `m_u`. -/
  move : Fin D → G
  /-- The test for the bottom. -/
  Z : X → Bool
  /-- The rule for the index `u_j`, from `g₀` and the earlier masks `[f_0, ..., f_(j-1)]`. -/
  index : G → List G → Fin D
  /-- The rule for the correction `w_j`, from the same. -/
  correction : G → List G → G

namespace Staircase
variable {G X : Type} [Group G] {D L : ℕ} (W : Staircase G X D L)

/-- The masks `[f_0, ..., f_(j-1)]`. -/
def earlier (f : Fin L → W.H) (j : ℕ) : List G := (List.ofFn fun i => (f i : G)).take j

/-- The route from `g₀` with the masks `f`: `g_(j+1) = g_j m_(u_j) f_j w_j`. -/
def route (g₀ : G) (f : Fin L → W.H) : (j : ℕ) → j ≤ L → G
  | 0, _ => g₀
  | j + 1, h => route g₀ f j (Nat.le_of_lt h) * W.move (W.index g₀ (W.earlier f j)) * f ⟨j, h⟩ *
      W.correction g₀ (W.earlier f j)

/-- For each answer, Alice has a mask, which she uses if `a = 1`, and a group element that gives a fresh point. -/
abbrev AliceCoins : Type := Fin L → Fin D → W.H × G

/-- Bob has a plan, the start `g₀` and the masks `f_j` of his route, and a fresh point for each round. -/
abbrev BobCoins : Type := StairPlan L × G × (Fin L → W.H) × (Fin L → G)

variable [MulAction Gᵐᵒᵖ X]

/-- One run. Bob sends the points of his route, or fresh points. To relay, he takes Alice's answer to the correct move
and applies his own mask and correction to it. To read, he applies the last correction and then the test. -/
def conversation : Conversation L W.AliceCoins W.BobCoins Unit X (Fin D → X) where
  opening _ := ()
  request j := fun ((plan, g₀, f, fresh), answers) =>
    let past := W.earlier f (before j)
    let relayed := answers.elim W.x fun e => e (W.index g₀ past) <• (f (before j) * W.correction g₀ past)
    plan.strategy.sends j (W.x <• W.route g₀ f j j.isLt.le) relayed (W.x <• fresh j)
  answer j := fun ((a, coins), _, y) u =>
    let (h, fresh) := coins j u
    if a then y <• (W.move u * h) else W.x <• fresh
  guess := fun ((plan, g₀, f, _), answers) =>
    let past := W.earlier f (L - 1)
    plan.strategy.guess (answers.any fun e => W.Z (e (W.index g₀ past) <• W.correction g₀ past))

variable [Finite G]

/-- **The walk on the staircase.** -/
def walk (lam : ℕ) : Law (Outcome (Fin (stairRuns L lam) → Transcript L Unit X (Fin D → X) × Bool)) :=
  majorityVote W.conversation.run (stairRuns L lam)

/-- The fraction `δ` of the orbit of `x` that the test accepts. -/
def δ : ℝ := (unif G).pr fun g => W.Z (W.x <• g)

/-- The conditions of Definition 9.1: the test accepts at most half of the orbit, and the end of every route. -/
structure Valid : Prop where
  rare : W.δ ≤ 1 / 2
  reachesBottom : ∀ g₀ f, W.Z (W.x <• W.route g₀ f L le_rfl)

/-- The staircase is `(S, ε)`-hiding: `(xg, xgh) ≈ (xg, xr)`, for uniform `g, r ∈ G` and `h ∈ H`. -/
def Hiding [Bits X] (S : ℕ) (ε : ℝ) : Prop :=
  (law fun ((g, h) : G × W.H) => (W.x <• g, W.x <• (g * h))) ≈[S, ε] law fun ((g, r) : G × G) => (W.x <• g, W.x <• r)

end Staircase

end WalkingOut
