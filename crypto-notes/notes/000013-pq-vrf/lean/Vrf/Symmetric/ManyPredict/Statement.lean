import Vrf.Symmetric.ManyIdeal.Statement
import Vrf.Symmetric.Predict.Statement
/-! # Prediction with tests and checks, for many owners on an ideal permutation

The game of Predict/Statement.lean for m owners. A check names an owner, an input and a value. No term multiplies the attacker's
queries by m. -/
noncomputable section
namespace Vrf.Symmetric
open Classical Common Vrf.Ascon Qrom Fintype Function
open Vrf.Core hiding Played
namespace Ideal
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K)
namespace Mode
/-- Counted hashes, requests for values and checks of values. -/
def onChecksAny {En A Pk Ck : Type} : M.Call ⊕ Asks En A (Pk ⊕ Ck) → Bool
  | .inl (.inl (.inl z)) => M.counts z | .inr (.output _) | .inr (.peek (.inr _)) => true | _ => false
/-- The share of keys for which a check passes or meets a keyed call, where at most T keys reach one set of outputs from one point,
j values meet those of one point, r μ points meet off the range of inn, and f keys share a target. -/
def checkShare (m n T j r μ f : ℕ) : ℝ :=
  ((j + 2) * T + r * μ) / card M.Key + (m * f + n * Nat.card M.out.ker) * T / card M.Key ^ 2
/-- The chance that one of the first four of these counts is passed. -/
def thickAny (m n T j r μ : ℕ) (W : ℝ) : ℝ :=
  card M.X * (card M.X + m) * card M.Key ^ (2 * (T + 1)) / (card M.X).descFactorial (T + 1) +
    card M.X * n.choose (j + 1) * (card M.Key / card M.X) ^ (j + 1) + m.choose (r + 1) / card M.S ^ r + W ^ (μ + 1) * (card M.Key / card M.X) ^ μ
end Mode
/-- **Prediction,** with g guesses, where a slot makes c calls of the permutation, tests or checks. The last term is the chance that
some input has the point of its owner's seed. -/
def PredictingAny : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) [∀ z, Fintype (V z)] (M : Mode V RG K) ν (E : Env G RG) m μ r t f ε,
  M.Ok ν → M.Apart → Whole E → M.LoadAny μ r t f ε → 1 < card M.Key →
  ∀ (A Pk : Type) [Fintype A] [Nonempty A] (Seen : Pk → Type) [Fintype M.In] (see : Option ((Fin m → M.Key) × A) → (p : Pk) → Seen p),
  let S := probedBy (M.keyed.crowd m) see
  ∀ (B : S.Player (List _)) (c q d h q' d' u n g T j r' μ' : ℕ) (η : ℝ), (∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ η) →
  M.checkShare m (n + 1) T j r' μ' f ≤ η → T < card M.X → Played S.mark Mode.onP c q d h B →
  (∀ pk, Counted S.mark M.onChecksAny 1 q' d' u (B pk)) → (∀ pk, Law.Calls Mode.requests (B pk) n) →
  let W := work q' d' (2 * u + g + m + 2 : ℕ); let η' := max (2 * ε) η + M.thickAny m (n + 1) T j r' μ' W + m * M.fat ν E f
  S.chance (M.world ν E) (S.predicts g) B ≤ (√(M.rare μ (n + 1) W + M.piles m r t + m * M.fat ν E f + η' * (h + g) + 3 * (n + m + 1) * ε) +
    2 * √(η' * (c * q) * d) + √(8 * ε * (c * q) * (n + 2))) ^ 2 + m * card M.In / card M.X
end Ideal
namespace AsconVrf
open Keys (Key)
/-- Hashes to points, requests for values and checks of values. -/
def onChecksAny {Z In En A Pk Ck : Type} : Calls In Z ⊕ Asks En A (Pk ⊕ Ck) → Bool
  | .inl (.inl (.inl (.inl (.point _)))) | .inl (.inl (.inl (.inr _))) | .inr (.output _) | .inr (.peek (.inr _)) => true | _ => false
/-- **The figure for the Ascon mode.** Each test passes for a share 2^-128 at most. W bounds the work on P, tests and checks,
with requests as rounds and guesses as calls, and the work on hashes. -/
def PredictingAny128 : Prop := EachWorld fun X In e E => ∀ m (A Pk : Type) [Fintype A] [Nonempty A] (Seen : Pk → Type) [Fintype In]
  (see : Option ((Fin m → Key) × A) → (p : Pk) → Seen p), let S := Ideal.probedBy ((keyedOn X In e).crowd m) see
  ∀ (B : S.Player (List _)) (c q d h q' d' u n g : ℕ) (W : ℝ), (∀ p, mass (unif _) {s | see (some s) p ≠ see none p} ≤ 1 / 2 ^ 128) →
  Played S.mark onP c q d h B → (∀ pk, Counted S.mark onChecksAny 1 q' d' u (B pk)) → (∀ pk, Law.Calls requests (B pk) n) → n + m < 2 ^ 64 →
  work (c * q) (max d (n + 2)) (h + g) ≤ W → work q' d' (2 * u + g + m + 2 : ℕ) ≤ W → W ≤ 2 ^ 128 → fat X In e E ≤ 1 / 2 ^ 234 →
  S.chance (idealWorld X In E) (S.predicts g) B ≤ (√(8.2 * W / 2 ^ 128) + √((W / 2 ^ 138) ^ 4 + 1 / 2 ^ 61)) ^ 2 + m * card In / 2 ^ 320
end AsconVrf
end Vrf.Symmetric
