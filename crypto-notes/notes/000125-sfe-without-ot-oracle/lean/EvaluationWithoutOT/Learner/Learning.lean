import EvaluationWithoutOT.Learner.Marks
import EvaluationWithoutOT.Attacks.Dialogue
import EvaluationWithoutOT.Sessions.Attackable

/-!
# What the eavesdropper is given, and what she achieves

Throughout, `s` bounds the security parameters that the parties use, and `t` bounds the lengths of words and the number
of moves.
-/

noncomputable section
namespace EvaluationWithoutOT

/-- All the randomness of an execution: the tables, and the initial memories of Alice and Bob. -/
abbrev World (Addr V : Type) := Tables Addr × V × V

variable {Addr Req Ans Obs V Msg : Type} (S : ℕ → Service Addr Req Ans) (A : ℕ → Analysis Addr Req Ans Obs)
  (μ : Law (Tables Addr)) (known : Finset Key) (s : ℕ)

/-- The analyses are sound. Wherever Eve does not know all keys, guessing a public key or the last tags of a word takes
about `Y` tries. -/
structure Learnable (t Y : ℕ) : Prop where
  source : IsSpreadSource S Y μ known
  sound : ∀ κ ≤ s, (A κ).Sound (S κ) t
  unguessable : ∀ k : Key, k.κ ≤ s → k.Valid S → k ∉ known → (A k.κ).Unguessable (S k.κ).sessionLaw Y

/-- The queries that the analyses cover. -/
abbrev analyzed : Set (Query Req) := requests (fun κ => (A κ).allowed) ∩ {q | q.κ ≤ s}

variable {S A s} in
theorem mem_analyzed {q : Query Req} (all : ∀ κ ≤ s, (A κ).allowed = Set.univ) (cheap : q ∈ cheap S s) :
    q ∈ analyzed A s := by
  have small := Query.κ_le_of_cheap cheap
  refine ⟨?_, small⟩
  rintro H shown r rfl
  exact Set.eq_univ_iff_forall.1 (all H.κ small) r

variable (D : Dialogue (Query Req) (Answer Ans) V Msg) (plan : Plan Msg Obs) (i : ℕ)

/-- Eve's record after `i` moves of the real execution. -/
abbrev recordAfter (ω : World Addr V) : Record Msg Obs :=
  record plan (look S known (fun H => (A H.κ).observe) ω.1) (D.run (oracle S ω.1) ω.2 i).messages

/-- There is no collision, and after `i` moves Eve is neither behind the parties, even if they make one more move, nor
ahead of them. The last two matter only for the coin. -/
structure KeepsUp (ω : World Addr V) : Prop where
  free : ∀ κ ≤ s, CollisionFree S ω.1 κ
  notBehind : NotBehind A (recordAfter S A known D plan i ω).marks (D.run (oracle S ω.1) ω.2 (i + 1)).asked
  notAhead : ∀ M, M <:+ (recordAfter S A known D plan i ω).marks →
    NotAhead S A known ω.1 M (D.run (oracle S ω.1) ω.2 i).asked

/-- After `i` moves the two memories are independent given Eve's record, and she keeps up, both with an error `δ`. -/
structure Learns (δ : ℝ) : Prop where
  indep : NearlyIndepGiven δ ((μ.prod D.starts).map fun ω => (recordAfter S A known D plan i ω,
    (D.run (oracle S ω.1) ω.2 i).memory alice, (D.run (oracle S ω.1) ω.2 i).memory bob))
  keepsUp : (μ.prod D.starts).pr (¬KeepsUp S A known s D plan i ·) ≤ δ

end EvaluationWithoutOT
