import OwnKey.CounterMode.Samples
import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Concentration.Hoeffding

/-! # From predicted bits to the whole key

Run a predictor R times, with fresh coins and fresh samples, and take the majority at each position. This is Step 3 of
Lemma 8.2. -/

noncomputable section
namespace OwnKey.SampleAdversary
open Complexity Cryptography

variable {m n R S : ℕ} {δ : ℝ} {ι : Type}

/-- Each of R adversaries gets its own samples, and they vote on each bit of the key. -/
def vote (A : Fin R → SampleAdversary m n ι) : SampleAdversary m n (Fin R × ι) where
  type t := (A t.1).type t.2
  guess samples i j := majority fun run => (A run).guess (fun t => samples (run, t)) i j

variable [Fintype ι]

theorem hasCirc_vote {A : Fin R → SampleAdversary m n ι} (small : ∀ run, HasCirc (A run).guess S) :
    HasCirc (vote A).guess (m * n * (R * S + (R + 2) ^ 3)) := by
  simpa [mul_assoc] using HasCirc.pi_const (f := (vote A).guess) fun i => .pi_const fun j =>
    hasCirc_majority_of (fun run => ((IsProj.apply j).comp (IsProj.apply i)).comp_circ <|
      (small run).comp_proj (f := fun (samples : Fin R × ι → Str n × Str n) t => samples (run, t)) (by fun_prop))
      (Fintype.card_fin R).le

variable (E : Key m n → Str n → Str n) (k : Key m n) (predictor : Law (SampleAdversary m n ι))

/-- The R guesses are independent. -/
theorem output_vote : ((predictor.iid (Fin R)).map vote).bind (·.output E k) =
    ((predictor.bind (·.output E k)).iid (Fin R)).map fun guess i j => majority fun run => guess run i j := by
  simp only [Law.iid]
  rw [Law.pi_bind, Law.map_bind, Law.bind_map]
  refine Law.bind_congr _ fun A => ?_
  simp only [output]
  rw [Law.pi_map, Law.pi_uncurry]
  rfl

/-- By Hoeffding's inequality, an advantage δ on each bit gives the whole key. -/
theorem vote_finds_key (nonneg : 0 ≤ δ)
    (predicts : ∀ i j, 1 / 2 + δ ≤ (predictor.bind (·.output E k)).pr fun guess => guess i j = k i j) :
    1 - m * n * Real.exp (-(2 * R * δ ^ 2)) ≤ (((predictor.iid (Fin R)).map vote).bind (·.output E k)).pr (· = k) := by
  rw [output_vote, Law.pr_map, sub_le_comm, ← Law.pr_not]
  generalize predictor.bind (·.output E k) = guesses at predicts
  calc _ ≤ (guesses.iid (Fin R)).pr fun guess =>
          ∃ q : Fin m × Fin n, (majority fun run => guess run q.1 q.2) ≠ k q.1 q.2 :=
        Law.pr_mono _ fun guess wrong => by simpa [funext_iff] using wrong
    _ ≤ Fintype.card (Fin m × Fin n) * Real.exp (-(2 * Fintype.card (Fin R) * δ ^ 2)) :=
        Law.pr_exists_le_card_mul_const _ fun q => (Law.pr_mono _ fun _ => two_mul_card_le_of_majority_ne).trans <|
          Law.hoeffding_majority (fun _ => guesses) (fun _ guess => guess q.1 q.2 = k q.1 q.2)
            (fun _ => predicts q.1 q.2) nonneg
    _ = _ := by simp

end OwnKey.SampleAdversary
