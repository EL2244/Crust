import BlockCiphers.Standard.Translation.Learning
import Mod2Mod3.Prediction.OneBit
import Shared.Probability.Duality.Minimax

/-! # The hard key

The assumption gives, for each probabilistic circuit, a key on which it errs. By the minimax theorem the quantifiers can be
exchanged: one random key makes every circuit err. -/

namespace Mod2Mod3
open Complexity Cryptography BlockCiphers.Standard

variable {K Ω X Y Coins : Type} [Finite Ω] [Nonempty Ω] [Finite Coins] [Nonempty Coins] {F : K → X → Y} {Z : ℕ} {δ : ℝ}

theorem predictionError_eq_error (A : Learner X Y Z) (f : X → Y) (input : Coins → X) :
    predictionError A f (law input) = error A f input := predictionError_law A f input

variable [Bits X] [Bits Y] [Finite X]

/-- If a function is mildly unpredictable for some random key, then it cannot be predicted for every key. -/
theorem MildlyUnpredictable.not_predictable [Nonempty X] {key : Ω → K} {δ' : ℝ}
    (h : MildlyUnpredictable (fun ω => F (key ω)) uniformInputs Z δ) (lt : δ' < δ) :
    ¬Predictable F {unif X} Z δ' := fun ⟨r, A, small, good⟩ =>
  lt.not_ge <| calc
    δ ≤ (unif (Fin (r + 1))).ex fun j => (unif Ω).ex fun ω => error (A j) (F (key ω)) id :=
      Law.const_le_ex _ fun j => h (Fin Z) (Fintype.card_fin Z).le (A j) (small j)
    _ = (unif Ω).ex fun ω => (unif (Fin (r + 1))).ex fun j => predictionError (A j) (F (key ω)) (law id) := by
      simp only [predictionError_eq_error, Law.ex_comm (unif Ω)]
    _ ≤ δ' := Law.ex_le_const _ fun ω => good _ _ ⟨⟨key ω, rfl⟩, rfl⟩

variable [Finite K] [Nonempty K] [Finite Y] [Nonempty Y]

/-- The minimax theorem, for the game in which one player picks a key and the other a predictor. -/
theorem exists_hard_mixture {input : K → Coins → X}
    (hard : ∀ (r : ℕ) (A : Fin (r + 1) → Learner X Y Z), (∀ j, HasCirc (A j) Z) →
      ∃ k, δ ≤ (unif (Fin (r + 1))).ex fun j => error (A j) (F k) (input k)) :
    ∃ (M : ℕ) (key : Fin (M + 1) → K), MildlyUnpredictable (fun ω => F (key ω)) (fun ω => input (key ω)) Z δ := by
  let Predictor := {A : Learner X Y Z // HasCirc A Z}
  have : Nonempty Predictor := ⟨⟨fun _ => Classical.arbitrary Y, (IsProj.const _).hasCirc⟩⟩
  have rational (E : (Fin Z → Coins) × Coins → Prop) : ∃ r : ℚ, -(unif _).pr E = r :=
    ⟨-(Nat.card {c // E c} / Nat.card ((Fin Z → Coins) × Coins)), by rw [pr_unif']; push_cast; rfl⟩
  obtain ⟨v, M, r, key, A, everyPredictor, everyKey⟩ :=
    minimax_rational (fun k (A : Predictor) => -error A.1 (F k) (input k)) fun _ _ => rational _
  simp only [ex_law, Law.ex_neg] at everyPredictor everyKey
  obtain ⟨k, errs⟩ := hard r (fun j => A j) fun j => (A j).2
  refine ⟨M, key, by_contra fun easy => ?_⟩
  obtain ⟨B, small, good⟩ := exists_predictor easy
  linarith [everyPredictor ⟨B, small⟩, everyKey k]

/-- **The hard key.** A function that cannot be predicted for every key is mildly unpredictable for some random key. -/
theorem exists_hard_key [Nonempty X] (hard : ¬Predictable F {unif X} Z δ) :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (key : Ω → K), MildlyUnpredictable (fun ω => F (key ω)) uniformInputs Z δ := by
  obtain ⟨M, key⟩ := exists_hard_mixture (F := F) (input := uniformInputs) (Z := Z) (δ := δ) fun r A small => by
    contrapose! hard
    refine ⟨r, A, small, ?_⟩
    rintro _ _ ⟨⟨k, rfl⟩, rfl⟩
    exact (Law.ex_congr _ fun j => predictionError_eq_error (A j) (F k) id).trans_le (hard k).le
  exact ⟨Fin (M + 1), inferInstance, inferInstance, key⟩

/-- The same for pairs of a key and a distribution of inputs. Rounding the distributions costs half of the error. -/
theorem exists_hard_pair [Nonempty X] {𝒟 : Set (Law X)} (pos : 0 < δ) (hard : ¬Predictable F 𝒟 Z δ) :
    ∃ (Ω Coins : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Finite Coins) (_ : Nonempty Coins) (key : Ω → K)
      (input : Ω → Coins → X), MildlyUnpredictable (fun ω => F (key ω)) input Z (δ / 2) := by
  have := Fintype.ofFinite X
  obtain ⟨N, fine⟩ := exists_nat_ge ((Z + 1) * Fintype.card X / (δ / 2))
  rw [div_le_iff₀ (by positivity)] at fine
  obtain ⟨M, pair, hard⟩ := exists_hard_mixture (F := fun p : K × (Fin (N + 1) → X) => F p.1) (input := Prod.snd) (Z := Z)
      (δ := δ / 2) fun r A small => by
    contrapose! hard
    refine ⟨r, A, small, ?_⟩
    rintro _ D ⟨⟨k, rfl⟩, -⟩
    obtain ⟨x, -, close⟩ := D.exists_law_close (Fin (N + 1))
    have near (j) : predictionError (A j) (F k) D ≤ error (A j) (F k) x + δ / 2 := by
      refine (predictionError_le_of_close close.symm _ _).trans (add_le_add (predictionError_eq_error ..).le ?_)
      rw [Fintype.card_fin, ← mul_div_assoc, div_le_iff₀ (by positivity), Nat.cast_succ]
      grw [D.support.card_le_univ]
      linarith
    refine (Law.ex_mono _ near).trans ?_
    rw [Law.ex_add, Law.ex_const]
    linarith [hard (k, x)]
  exact ⟨Fin (M + 1), Fin (N + 1), inferInstance, inferInstance, inferInstance, inferInstance, _, _, hard⟩

end Mod2Mod3
