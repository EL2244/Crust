import Homomorphic.Background.Circuits
import Homomorphic.Security.Assumption
import Homomorphic.Security.Votes

/-! # If the secret is hard to find, a new label is somewhat hard to predict (Lemma 9.1) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset Real Shared

variable {n k Q : ℕ} {η : ℝ} {κ : Type} [Fintype κ]

/-- A uniform secret, together with samples that are indexed by `κ`. -/
def withSamples (k n : ℕ) (η : ℝ) (κ : Type) [Fintype κ] : Law (Str n × (κ → Str n × F2)) :=
  (unif (Str n)).bind fun s => ((sample k η s).iid κ).map fun x => (s, x)

/-- The error of a predictor, which receives samples and one more row `a`, and has to output `⟨a, s⟩`. -/
def predictionError (k : ℕ) (η : ℝ) (P : (κ → Str n × F2) × Str n → F2) : ℝ :=
  (withSamples k n η κ).ex fun ω => (fixedWeight n k).pr fun a => P (ω.2, a) ≠ a ⬝ᵥ ω.1

/-- The circuit that finds the secret. It gives the first samples to the predictor, and lets `Q` more samples vote. -/
def secretOfPredictor (P : (κ → Str n × F2) × Str n → F2) (i : Fin n) (x : κ ⊕ Fin Q → Str n × F2) : Str n :=
  secretOfVotes i (fun t => x (.inr t)) fun j t => P (fun r => x (.inl r), fun q => (x (.inr t)).1 (Equiv.swap i j q))

/-- **Lemma 9.1, the success probability.** -/
theorem exists_position (three : 3 ≤ k) (wide : 5 * k ≤ n) (quiet : η ≤ 1 / 16) (P : (κ → Str n × F2) × Str n → F2) :
    ∃ i, 1 - 4 * predictionError k η P - n * exp (-(Q * (k / n / 40))) ≤
      (unif (Str n)).ex fun s => ((sample k η s).iid (κ ⊕ Fin Q)).pr fun x => Recovers k (secretOfPredictor P i x) s := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  let errorAt (i : Fin n) (ω : Str n × (κ → Str n × F2)) : ℝ := (fixedWeight n k).pr fun a => a i = 1 ∧ P (ω.2, a) ≠ a ⬝ᵥ ω.1
  -- At some position the predictor is no worse than on average.
  obtain ⟨i, -, average⟩ : ∃ i ∈ univ, (withSamples k n η κ).ex (errorAt i) ≤ k / n * predictionError k η P := by
    refine exists_le_of_sum_le ⟨⟨0, by omega⟩, mem_univ _⟩ (le_of_eq ?_)
    rw [← Law.ex_sum]
    simp only [errorAt, sum_pr_row (show k ≤ n by omega), Law.ex_const_mul, sum_const, card_fin, nsmul_eq_mul, predictionError]
    field_simp
  have markov : ((withSamples k n η κ).pr fun ω => k / n / 4 < errorAt i ω) ≤ 4 * predictionError k η P :=
    (Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 (average.trans_eq (by ring)))
  have failure := Law.ex_le_add_pr (withSamples k n η κ) (bad := fun ω => k / n / 4 < errorAt i ω) (by positivity)
    (fun _ => Law.pr_le_one _ _) fun ω good =>
      pr_not_recovers_le (Q := Q) (predict := fun a => P (ω.2, a)) (s := ω.1) wide quiet (not_lt.1 good)
  simp only [Law.pr_not, Law.ex_sub, Law.ex_const] at failure
  refine ⟨i, le_of_le_of_eq (b := (withSamples k n η κ).ex fun ω => ((sample k η ω.1).iid (Fin Q)).pr fun x =>
    Recovers k (secretOfVotes i x fun j t => P (ω.2, (x t).1 ∘ Equiv.swap i j)) ω.1) (by linarith) ?_⟩
  refine Law.ex_congr (unif _) fun s => ?_
  rw [show (sample k η s).iid (κ ⊕ Fin Q) = _ from Law.pi_sumElim _]
  rfl

/-- **Lemma 9.1, the size.** -/
theorem exists_size_secretOfPredictor : ∃ p, PolyBounded p ∧ ∀ (n Q S : ℕ) (κ : Type) [Fintype κ]
    (P : (κ → Str n × F2) × Str n → F2) i, n ≤ S → Q ≤ S → HasCirc P S → HasCirc (secretOfPredictor (Q := Q) P i) (p S) := by
  obtain ⟨p, poly, votes⟩ := exists_circuit_size
    (fun a (x : (Fin a.1 × (Fin a.2 → Str a.1 × F2)) × (Fin a.1 → Fin a.2 → F2)) => secretOfVotes x.1.1 x.1.2 x.2)
    (by unfold secretOfVotes vote; dsimp only; ptime)
  refine ⟨fun S => p S + (0 + S * (S * S)), by fun_prop, fun n Q S κ _ P i hn hQ circ => ?_⟩
  have calls : HasCirc (fun (x : κ ⊕ Fin Q → Str n × F2) j t => P (fun r => x (.inl r), fun q => (x (.inr t)).1 (Equiv.swap i j q)))
      (S * (S * S)) :=
    (HasCirc.pi_const fun j => .pi_const fun t => circ.comp_proj (by fun_prop)).mono (by simp only [Fintype.card_fin]; gcongr)
  have rest : HasCirc (fun x : κ ⊕ Fin Q → Str n × F2 => (i, fun t => x (.inr t))) 0 := IsProj.hasCirc (by fun_prop)
  exact ((votes n Q S hn hQ).comp (rest.prodMk calls) :)

/-- Samples with the label of one of them erased, and that label. -/
def erasedLabel [DecidableEq κ] (k n : ℕ) (η : ℝ) (r : κ) : Law ((κ → Str n × F2) × F2) :=
  ((unif (Str n)).bind fun s => (sample k η s).iid κ).map fun x => (Function.update x r ((x r).1, 0), (x r).2)

/-- The noise does not make a label easier to predict. -/
theorem unpredictable_erasedLabel [DecidableEq κ] {S : ℕ} {α : ℝ} (r : κ)
    (errs : ∀ P : (κ → Str n × F2) × Str n → F2, HasCirc P (S + 1) → α ≤ predictionError k η P) :
    Unpredictable (erasedLabel k n η r) S (1 - α) := by
  intro A circ
  have fixed (e : F2) := errs (fun y => A (Function.update y.1 r (y.2, 0)) + e)
    (HasCirc.op (t := 0) (· + ·) (circ.comp_proj (by fun_prop)) (IsProj.const e).hasCirc)
  refine le_of_eq_of_le ?_ (sub_le_sub_left ((bernoulliBit η).const_le_ex fixed) 1)
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, ← Law.pr_not]
  simp only [predictionError, withSamples, erasedLabel, Law.ex_bind, Law.ex_map, Law.pr_map, Law.pr_bind]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun s => ?_
  rw [Law.ex_comm, Law.pr_pi_update _ r]
  refine Law.ex_congr _ fun x => ?_
  simp only [sample, Law.pr_eq, Law.ex_bind, Law.ex_map, Function.update_self, Function.update_idem, ne_eq,
    (by decide : ∀ x e y : F2, x + e = y ↔ x = y + e)]
  exact Law.ex_comm _ _ _

/-- **Step 1 in the proof of Proposition 9.3.** If the secret is found with probability at most `σ`, then a label is predicted
with error at least `(1 - σ) / 5`. -/
theorem label_unpredictable : ∃ p, PolyBounded p ∧ ∀ {k n q Q S : ℕ} {η σ : ℝ} {κ : Type} [Fintype κ] [DecidableEq κ] (r : κ),
    3 ≤ k → 5 * k ≤ n → η ≤ 1 / 16 → n ≤ S → Q ≤ S → Fintype.card κ + Q ≤ q → n * exp (-(Q * (k / n / 40))) ≤ (1 - σ) / 5 →
    HardToRecover k n q η (p S) σ → Unpredictable (erasedLabel k n η r) S (1 - (1 - σ) / 5) := by
  obtain ⟨p, poly, size⟩ := exists_size_secretOfPredictor
  refine ⟨fun S => p (S + 1), poly.comp (by fun_prop), fun {k n q Q S η σ κ} _ _ r three wide quiet hn hQ enough votes hard =>
    unpredictable_erasedLabel r fun P circ => ?_⟩
  obtain ⟨i, success⟩ := exists_position (Q := Q) three wide quiet P
  have := hard.fewer (by simpa using enough) (size n Q (S + 1) κ P i (by omega) (by omega) circ)
  linarith

end Homomorphic
