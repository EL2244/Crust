import OneInstance.Gates.Trial
import OneInstance.Gates.Vote
import OneInstance.Solver.Candidates

/-!
# The solver is a small circuit (Step 5 of the proof)

The solver first multiplies its instance by `V`, which takes at most `2G` gates. After that, each run of the test comes with
the work of adding the padding, disguising the system, eliminating and counting, which takes at most `G` gates.
-/

noncomputable section
namespace OneInstance
open Complexity Cryptography Cryptography.Noise Matrix

namespace Layout
variable {P : Parameters} (K : Layout P)

/-- The solver uses at most `G` gates for each trial, and `2G` at the start. -/
def Cheap : Prop := ∀ R₁ R₂, 0 < R₁ → 0 < R₂ → K.trials R₁ R₂ ≤ P.Wmax →
  BlackBox (K.solver R₁ R₂) (K.trials R₁ R₂) ((K.trials R₁ R₂ + 2) * P.G)

/-- The solver's gates for each run of the test, if its counters have `b` digits. -/
def runGates (b : ℕ) : ℕ :=
  trialGates P.n (P.n + P.ℓA) K.spare + P.r₀ * (K.pad * 2 ^ 11) + voteGates b ((K.pad + 1) * 13)

/-- Multiplying both sides of the instance by `V`. -/
theorem hasCirc_scramble (V : Matrix (Fin P.r₀) (Fin P.r₀) Zq) :
    HasCirc (fun x : System Zq (Fin P.r₀) (Fin P.n₀) => (V * x.1, V *ᵥ x.2)) (P.r₀ * (P.n₀ + 1) * (P.r₀ * 2 ^ 11)) := by
  have row (i : Fin P.r₀) {v : System Zq (Fin P.r₀) (Fin P.n₀) → Fin P.r₀ → Zq} (wires : IsProj v) :
      HasCirc (fun x => V i ⬝ᵥ v x) (Fintype.card (Fin P.r₀) * 2 ^ 11) :=
    (hasCirc_add_dotProduct.comp_proj ((IsProj.const 0).prodMk ((IsProj.const (V i)).prodMk wires))).congr
      fun x => (zero_add _).symm
  simpa only [Fintype.card_fin] using hasCirc_system (f := fun x : System Zq (Fin P.r₀) (Fin P.n₀) => (V * x.1, V *ᵥ x.2))
    (fun i k => row i (.pi fun r => isProj_entry IsProj.id.fst r k)) fun i => row i IsProj.id.snd

/-- Once the instance has been multiplied by `V`, the system for a padding `f` needs only `H' f`. -/
theorem exists_hasCirc_system (V : Matrix (Fin P.r₀) (Fin P.r₀) Zq) (H' : Matrix (Fin P.r₀) (Fin K.pad) Zq) :
    ∃ padded : System Zq (Fin P.r₀) (Fin P.n₀) × (Fin K.pad → Zq) → _,
      (∀ x f, K.system V H' x f = padded ((V * x.1, V *ᵥ x.2), f)) ∧ HasCirc padded (P.r₀ * (K.pad * 2 ^ 11)) := by
  have matrix : IsProj fun A : Matrix (Fin P.r₀) (Fin P.n₀) Zq => fromCols (fromCols A V) H' := isProj_matrix <| by
    rintro i ((k | k) | k)
    exacts [isProj_entry .id i k, .const (V i k), .const (H' i k)]
  have vector : HasCirc (fun p : System Zq (Fin P.r₀) (Fin P.n₀) × (Fin K.pad → Zq) => p.1.2 + H' *ᵥ p.2) _ :=
    .pi_const fun i => hasCirc_add_dotProduct.comp_proj
      (f := fun p : System Zq (Fin P.r₀) (Fin P.n₀) × (Fin K.pad → Zq) => (p.1.2 i, H' i, p.2)) (by fun_prop)
  have reorder : IsProj fun (y : Fin P.r₀ → Zq) i => y (K.rows i) := by fun_prop
  have both := (((matrix.comp IsProj.id.fst.fst).submatrix K.rows K.columns).hasCirc (s := 0)).prodMk
    (reorder.comp_circ vector)
  rw [zero_add, Fintype.card_fin, Fintype.card_fin] at both
  exact ⟨_, by exact fun _ _ => rfl, both⟩

/-- The solver runs the test once in each trial. -/
theorem blackBox_solver {R₁ R₂ b : ℕ} (positive₁ : 0 < R₁) (positive₂ : 0 < R₂) (fits₁ : R₁ < 2 ^ b) (fits₂ : R₂ < 2 ^ b) :
    BlackBox (K.solver R₁ R₂) (K.trials R₁ R₂) (K.trials R₁ R₂ * K.runGates b + P.r₀ * (P.n₀ + 1) * (P.r₀ * 2 ^ 11)) := by
  refine .draw _ fun V => .draw _ fun H' => ?_
  obtain ⟨padded, same, circuit⟩ := K.exists_hasCirc_system V H'
  -- The first stage votes on the padding.
  have first := blackBox_vote (trial := fun (D : P.Test) z f => mixed (run D) (padded (z, f)))
    K.card_paddings_le positive₁ fits₁ fun f => blackBox_paddingTrial.comp (circuit.comp_proj (IsProj.id.prodMk (.const f)))
  -- The second stage votes on each entry of the secret.
  have second := BlackBox.pi fun j : Fin P.n₀ =>
    blackBox_vote (trial := fun (D : P.Test) p g => mixed (guessed (K.column j) g (run D)) (padded p))
      (card_guesses_le P.η) positive₂ fits₂ fun g => (blackBox_guessTrial (K.column j) g).comp circuit
  have stages := first.bind (G := fun (D : P.Test) z f => Law.pi fun j =>
    vote R₂ (guesses P.η) fun g => mixed (guessed (K.column j) g (run D)) (padded (z, f))) second
  refine ((stages.comp (hasCirc_scramble V)).congr fun D x => by simp only [same]).mono ?_ (Nat.add_le_add_right ?_ _)
  · exact le_of_eq (by rw [Fintype.card_fin, trials]; ring)
  · simp only [Fintype.card_fin, len_fun, len_Zq]
    calc _ ≤ K.nP * R₁ * K.runGates b + P.n₀ * ((2 * P.η + 1) * R₂ * K.runGates b) := by
          unfold runGates voteGates
          gcongr <;> omega
      _ = _ := by rw [trials]; ring

/-- Counters of 600 digits are long enough, so it remains to compare two numbers with `G`. -/
theorem cheap_of_sizes (sizes : 0 < P.n₀ ∧ P.Wmax < 2 ^ 600 ∧ K.runGates 600 ≤ P.G ∧
    P.r₀ * (P.n₀ + 1) * (P.r₀ * 2 ^ 11) ≤ 2 * P.G) : K.Cheap := by
  generalize 600 = b at sizes
  obtain ⟨unknowns, counters, eachRun, start⟩ := sizes
  intro R₁ R₂ positive₁ positive₂ few
  have le₁ : R₁ ≤ K.nP * R₁ := Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left _ _))
  have le₂ : R₂ ≤ (2 * P.η + 1) * P.n₀ * R₂ := Nat.le_mul_of_pos_left _ (by positivity)
  rw [trials] at few
  refine (K.blackBox_solver (b := b) positive₁ positive₂ (by omega) (by omega)).mono le_rfl ?_
  rw [add_mul _ 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ eachRun) start

end Layout

theorem cheap₁ : layout₁.Cheap := layout₁.cheap_of_sizes (by decide +kernel)
theorem cheap₂ : layout₂.Cheap := layout₂.cheap_of_sizes (by decide +kernel)
theorem cheap₃ : layout₃.Cheap := layout₃.cheap_of_sizes (by decide +kernel)

end OneInstance
