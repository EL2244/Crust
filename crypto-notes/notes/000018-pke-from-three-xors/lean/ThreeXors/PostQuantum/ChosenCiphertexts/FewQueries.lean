import Shared.Quantum.Interactive.Runs

/-! # An attacker with few classical queries misses what it cannot guess

Changing an oracle at a few points changes the outcome of a run by at most the expected number of queries to these
points. The expected numbers add up to the number of queries, so they are small at a point that cannot be guessed.
Nothing here depends on the attacker's computing power. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Matrix Complexity Cryptography Shared.Quantum Shared.Quantum.Interactive

section RarelyAsks
variable {Θ Q R : Type} [Fintype Q] {O : Q → R} {S S' : ℝ}

/-- `Φ θ O'` is an acceptance probability with the oracle `O'`. The queries have weights of total at most S, such that
changing O on a set of queries changes each `Φ θ` by at most the weight of this set. -/
def RarelyAsks (O : Q → R) (Φ : Θ → (Q → R) → ℝ) (S : ℝ) : Prop :=
  ∃ weight : Q → ℝ, (∀ x, 0 ≤ weight x) ∧ ∑ x, weight x ≤ S ∧
    ∀ θ O' (B : Finset Q), (∀ x ∉ B, O' x = O x) → |Φ θ O' - Φ θ O| ≤ ∑ x ∈ B, weight x

/-- A run that ignores the oracle gives every query the weight zero. -/
theorem RarelyAsks.const (f : Θ → ℝ) (hS : 0 ≤ S) : RarelyAsks O (fun θ _ => f θ) S :=
  ⟨fun _ => 0, fun _ => le_rfl, by simpa using hS, fun _ _ _ _ => by simp⟩

theorem RarelyAsks.mono {Φ : Θ → (Q → R) → ℝ} (h : RarelyAsks O Φ S) (le : S ≤ S') : RarelyAsks O Φ S' :=
  let ⟨weight, nonneg, total, change⟩ := h
  ⟨weight, nonneg, total.trans le, change⟩

/-- The weights of the branches add up. -/
theorem RarelyAsks.sum {I : Type} [Fintype I] {Φ : I → Θ → (Q → R) → ℝ} {S : I → ℝ}
    (h : ∀ i, RarelyAsks O (Φ i) (S i)) :
    RarelyAsks O (fun θ O' => ∑ i, Φ i θ O') (∑ i, S i) := by
  choose weight nonneg total change using h
  refine ⟨fun x => ∑ i, weight i x, fun x => Finset.sum_nonneg fun i _ => nonneg i x, ?_, fun θ O' B same => ?_⟩
  · rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => total i
  · dsimp only
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => change i θ O' B same)

/-- A branch of probability a that asks x adds a to the weight of x. -/
theorem RarelyAsks.ask (x : Q) {Φ : R → Θ → (Q → R) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (range : ∀ r θ O', 0 ≤ Φ r θ O' ∧ Φ r θ O' ≤ a) (h : RarelyAsks O (Φ (O x)) S) :
    RarelyAsks O (fun θ O' => Φ (O' x) θ O') (S + a) := by
  classical
  obtain ⟨weight, nonneg, total, change⟩ := h
  refine ⟨fun y => weight y + if y = x then a else 0,
    fun y => add_nonneg (nonneg y) (by split_ifs; exacts [ha, le_rfl]),
    by simpa [Finset.sum_add_distrib] using total, fun θ O' B same => ?_⟩
  dsimp only
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases asked : x ∈ B
  · have rest : 0 ≤ ∑ y ∈ B, weight y := Finset.sum_nonneg fun y _ => nonneg y
    obtain ⟨_, _⟩ := range (O' x) θ O'
    obtain ⟨_, _⟩ := range (O x) θ O
    rw [ite_eq_left asked, abs_le]
    constructor <;> linarith
  · rw [ite_eq_right asked, add_zero, same x asked]
    exact change θ O' B same

end RarelyAsks

/-- The queries of a quantum circuit have a total weight of at most its number of steps. -/
theorem rarelyAsks_runSteps {G : Set QGate} {n q : ℕ} {X Θ : Type} [Bits X] (hG : UnitaryGates G) (O : Str q → X)
    {rest : Θ → Ket (Fin n → Bool) → ℝ} (within : ∀ θ, WithinBranch (rest θ)) (steps : List (OracleStep G q X n))
    (ψ : Ket (Fin n → Bool)) : RarelyAsks O (fun θ O' => runSteps O' steps ψ (rest θ)) (steps.length * normSq ψ) := by
  induction steps generalizing ψ with
  | nil => exact .const (fun θ => rest θ ψ) (by simp)
  | cons step steps ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    cases step with
    | gate g =>
      refine (ih (g.op *ᵥ ψ)).mono ?_
      rw [normSq_gate hG]
      exact le_add_of_nonneg_right (normSq_nonneg ψ)
    | query question answer =>
      -- Measuring the question splits the run into branches. Each asks one query, and their probabilities add up.
      have branch (x : Str q) := RarelyAsks.ask (O := O) x
        (Φ := fun r θ O' => runSteps O' steps (writeBits answer r *ᵥ collapse question x ψ) (rest θ))
        (normSq_nonneg (collapse question x ψ))
        (fun r θ O' => by
          rw [← normSq_writeBits answer r]
          exact withinBranch_runSteps O' hG steps (within θ) _)
        (ih _)
      have all := RarelyAsks.sum branch
      simp only [normSq_writeBits, Finset.sum_add_distrib, ← Finset.mul_sum, sum_normSq_collapse] at all
      simpa only [runSteps, measureBits_eq] using all

/-- Let y be hard to guess from z. If z determines weights of total S, then the weight of y is small on average. -/
theorem ex_weight_le {Ω Z Y : Type} [Fintype Z] [Fintype Y] [Nonempty Y] (μ : Law Ω) (z : Ω → Z) (y : Ω → Y) {S η : ℝ}
    (hard : ∀ guess : Z → Y, (μ.pr fun ω => guess (z ω) = y ω) ≤ η) {weight : Z → Y → ℝ} (hS : 0 ≤ S)
    (nonneg : ∀ a x, 0 ≤ weight a x) (total : ∀ a, ∑ x, weight a x ≤ S) :
    (μ.ex fun ω => weight (z ω) (y ω)) ≤ S * η := by
  classical
  let joint := μ.map fun ω => (z ω, y ω)
  have expand (f : Z → Y → ℝ) : (μ.ex fun ω => f (z ω) (y ω)) = ∑ a, ∑ x, joint.mass (a, x) * f a x :=
    (joint.ex_eq_sum_mass fun p => f p.1 p.2).trans (Fintype.sum_prod_type _)
  -- The best guess is the most likely value.
  choose guess best using fun a => Finite.exists_max fun x => joint.mass (a, x)
  have success : (μ.pr fun ω => guess (z ω) = y ω) = ∑ a, joint.mass (a, guess a) := by
    rw [Law.pr_eq, expand fun a x => if guess a = x then 1 else 0]
    simp
  have each (a : Z) : ∑ x, joint.mass (a, x) * weight a x ≤ S * joint.mass (a, guess a) :=
    calc ∑ x, joint.mass (a, x) * weight a x ≤ ∑ x, joint.mass (a, guess a) * weight a x :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (best a x) (nonneg a x)
      _ = (∑ x, weight a x) * joint.mass (a, guess a) := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ S * joint.mass (a, guess a) := mul_le_mul_of_nonneg_right (total a) (joint.mass_nonneg _)
  calc (μ.ex fun ω => weight (z ω) (y ω)) = ∑ a, ∑ x, joint.mass (a, x) * weight a x := expand weight
    _ ≤ ∑ a, S * joint.mass (a, guess a) := Finset.sum_le_sum fun a _ => each a
    _ = S * μ.pr fun ω => guess (z ω) = y ω := by rw [success, Finset.mul_sum]
    _ ≤ S * η := mul_le_mul_of_nonneg_left (hard guess) hS

end ThreeXors.PostQuantum
