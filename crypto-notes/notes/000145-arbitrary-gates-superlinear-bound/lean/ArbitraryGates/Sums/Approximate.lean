import ArbitraryGates.Sums.Programs

/-! # Approximate programs

All errors of one level are at most `1 / 2 ^ E` where they arise. The steps around an error may scale it up, by their
norms, and we keep count of that in an exponent `M`. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {α β γ : Type} [Strings α] [Strings β] [Strings γ] {F G : α → β → ℝ} {E E' c c' s k M M' : ℕ}

/-- `F` has norm at most `2 ^ M`, and some program of cost `c` is within `2 ^ M / 2 ^ E` of it. -/
structure RunsNear (O : Oracle) (E : ℕ) (F : α → β → ℝ) (c M : ℕ) : Prop where
  norm : NormLE F (2 ^ M)
  near : ∃ F', Runs O 1 F' c ∧ NormLE (fun x y => F' x y - F x y) (2 ^ M * (1 / 2 ^ E))

theorem Runs.near (h : Runs O 1 F c) (norm : NormLE F (2 ^ M)) : RunsNear O E F c M :=
  ⟨norm, F, h, fun _ _ => by simp only [sub_self, abs_zero, sum_const_zero]; positivity⟩

namespace RunsNear

theorem finish (h : RunsNear O E F c M) (eq : ∀ x y, G x y = F x y) (norm : M ≤ M' := by omega)
    (cheap : c ≤ c' := by cost) : RunsNear O E G c' M' := by
  obtain rfl : G = F := funext₂ eq
  obtain ⟨F', runs, near⟩ := h.near
  have le : (2 : ℝ) ^ M ≤ 2 ^ M' := pow_le_pow_right₀ (by norm_num) norm
  exact ⟨h.norm.mono le, F', runs.le cheap, near.mono (mul_le_mul_of_nonneg_right le (by positivity))⟩

theorem le (h : RunsNear O E F c M) (norm : M ≤ M' := by omega) (cheap : c ≤ c' := by cost) : RunsNear O E F c' M' :=
  h.finish (fun _ _ => rfl) norm cheap

/-- Gates prepare the input. -/
theorem pre (h : RunsNear O E F c M) (f : γ → α) (circuit : HasCirc f s := by gates) :
    RunsNear O E (fun x => F (f x)) (c + s) M :=
  h.near.elim fun _ near => ⟨h.norm.pre f, _, near.1.pre f circuit, near.2.pre f⟩

/-- One program after another. -/
theorem bind [Fintype β] {H : α × β → γ → ℝ} (h : RunsNear O E F c M) (h' : RunsNear O E H c' M') :
    RunsNear O E (fun x z => ∑ y, F x y * H (x, y) z) (c + c') (M + M' + 2) := by
  obtain ⟨F', runs, near⟩ := h.near
  obtain ⟨H', runs', near'⟩ := h'.near
  have later (x : α) := h'.norm.pre (Prod.mk x)
  have pos : (0 : ℝ) < 2 ^ M * 2 ^ M' := by positivity
  refine ⟨(h.norm.bind later (by positivity)).mono (by rw [pow_add, pow_add]; linarith), _, runs.bind runs',
    (near.bind_sub (fun x => near'.pre (Prod.mk x)) h.norm later (by positivity) (by positivity)).mono ?_⟩
  have := mul_le_mul_of_nonneg_left (half_pow_le_one E) (by positivity : (0 : ℝ) ≤ 2 ^ M * 2 ^ M' * (1 / 2 ^ E))
  rw [pow_add, pow_add]
  have nonneg : (0 : ℝ) ≤ 1 / 2 ^ E := by positivity
  generalize (1 : ℝ) / 2 ^ E = ε at *
  linarith [mul_nonneg pos.le nonneg]

/-- Gates compute the output. -/
theorem map [Fintype β] (h : RunsNear O E F c M) (f : α × β → γ) (circuit : HasCirc f s := by gates) :
    RunsNear O E (fun x z => ∑ y, F x y * 𝟙[z = f (x, y)]) (c + (s + 3 * len γ + 4)) (M + 2) :=
  h.bind ((Runs.of_gates f circuit).near (M := 0) ((normLE_function f).mono (by simp)))

/-- The program begins by tossing coins. -/
theorem average [Fintype γ] {H : α × γ → β → ℝ} (h : RunsNear O E H c M) :
    RunsNear O E (fun x y => (unif γ).ex fun r => H (x, r) y) (8 * len γ + 4 + c) M := by
  obtain ⟨H', runs, near⟩ := h.near
  exact ⟨.average _ fun x => h.norm.pre (Prod.mk x), _, runs.average,
    .congr (.average (unif γ) fun x => near.pre (Prod.mk x)) fun x y => (Law.ex_sub _ _ _).symm⟩

/-- A new error. -/
theorem within (h : RunsNear O E F c M) (close : Within E F G) : RunsNear O E G c (M + 1) := by
  obtain ⟨F', runs, near⟩ := h.near
  have one : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  have := mul_le_mul_of_nonneg_right one (by positivity : (0 : ℝ) ≤ 1 / 2 ^ E)
  exact ⟨((h.norm.sub close).congr fun x y => by ring).mono (by rw [pow_succ]; linarith [half_pow_le_one E]),
    F', runs, ((near.add close).congr fun x y => by ring).mono (by rw [pow_succ]; linarith)⟩

/-- **A rare success is as good as a sure one,** if its weight `t` is the same for every input. Scaling it up by
`2 ^ k` scales up the error by as much. -/
theorem scale_up {t : ℝ} (h : RunsNear O E (fun x y => t * F x y) c M) (norm : NormLE F 1) (low : 1 / 2 ^ k ≤ t)
    (high : t ≤ 1) : RunsNear O E F (7 * (k + E + k) + 4 + O.guessPrice * k + c) (k + M + 1) := by
  obtain ⟨ρ, bounded, inverse, cheap⟩ := exists_reciprocal k E low (high.trans (one_le_pow₀ one_le_two))
  obtain ⟨F', runs, near⟩ := h.near
  refine within (F := fun x y => ρ * (t * F x y)) ⟨?_, _, runs.mul (cheap α) fun _ => bounded, ?_⟩ ?_
  · exact (h.norm.smul (fun _ _ => bounded) (by positivity)).mono (pow_add _ _ _).ge
  · exact ((near.smul (fun _ _ => bounded) (by positivity)).congr fun x y => by ring).mono (by rw [pow_add, mul_assoc])
  · exact ((norm.smul (fun _ _ => inverse) (by positivity)).congr fun x y => by ring).mono (mul_one _).le

/-- What is left of the accuracy in the end. -/
theorem exists_within (h : RunsNear O E F c M) (enough : E' + M ≤ E) : ∃ F', Runs O 1 F' c ∧ Within E' F' F :=
  h.near.imp fun _ h => ⟨h.1, h.2.mono <|
    (mul_le_mul_of_nonneg_left (half_pow_le enough) (by positivity)).trans (two_pow_mul_half_pow M E').le⟩

end RunsNear

end ArbitraryGates
