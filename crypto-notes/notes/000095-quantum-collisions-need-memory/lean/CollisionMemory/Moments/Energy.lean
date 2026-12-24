import Shared.Quantum.Operators
import Shared.Probability.Basic

/-!
# Weights on histories, and their energy

Expand every query into a sum over the position asked and the answer received. A history lists, for each position, the
answers given there. The true state adds up the histories in which every answer is right, and its differences add up other
histories, with signs. So we study a linear map `Ψ` from weights on histories to vectors, at weights that are products over
the positions. An inequality between two quadratic forms at one position then holds for any number of positions at once.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Function Shared.Quantum
variable {X Y L : Type} [Fintype X] [DecidableEq X] [Fintype L]

/-- A weight for each list of answers at one position, the newest first. -/
abbrev Weight (Y : Type) := List Y → ℂ

/-- A vector that is a weighted sum over histories. -/
abbrev HistorySum (X Y L : Type) := ((X → List Y) → ℂ) →ₗ[ℂ] Ket L

/-- The weight of a history, if the position `j` has the weights `φ j`. -/
def product (φ : X → Weight Y) : (X → List Y) → ℂ := fun h => ∏ j, φ j (h j)

/-- The product as a linear function of the weights at `j`. -/
def slot (φ : X → Weight Y) (j : X) : Weight Y →ₗ[ℂ] (X → List Y) → ℂ where
  toFun u h := u (h j) * ∏ i ∈ univ.erase j, φ i (h i)
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

theorem product_update (φ : X → Weight Y) (j : X) (u : Weight Y) : product (update φ j u) = slot φ j u := by
  ext h
  rw [product, ← mul_prod_erase _ _ (mem_univ j), update_self]
  exact congrArg (u (h j) * ·) (prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])

omit [DecidableEq X] in
theorem normSq_product_smul (Ψ : HistorySum X Y L) (c : X → ℂ) (φ : X → Weight Y) :
    normSq (Ψ (product fun j => c j • φ j)) = (∏ j, ‖c j‖) ^ 2 * normSq (Ψ (product φ)) := by
  rw [show (product fun j => c j • φ j) = (∏ j, c j) • product φ from funext fun _ => prod_mul_distrib, map_smul,
    normSq_smul, norm_prod]

/-- The mean squared length, if the position `j` draws its weights from `Φ j`. -/
def energy (Ψ : HistorySum X Y L) (Φ : X → Law (Weight Y)) : ℝ := (Law.pi Φ).ex fun φ => normSq (Ψ (product φ))

variable (Ψ : HistorySum X Y L)

omit [DecidableEq X] in
theorem energy_nonneg (Φ : X → Law (Weight Y)) : 0 ≤ energy Ψ Φ := Law.ex_nonneg _ _ fun _ => normSq_nonneg _

theorem energy_update (Φ : X → Law (Weight Y)) (j : X) (F : Law (Weight Y)) :
    energy Ψ (update Φ j F) = (Law.pi Φ).ex fun φ => F.ex fun u => normSq (Ψ (slot φ j u)) := by
  rw [energy, Law.pi_update Φ j F]
  simp only [Law.ex_bind, Law.ex_map, product_update]

omit [DecidableEq X] in
/-- A uniform input can be drawn position by position. -/
theorem ex_energy [Fintype Y] [Nonempty Y] (F : X → Y → Law (Weight Y)) :
    ((unif (X → Y)).ex fun f => energy Ψ fun j => F j (f j)) = energy Ψ fun j => (unif Y).bind (F j) := by
  rw [energy, Law.pi_bind (fun _ : X => unif Y) F, unif_fun]
  rfl

/-- The quadratic form of `F` is at most `C` times that of `F'`. -/
def Below (C : ℝ) (F F' : Law (Weight Y)) : Prop :=
  ∀ ℓ : Weight Y →ₗ[ℂ] ℂ, (F.ex fun u => ‖ℓ u‖ ^ 2) ≤ C * F'.ex fun u => ‖ℓ u‖ ^ 2

theorem Below.vector {C : ℝ} {F F' : Law (Weight Y)} (h : Below C F F') (Λ : Weight Y →ₗ[ℂ] Ket L) :
    (F.ex fun u => normSq (Λ u)) ≤ C * F'.ex fun u => normSq (Λ u) := by
  simp only [normSq, Law.ex_sum, mul_sum]
  exact sum_le_sum fun i _ => h ((LinearMap.proj i : Ket L →ₗ[ℂ] ℂ).comp Λ)

/-- Inequalities at the single positions multiply. We replace the positions one at a time. -/
theorem energy_le {C : X → ℝ} {Φ Φ' : X → Law (Weight Y)} (nonneg : ∀ j, 0 ≤ C j) (h : ∀ j, Below (C j) (Φ j) (Φ' j)) :
    energy Ψ Φ ≤ (∏ j, C j) * energy Ψ Φ' := by
  suffices hybrid : ∀ s : Finset X, energy Ψ Φ ≤ (∏ j ∈ s, C j) * energy Ψ (s.piecewise Φ' Φ) by
    simpa only [piecewise_univ] using hybrid univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, piecewise_insert, mul_comm (C j), mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => nonneg i))
    calc energy Ψ (s.piecewise Φ' Φ) = energy Ψ (update (s.piecewise Φ' Φ) j (Φ j)) := by
          rw [← piecewise_eq_of_notMem s Φ' Φ hj, update_eq_self]
      _ ≤ _ := by
          rw [energy_update, energy_update, ← Law.ex_const_mul]
          exact Law.ex_mono _ fun φ => (h j).vector (Ψ.comp (slot φ j))

/-- A mode, multiplied by the `n`-th power of its scale. -/
def scaled (n : ℕ) (mode : ℂ × Weight Y) : Weight Y := mode.1 ^ n • mode.2

/-- The square of `φ` is at most `c` times the geometric mean of the quadratic forms of `F` and `G`, as some common system of
modes shows. -/
def Between (c : ℝ) (φ : Weight Y) (F G : Law (Weight Y)) : Prop :=
  ∃ modes : Law (ℂ × Weight Y),
    Below c (Law.pure φ) (modes.map (scaled 1)) ∧ Below 1 (modes.map (scaled 0)) F ∧ Below 1 (modes.map (scaled 2)) G

theorem between_self (φ : Weight Y) : Between 1 φ (Law.pure φ) (Law.pure φ) := by
  refine ⟨Law.pure (1, φ), fun ℓ => ?_, fun ℓ => ?_, fun ℓ => ?_⟩ <;> simp [scaled]

theorem Between.mono {c c' : ℝ} {φ : Weight Y} {F G : Law (Weight Y)} (h : Between c φ F G) (le : c ≤ c') :
    Between c' φ F G :=
  let ⟨modes, first, rest⟩ := h
  ⟨modes, fun ℓ => (first ℓ).trans (mul_le_mul_of_nonneg_right le (Law.ex_nonneg _ _ fun _ => sq_nonneg _)), rest⟩

/-- Bounds by a geometric mean multiply as well, by the Cauchy–Schwarz inequality over the modes. -/
theorem normSq_sq_le {c : X → ℝ} {φ : X → Weight Y} {F G : X → Law (Weight Y)} (nonneg : ∀ j, 0 ≤ c j)
    (h : ∀ j, Between (c j) (φ j) (F j) (G j)) :
    normSq (Ψ (product φ)) ^ 2 ≤ (∏ j, c j) ^ 2 * energy Ψ F * energy Ψ G := by
  choose modes first low high using h
  have formula (n : ℕ) : (energy Ψ fun j => (modes j).map (scaled n)) =
      (Law.pi modes).ex fun p => ((∏ j, ‖(p j).1‖) ^ n * ‖Ψ (product fun j => (p j).2)‖₂) ^ 2 := by
    rw [energy, Law.pi_map modes fun _ => scaled n]
    simp only [Law.ex_map, scaled, normSq_product_smul, norm_pow, prod_pow, mul_pow, norm₂_sq]
  have middle : (energy Ψ fun j => (modes j).map (scaled 1)) ^ 2 ≤
      (energy Ψ fun j => (modes j).map (scaled 0)) * energy Ψ fun j => (modes j).map (scaled 2) := by
    rw [formula, formula, formula]
    exact le_of_eq_of_le (congrArg (· ^ 2) (Law.ex_congr _ fun p => by ring)) (Law.ex_mul_sq_le _ _ _)
  have first := energy_le Ψ nonneg first
  have low := energy_le Ψ (fun _ => zero_le_one) low
  have high := energy_le Ψ (fun _ => zero_le_one) high
  rw [energy, Law.pi_pure, Law.ex_pure] at first
  rw [prod_const_one, one_mul] at low high
  refine (pow_le_pow_left₀ (normSq_nonneg _) first 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (middle.trans (mul_le_mul low high (energy_nonneg _ _) (energy_nonneg _ _))) (sq_nonneg _)

end CollisionMemory.Moments
