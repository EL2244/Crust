import CollisionMemory.Moments.Interpolation

/-!
# What one query does to the register of a position (Lemma 10.6, Steps 1 to 3)

Suppose that the value at a position changes from `old` to `new`. The register of that position holds the difference between
the two runs, followed by its earlier versions. Each query at the position shifts the register by one cell. So the plain norm
of the register grows by the current difference, which is small on average, and its damped norm grows by the change of that
difference, which is always small.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Matrix Shared.Quantum
variable {Y L : Type} [Fintype L]

open Classical in
/-- The weights of a run in which the value is `v`: all answers are `v`. -/
def always (v : Y) : Weight Y := fun w => if ∀ y ∈ w, y = v then 1 else 0

open Classical in
/-- The weights `u`, followed by one more answer `v`. -/
def after (v : Y) (u : Weight Y) : Weight Y
  | [] => 0
  | y :: w => if y = v then u w else 0

/-- The paper's `τ`: the difference between the two runs as it was `m` answers ago, continued with the new value. -/
def delayed (old new : Y) : ℕ → Weight Y
  | 0 => always new - always old
  | m + 1 => after new (delayed old new m)

theorem delayed_nil (old new : Y) (m : ℕ) : delayed old new m [] = 0 := by cases m <;> simp [delayed, always, after]

theorem normSq_sub_smul (r : ℝ) (φ ψ : Ket L) :
    normSq (φ - (r : ℂ) • ψ) = normSq φ - 2 * r * (braket φ ψ).re + r ^ 2 * normSq ψ := by
  simp [normSq_sub, normSq_smul, braket_smul_right, -Complex.coe_smul]
  ring

theorem quadratic (Λ : Weight Y →ₗ[ℂ] Ket L) (c : ℂ) (u : Weight Y) : normSq (Λ (c • u)) = ‖c‖ ^ 2 * normSq (Λ u) := by
  rw [_root_.map_smul, normSq_smul]

variable [Fintype Y]

/-- A vector that depends on the weights of one position, after that position has answered a query with the unitaries `O`. -/
def reply (O : Y → Op L) (Λ : Weight Y →ₗ[ℂ] Ket L) : Weight Y →ₗ[ℂ] Ket L :=
  ∑ v, (O v).mulVecLin.comp (Λ.comp (LinearMap.funLeft ℂ ℂ (List.cons v)))

section
variable (O : Y → Op L) (Λ : Weight Y →ₗ[ℂ] Ket L)

theorem reply_apply (u : Weight Y) : reply O Λ u = ∑ v, O v *ᵥ Λ fun w => u (v :: w) := LinearMap.sum_apply _ _ _

theorem reply_after (v : Y) (u : Weight Y) : reply O Λ (after v u) = O v *ᵥ Λ u := by
  rw [reply_apply, sum_eq_single v]
  · simp [after]
  · intro y _ ne
    rw [show (fun w => after v u (y :: w)) = 0 from funext fun _ => ite_eq_right ne, _root_.map_zero, mulVec_zero]
  · simp

theorem reply_always (v : Y) : reply O Λ (always v) = O v *ᵥ Λ (always v) := by
  have same (y : Y) (w : List Y) : always v (y :: w) = after v (always v) (y :: w) := by
    have split := List.forall_mem_cons (p := (· = v)) (a := y) (l := w)
    simp only [always, after]
    split_ifs <;> tauto
  rw [← reply_after]
  simp only [reply_apply, same]

end

/-- A query at the position turns the energy of `F` into at most `γ` times itself plus `z` times the energy of `F₀`. -/
def Grows (γ z : ℝ) (F F₀ : Law (Weight Y)) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (O : Y → Op L), (∀ v, IsUnitary (O v)) → ∀ Λ : Weight Y →ₗ[ℂ] Ket L,
    (F.ex fun u => normSq (reply O Λ u)) ≤ γ * (F.ex fun u => normSq (Λ u)) + z * F₀.ex fun u => normSq (Λ u)

/-- At a position that has some value, a query is unitary. -/
theorem grows_always (μ : Law Y) : Grows 1 0 (μ.map always) (μ.map always) := fun L _ _ O unitary Λ => by
  simp [reply_always, (unitary _).normSq_mulVec]

/-- **On average (Step 2).** For independent values, the two runs are independent copies of each other. -/
theorem grows_register [Nonempty Y] (P : ℕ) :
    Grows 1 2 ((unif Y).bind fun new => (unif Y).bind fun old => register P (delayed old new)) ((unif Y).map always) := by
  intro L _ _ O unitary Λ
  have shift (old new : Y) : ((register P (delayed old new)).ex fun u => normSq (reply O Λ u)) ≤
      ((register P (delayed old new)).ex fun u => normSq (Λ u)) +
        normSq (reply O Λ (always new) - reply O Λ (always old)) := by
    rw [ex_register P _ (quadratic _), ex_register P _ (quadratic _), sum_range_succ', sum_range_succ]
    simp only [delayed, reply_after, (unitary _).normSq_mulVec, _root_.map_sub]
    linarith [normSq_nonneg (Λ (delayed old new P))]
  have copies (x : Y → Ket L) :
      ((unif Y).ex fun new => (unif Y).ex fun old => normSq (x new - x old)) ≤ 2 * (unif Y).ex fun v => normSq (x v) := by
    have mean : 0 ≤ (unif Y).ex fun new => (unif Y).ex fun old => (braket (x new) (x old)).re := by
      simp only [ex_unif, ← sum_div, ← Complex.re_sum, ← braket_sum_right, ← braket_sum_left, ← normSq_eq_re]
      exact div_nonneg (div_nonneg (normSq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    simp only [normSq_sub, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    linarith
  have average := (unif Y).ex_mono fun new => (unif Y).ex_mono fun old => shift old new
  have current := copies fun v => reply O Λ (always v)
  have same (v : Y) : normSq (reply O Λ (always v)) = normSq (Λ (always v)) := by
    rw [reply_always, (unitary v).normSq_mulVec]
  simp only [Law.ex_add, same, Law.ex_bind, Law.ex_map] at average current ⊢
  linarith

/-- **Always (Step 3).** A query changes the difference between the two runs by at most twice the part that asks. -/
theorem grows_damped {r η : ℝ} (r_nonneg : 0 ≤ r) (r_le : r ≤ 1) (η_nonneg : 0 ≤ η) (damping : 1 - r = η * (1 + r)) (P : ℕ)
    (old new : Y) : Grows (1 + 9 * η) (9 / 2) (register P (damped r (delayed old new))) (Law.pure (always old)) := by
  intro L _ _ O unitary Λ
  rw [ex_register_damped r_nonneg r_le P _ (quadratic _), ex_register_damped r_nonneg r_le P _ (quadratic _), Law.ex_pure]
  obtain ⟨a, ha⟩ : ∃ a, a = O new *ᵥ Λ (delayed old new 0) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = O new *ᵥ Λ (always old) - O old *ᵥ Λ (always old) := ⟨_, rfl⟩
  have first : reply O Λ (delayed old new 0) = a + e := by
    simp only [ha, he, delayed, _root_.map_sub, reply_always, mulVec_sub, sub_add_sub_cancel]
  have later (m : ℕ) : reply O Λ (delayed old new (m + 1)) = O new *ᵥ Λ (delayed old new m) := reply_after _ _ _ _
  have change : normSq e ≤ 4 * normSq (Λ (always old)) := by
    have sum := normSq_nonneg (O new *ᵥ Λ (always old) + O old *ᵥ Λ (always old))
    simp only [he, normSq_add, normSq_sub, (unitary _).normSq_mulVec] at sum ⊢
    linarith
  have shifted : ∑ m ∈ range P, normSq (reply O Λ (delayed old new (m + 1) - (r : ℂ) • delayed old new m)) ≤
      ∑ m ∈ range P, normSq (Λ (delayed old new (m + 1) - (r : ℂ) • delayed old new m)) + normSq (a - (r : ℂ) • (a + e)) := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono P.le_succ) fun _ _ _ => normSq_nonneg _).trans_eq ?_
    rw [sum_range_succ']
    refine congrArg₂ _ (sum_congr rfl fun m _ => ?_) (by rw [_root_.map_sub, _root_.map_smul, first, later, ← ha])
    rw [← (unitary new).normSq_mulVec (Λ _)]
    simp only [_root_.map_sub, _root_.map_smul, later, mulVec_sub, mulVec_smul]
  have front : (1 - r ^ 2) * normSq (a + e) + normSq (a - (r : ℂ) • (a + e)) ≤
      (1 + 9 * η) * ((1 - r ^ 2) * normSq a) + 9 / 8 * normSq e := by
    have square := normSq_nonneg (e - ((8 * (1 - r) : ℝ) : ℂ) • a)
    have small := congrArg (· * ((1 - r) * normSq a)) damping
    rw [normSq_sub_smul, re_braket_comm] at square
    rw [normSq_sub_smul, normSq_add, braket_add_right, Complex.add_re, ← normSq_eq_re]
    beta_reduce at small
    linarith
  have rest := mul_nonneg η_nonneg (sum_nonneg fun m (_ : m ∈ range P) =>
    normSq_nonneg (Λ (delayed old new (m + 1) - (r : ℂ) • delayed old new m)))
  rw [first, show normSq (Λ (delayed old new 0)) = normSq a by rw [ha, (unitary new).normSq_mulVec]]
  linarith

end CollisionMemory.Moments
