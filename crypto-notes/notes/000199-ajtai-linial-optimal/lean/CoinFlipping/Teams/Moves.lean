import CoinFlipping.Teams.Couplings

/-!
# Lemma 8.7, Step 4: from moves to a coupling

Steering toward a rare set distorts the uniform distribution. We repair this by running each move backward as often as
forward, and otherwise staying put.
-/

noncomputable section

namespace CoinFlipping.Step

open Finset

variable {n : ℕ}

local notation "Ω" => Fin n → Bool
local notation "𝔼" => Law.ex (unif (Fin n → Bool))

/-- A measure on moves, in each of which the players on a list change a source into a target. The last two fields are
the capacity constraints (8.4), where `π` is the distribution of the list. -/
structure Moves (π : Law (Finset (Fin n))) (T : Type) [Fintype T] where
  weight : T → ℝ
  list : T → Finset (Fin n)
  (source target : T → Ω)
  nonneg : ∀ t, 0 ≤ weight t
  close : ∀ t, weight t ≠ 0 → target t ∈ fiber (list t) (source t)
  source_le : ∀ ψ : Finset (Fin n) → Ω → ℝ, (∀ S x, 0 ≤ ψ S x) →
    ∑ t, weight t * ψ (list t) (source t) ≤ π.ex fun S => 𝔼 (ψ S)
  target_le : ∀ ψ : Ω → ℝ, (∀ x, 0 ≤ ψ x) → ∑ t, weight t * ψ (target t) ≤ 𝔼 ψ

variable {T : Type} [Fintype T] {π : Law (Finset (Fin n))}

/-- What is left of a law when a smaller measure is taken from it. -/
private theorem exists_remainder {α : Type} [Fintype α] (ν : Law α) (w : T → ℝ) (p : T → α)
    (h : ∀ ψ : α → ℝ, (∀ a, 0 ≤ ψ a) → ∑ t, w t * ψ (p t) ≤ ν.ex ψ) :
    ∃ r : α → ℝ, (∀ a, 0 ≤ r a) ∧ ∀ ψ, ∑ a, r a * ψ a = ν.ex ψ - ∑ t, w t * ψ (p t) := by
  classical
  refine ⟨fun a => ν.mass a - ∑ t, w t * if p t = a then 1 else 0, fun a => sub_nonneg.2 ?_, fun ψ => ?_⟩
  · rw [Law.mass_def, Law.pr_eq]
    exact h (fun b => if b = a then 1 else 0) fun _ => by split_ifs <;> norm_num
  · simp only [sub_mul, sum_sub_distrib, sum_mul, ← Law.ex_eq_sum_mass]
    rw [sum_comm]
    simp

namespace Moves

variable (M : Moves π T)

theorem source_le' (ψ : Ω → ℝ) (h : ∀ x, 0 ≤ ψ x) : ∑ t, M.weight t * ψ (M.source t) ≤ 𝔼 ψ :=
  (M.source_le (fun _ => ψ) fun _ => h).trans_eq (π.ex_const _)

/-- Some measure `stay` makes the start uniform, when each move and its reverse get a quarter of its weight. -/
theorem exists_stay : ∃ stay : Ω → ℝ, (∀ x, 0 ≤ stay x) ∧ ∀ ψ, ∑ x, stay x * ψ x =
    𝔼 ψ - ((∑ t, M.weight t * ψ (M.source t)) / 4 + (∑ t, M.weight t * ψ (M.target t)) / 4) := by
  have := exists_remainder (unif Ω) (Sum.elim (M.weight · / 4) (M.weight · / 4)) (Sum.elim M.source M.target)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div, ← sum_div] at this
  exact this fun ψ h => by linarith [M.source_le' ψ h, M.target_le ψ h, (unif Ω).ex_nonneg ψ h]

/-- When no forward move is made from `x`, a list can be drawn from some law `idle x`, so that overall the list is
independent of `x`. -/
theorem exists_idle : ∃ idle : Ω → Law (Finset (Fin n)), ∀ ψ : Finset (Fin n) → Ω → ℝ,
    (π.ex fun S => 𝔼 (ψ S)) - (∑ t, M.weight t * ψ (M.list t) (M.source t)) / 4 =
      (𝔼 fun x => (idle x).ex (ψ · x)) - (∑ t, M.weight t * (idle (M.source t)).ex (ψ · (M.source t))) / 4 := by
  have := exists_remainder (π.prod (unif Ω)) (M.weight · / 4) fun t => (M.list t, M.source t)
  simp only [div_mul_eq_mul_div, ← sum_div] at this
  obtain ⟨r, nonneg, hr⟩ := this fun ψ h => by
    linarith [M.source_le (fun S x => ψ (S, x)) fun _ _ => h _, (π.prod (unif Ω)).ex_nonneg ψ h, π.ex_prod (unif Ω) ψ]
  have normalize (x : Ω) : ∃ ν : Law (Finset (Fin n)), ∀ φ, ∑ S, r (S, x) * φ S = ∑ S, r (S, x) * ν.ex φ := by
    rcases (sum_nonneg (s := univ) fun S _ => nonneg (S, x)).eq_or_lt with zero | pos
    · have := (sum_eq_zero_iff_of_nonneg fun S _ => nonneg (S, x)).1 zero.symm
      exact ⟨π, fun φ => by simp [this]⟩
    · refine ⟨.ofMass (fun S => r (S, x) / ∑ S, r (S, x)) (fun _ => div_nonneg (nonneg _) pos.le)
        (by rw [← sum_div, div_self pos.ne']), fun φ => ?_⟩
      simp only [Law.ex_ofMass, ← sum_mul, div_mul_eq_mul_div, ← sum_div, mul_div_cancel₀ _ pos.ne']
  choose idle hidle using normalize
  refine ⟨idle, fun ψ => (hr fun p => ψ p.1 p.2).symm.trans <|
    Eq.trans ?_ ((hr fun p => (idle p.2).ex (ψ · p.2)).trans ?_)⟩
  · rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun x _ => hidle x (ψ · x)
  · simp only [Law.ex_prod, Law.ex_const]

/-- **Step 4.** The moves can be completed to a coupling, whose Markov operator lowers `‖g‖²` in proportion to how much
they change `g`. -/
theorem exists_coupling {s : ℝ} (small : ∀ S ∈ π.support, S.card ≤ s) (g : Ω → ℝ) : ∃ c : Coupling n s,
    (𝔼 fun x => c.markov g x ^ 2) ≤
      (𝔼 fun x => g x ^ 2) - (∑ t, M.weight t * (g (M.source t) - g (M.target t)) ^ 2) / 4 := by
  obtain ⟨stay, stay_nonneg, hstay⟩ := M.exists_stay
  obtain ⟨idle, hidle⟩ := M.exists_idle
  -- There are three kinds of outcome: a forward move, a backward move, and staying put.
  let kind : Law (T ⊕ T ⊕ Ω) := .ofMass (Sum.elim (M.weight · / 4) (Sum.elim (M.weight · / 4) stay))
    (by rintro (t | t | x) <;> simp [div_nonneg (M.nonneg _), stay_nonneg])
    (by have := hstay fun _ => 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_div, mul_one, Law.ex_const] at this ⊢
        linarith)
  let walk : Law (Walk n) := kind.bind fun
    | .inl t => (idle (M.target t)).map fun S => ⟨M.source t, M.target t, M.list t, S⟩
    | .inr (.inl t) => (idle (M.target t)).map fun S => ⟨M.target t, M.source t, S, M.list t⟩
    | .inr (.inr x) => (idle x).map fun S => ⟨x, x, S, S⟩
  have ex_walk (φ : Walk n → ℝ) : walk.ex φ =
      (∑ t, M.weight t * (idle (M.target t)).ex fun S => φ ⟨M.source t, M.target t, M.list t, S⟩) / 4 +
      ((∑ t, M.weight t * (idle (M.target t)).ex fun S => φ ⟨M.target t, M.source t, S, M.list t⟩) / 4 +
      ∑ x, stay x * (idle x).ex fun S => φ ⟨x, x, S, S⟩) := by
    simp only [walk, kind, Law.ex_bind, Law.ex_ofMass, Law.ex_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      div_mul_eq_mul_div, ← sum_div]
  have close : ∀ w ∈ walk.support, w.x' ∈ fiber (w.L ∪ w.L') w.x := by
    intro w hw
    obtain ⟨t | t | x, possible, hw⟩ := Law.mem_support_bind.1 hw <;> obtain ⟨S, -, rfl⟩ := Law.mem_support_map.1 hw
    · exact fiber_mono subset_union_left (M.close t (by simpa [kind, Law.mem_support] using possible))
    · exact fiber_symm (fiber_mono subset_union_right (M.close t (by simpa [kind, Law.mem_support] using possible)))
    · exact self_mem_fiber _ _
  -- The walk stays put at least half of the time, so no function `h` of its start predicts `g` at its end.
  have unpredictable (h : Ω → ℝ) :
      (∑ t, M.weight t * (g (M.source t) - g (M.target t)) ^ 2) / 4 ≤ walk.ex fun w => (g w.x' - h w.x) ^ 2 := by
    have square (y z : Ω) : (g y - g z) ^ 2 ≤ (g z - h y) ^ 2 + (g y - h z) ^ 2 + (g y - h y) ^ 2 + (g z - h z) ^ 2 := by
      linarith [sq_nonneg (g y + g z - 2 * h y), sq_nonneg (g y + g z - 2 * h z)]
    have := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left (square (M.source t) (M.target t)) (M.nonneg t)
    simp only [mul_add, sum_add_distrib] at this
    simp only [ex_walk, Law.ex_const, hstay]
    linarith [M.source_le' _ fun x => sq_nonneg (g x - h x), M.target_le _ fun x => sq_nonneg (g x - h x)]
  refine ⟨⟨walk, ⟨π, small, fun ψ => ?_⟩, ⟨π, small, fun ψ => ?_⟩, close⟩, ?_⟩
  · simp only [ex_walk, Law.ex_const, hstay]; linarith [hidle ψ]
  · simp only [ex_walk, Law.ex_const, hstay]; linarith [hidle ψ]
  · rw [Coupling.ex_sq_markov]
    exact sub_le_sub_left (unpredictable _) _

end Moves

end CoinFlipping.Step
