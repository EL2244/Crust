import Authority.Planted.Weak
import Authority.AuthorityProofs.Slack
/-! Weak pairs that SATISFY Spend in full: no approval, no plan, no proof test, any device, behind a guard on V's coin (or refusing all). -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
noncomputable def gw (W : Warden) (D : Device) (t : F → Bool) : Warden :=
  {guard W.1 (fun _ r _ => t (r 0)) with hm := W.hm, dev := fun _ => D, apps := fun _ _ _ _ => []}
variable {W : Warden} {D t U} (X : World (gw W D t) U)
theorem gw_reruns (n b) : X.reruns n b = 0 := avg_eq X n fun r k σ ω τ => sum_eq_zero fun a _ => sum_eq_zero fun j _ => by
  rw [Nat.cast_eq_zero, Play.reads]
  refine Nat.sInf_eq_zero.mpr (.inl (.inl ?_))
  rintro p ⟨-, -, o, ⟨-, g⟩, -⟩
  cases a
  · obtain ⟨⟨R, m, i⟩, -⟩ := g
    simp only [Game.report, gw, guard, Option.mem_def] at m
    split at m
    · cases m; cases i
    · cases m
  · cases g.1
theorem ar (T U N : ℕ) {a b g s w s' w' : ℝ} (h : a ≤ 1 / 2 ^ 120) (i : b ≤ 1 / 2 ^ 120) (_ : 0 ≤ g) (_ : 0 ≤ s) (_ : 0 ≤ w) (_ : 0 ≤ s') (_ : 0 ≤ w') :
    ((0 : ℝ) ≤ T / 4 ∧ a ≤ T / 2 ^ 130 + 32 * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + T / (4 * N) + s + w) ∧ (0 : ℝ) ≤ 1025 * T ∧
    b ≤ g + T / 2 ^ 125 + 64 * (T + U + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 120 + 1025 * T / N + s' + w' := by
  refine ⟨⟨by positivity, arith (h.trans (le_add_of_nonneg_left (by positivity))) ‹_› ‹_›⟩, by positivity, ?_⟩
  have : (0 : ℝ) ≤ T / 2 ^ 125 := by positivity
  have : (0 : ℝ) ≤ 64 * (T + U + 1) ^ 2 / 2 ^ 256 := by positivity
  have : (0 : ℝ) ≤ 1025 * T / N := by positivity
  linarith
theorem gw_spend (s : Supply (gw W D t).1) (h : ∀ U (X : World (gw W D t) U), X.pr 0 (fun P _ => t (P.r 0) = true) ≤ 1 / 2 ^ 120) : Spend (gw W D t) := by
  refine ⟨s, fun _ _ _ _ _ _ => Nat.zero_le _, slack, fun U X _ => ?_⟩
  have l : ∀ E : Play _ U → Tape X.T → Prop, (∀ P ω, E P ω → P.Γ.report ω ≠ none) → X.pr 0 E ≤ 1 / 2 ^ 120 := fun E e =>
    (pr_le X 0 fun r k σ ω a => by_contra fun n => e _ _ a (if_neg fun x => n x.1)).trans (h U X)
  have a := l Play.Dev fun _ _ => (·.1)
  have b : X.thf 0 ≤ _ := l Play.Thf fun _ _ => (·.1)
  have g : 0 ≤ X.gaps := add_nonneg (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (pr_nn X 3 _))) (abs_nonneg _)) (abs_nonneg _)) (pr_nn X 6 _)
  rw [gw_reruns, gw_reruns]
  exact ar X.T U X.N a b g (pr_nn X 0 _) (wide_nn X 0 false) (pr_nn X 6 _) (wide_nn X 6 true)
theorem none_spend (f : Few W.1) : Spend (gw W D fun _ => false) :=
  gw_spend (none_supply _ apart f) fun _ X => (pr_zero X 0 fun _ _ _ _ => nofun).trans_le (by positivity)
theorem coin_spend (f : Few W.1) (k : F) : Spend (gw W D (· = k)) := gw_spend (coin_supply _ apart f k) fun U X => by
  have := Pr_sym (fun x : (Coin × Keys U × (Req U → Luck)) × Tape X.T × (Fin X.N → Tape X.T) => x.1.1 0) k fun b =>
    ⟨fun x => ((fun i => Equiv.swap k b (x.1.1 i), x.1.2), x.2), fun x y e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext (funext fun i => (Equiv.swap k b).injective (congrFun e.1.1 i)) e.1.2) e.2, fun x e => by simp [show x.1.1 0 = k from e]⟩
  rw [F.card] at this
  refine le_trans (mean_le fun ⟨⟨r, _, _⟩, _⟩ => @ind_le (decide (r 0 = k) = true) (r 0 = k) (propDecidable _) (propDecidable _) of_decide_eq_true) (this.trans (by norm_num))
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.none_spend
#print axioms ByteValidator.PlantedCases.coin_spend
