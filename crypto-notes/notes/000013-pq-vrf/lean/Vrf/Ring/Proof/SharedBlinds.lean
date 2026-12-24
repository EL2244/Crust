import Vrf.Ring.Proof.SharedBound
/-! # Part 3 in the shared game: the sum of the terms -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
namespace Scheme
variable {W : Ideal.World} {K X M V Y : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ} [Fintype K] [Nonempty K]
  [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] (A : ((L.vrf Y).system U false).Player Prop) {q n : ℕ}
  (ω : W.Ω) (pk : Fin U → V)
theorem Listed.near (hq : (A pk).Calls onOut q) (hn : (A pk).Calls second n) :
    let I := mean (unif (Fin U × X → V)) fun f => mean (unif (X × V → Y)) fun H => L.yes A ω pk f (fun e => H (e.2, f e)) fun _ => H
    let B := mean (unif (Fin U × X → Y)) fun y => mean (unif (X × V → Y)) fun b => mean (unif (X × Y → V)) fun t =>
      L.yes A ω pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b)
    let δ : ℝ≥0∞ := q * (U / Fintype.card V) + n * (U / Fintype.card V) + n * (U / Fintype.card Y)
    I ≤ B + δ ∧ B ≤ I + δ := by
  intro I B δ
  let E (φ : (Fin U × X → V) → (Fin U × X → Y) → (X × V → Y) → ℝ≥0∞) :=
    mean (unif (Fin U × X → V)) fun f => mean (unif (Fin U × X → Y)) fun y => mean (unif (X × V → Y)) (φ f y)
  have add {φ ψ ε} (h : ∀ f y b, φ f y b ≤ ψ f y b + ε f y b) : E φ ≤ E ψ + E ε := by
    simp only [E, ← mean_add]; exact mean_mono _ fun f _ => mean_mono _ fun y _ => mean_mono _ fun b _ => h f y b
  have turn (φ) : E φ = mean (unif (Fin U × X → Y)) fun y => mean (unif (X × V → Y)) fun b => mean (unif (Fin U × X → V)) fun f =>
      φ f y b := (mean_comm ..).trans (congrArg _ (funext fun y => mean_comm ..))
  have eI : I = E fun f y b => L.yes A ω pk f (fun e => patch (fun e => (e.2, f e)) y b (e.2, f e)) fun _ =>
      patch (fun e => (e.2, f e)) y b := 
    congrArg (mean (unif (Fin U × X → V))) (funext fun f => (mean_patch (fun e : Fin U × X => (e.2, f e)) _).symm)
  have eB : B = E fun f y b => mean (unif (X × Y → V)) fun t => L.yes A ω pk (fun e => patch (fun e => (e.2, y e)) f t (e.2, y e)) y
      (written (fun e => patch (fun e => (e.2, y e)) f t (e.2, y e)) y b) := by
    rw [turn]; 
    exact congrArg (mean (unif (Fin U × X → Y))) (funext fun y => congrArg (mean (unif (X × V → Y)))
      (funext fun b => (mean_patch (fun e : Fin U × X => (e.2, y e)) _).symm))
  have e₁ : E (fun f y b => ever (L.middle ω pk f y b) (fun c s => L.Guesses f c s ∨ L.Clashes f c s) (A pk) (S.mid₀ U)) ≤
      q * (U / Fintype.card V) + n * (U / Fintype.card V) := by
    refine (add fun f y b => ever_or ..).trans (add_le_add ?_ ?_) <;> rw [turn]
    · exact mean_le _ fun y _ => mean_le _ fun b _ => L.ever_values ω pk y A b _ _ _ q hq L.guesses_rare
    · exact mean_le _ fun y _ => mean_le _ fun b _ => L.ever_values ω pk y A b _ _ _ n hn fun t c s =>
        L.clashes_rare _ t c s fun _ h => .inr h
  have e₂ : E (fun f y b => ever (L.middle ω pk f y b) (L.Clashes y) (A pk) (S.mid₀ U)) ≤ n * (U / Fintype.card Y) :=
    mean_le _ fun f _ => (mean_comm ..).le.trans (mean_le _ fun b _ => L.ever_outputs ω pk A f b n hn)
  rw [eI, eB]
  constructor
  · refine (add fun f y b => (L.ideal_middle ω pk y A f b).1).trans ((add_le_add (add fun f y b => ?_) e₁).trans
      ((add_le_add (add_le_add le_rfl e₂) le_rfl).trans (le_of_eq (by ring))))
    rw [← mean_add_const]; exact le_mean _ fun t _ => (L.blind_middle ω pk y A f b t).2
  · refine (add fun f y b => mean_le _ fun t _ => (L.blind_middle ω pk y A f b t).1).trans
      ((add_le_add (add fun f y b => (L.ideal_middle ω pk y A f b).2) e₂).trans
      ((add_le_add (add_le_add le_rfl e₁) le_rfl).trans (le_of_eq (by ring))))
theorem Listed.ideal_game (hq : ∀ pk, (A pk).Calls onOut q) (hn : ∀ pk, (A pk).Calls second n) :
    |S.ideal (L.toValues A) - (S.hashes Y).Pr (((L.blind Y U).game (unif Y)).run A ())| ≤
      q * U / Fintype.card V + n * U / Fintype.card V + n * U / Fintype.card Y := by
  have δ : (q * (U / Fintype.card V) + n * (U / Fintype.card V) + n * (U / Fintype.card Y) : ℝ≥0∞) =
      .ofReal (q * U / Fintype.card V + n * U / Fintype.card V + n * U / Fintype.card Y) := by
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [ENNReal.ofReal_div_of_pos, *, mul_div_assoc]
  have one (ω pk val y hash) : L.yes A ω pk val y hash ≤ 1 := mean_ind_le_one ..
  rw [ideal_eq, game_eq, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
      mean_le_one _ fun _ => one ..) (by positivity) ?_
    simp only [← δ, ← mean_add_const (unif (Fin U → V)), ← mean_add_const W.μ]
    exact mean_mono _ fun ω _ => mean_mono _ fun pk _ => (L.near A ω pk (hq pk) (hn pk)).1
  · refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
      one ..) (by positivity) ?_
    simp only [← δ, ← mean_add_const (unif (Fin U → V)), ← mean_add_const W.μ]
    exact mean_mono _ fun ω _ => mean_mono _ fun pk _ => (L.near A ω pk (hq pk) (hn pk)).2
end Scheme
theorem blinds : Blinds := fun W K X M V Y _ _ _ _ _ _ _ S L U A q n hq hn => by
  have h := abs_sub_le_iff.1 (L.ideal_game A hq hn)
  have s := secret W K X M V S U (L.toValues A)
  have := le_max_left (S.twoErrors (L.toValues A)) (S.twoErrors (S.flip (L.toValues A)))
  have := le_max_right (S.twoErrors (L.toValues A)) (S.twoErrors (S.flip (L.toValues A)))
  rw [Core.Ring.Blind.delta, L.real_eq, abs_sub_le_iff]
  unfold Scheme.twoErrors at *; constructor <;> linarith [h.1, h.2, s.1, s.2]
end Vrf.Ring
