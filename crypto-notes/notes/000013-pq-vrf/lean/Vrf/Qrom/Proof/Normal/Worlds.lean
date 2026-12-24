import Vrf.Qrom.Proof.Normal.Canon
/-! # The real and the ideal game from tests of values -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J)
  (g : (x : Q) → R x)
  (μ : PMF Y) {E : Env Q R}
/-- A bound with three chances holds in mixtures. -/
theorem mix_three (hE : Tabled E all) {p p₁ p₂ p₃ : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p₁ True + fixed g p₂ True + fixed g p₃ True) : E.Pr p ≤ E.Pr p₁ + E.Pr p₂ + E.Pr p₃ := by
  have t (p : PMF Prop) := p.apply_ne_top True
  obtain ⟨β, q, φ, e⟩ : Quantum.Puncture.IsMean fun E : Env Q R => mean (E.law p₁) ind + mean (E.law p₂) ind :=
    Quantum.Puncture.IsMean.add ⟨_, p₁, ind, fun _ => rfl⟩ ⟨_, p₂, ind, fun _ => rfl⟩
  have := mix_le hE (p := p) (p' := q) (p'' := p₃) (φ := ind) (φ' := φ) (φ'' := ind) (c := 0) fun g => by
    have := e (.fixed g)
    simp only [Env.law_fixed, avg_eq_mean, mean_ind_true] at this
    simpa only [← this, mean_ind_true, add_zero] using h g
  rw [← avg_eq_mean (E.law q), ← e, add_zero] at this
  simp only [mean_ind_true] at this
  simpa only [Env.Pr, ENNReal.toReal_add (t _) (t _)] using toReal_le_add (ENNReal.add_ne_top.2 ⟨t _, t _⟩) (t _) this
/-- A bound that holds from each start with distinct names. -/
theorem off_clash {x x₁ x₂ : S.Pub × S.σ → PMF Prop} (h : ∀ y, Injective (name y.1) → x y True ≤ x₁ y True + x₂ y True) :
    ((fixed g S.start).bind x) True ≤ ((fixed g S.start).bind x₁) True + ((fixed g S.start).bind x₂) True +
      fixed g ((fun y => ¬ Injective (name y.1)) <$> S.start) True := by
  simp only [← mean_ind_true, mean_bind, fixed_map, mean_map] at h ⊢
  rw [← mean_add]
  exact mean_le_add_bad _ (fun y => mean_ind_le_one _ id) fun y _ i => h y (not_not.1 i)
theorem real_start (A : (hashed S Y cell name).Player Prop) : fixed g (aside (fun _ => μ) ((hashed S Y cell name).bare.run A ())) =
    (fixed g S.start).bind fun y => fixed g (aside (fun _ => μ) ((A y.1).serve (hashed S Y cell name).bare.host y >>= fun r => pure r.1)) :=
  (congrArg (fun p => fixed g (aside _ p)) (bind_map_left ..)).trans ((congrArg _ (aside_left ..)).trans (fixed_seq ..))
theorem world_pr {P : Type} (p : Prog _ (Hash R P Y) Prop) : (world E P μ).Pr p = E.Pr (aside (fun _ => μ) p) :=
  congrArg (fun q : PMF Prop => (q True).toReal) (law_beside ..)
theorem never (E : Env Q R) : E.Pr (pure False) = 0 := (pr_pure ..).trans (if_neg id)
theorem mix_two (hE : Tabled E all) {p p₁ p₃ : Prog Q R Prop}
    (h : ∀ g, fixed g p True ≤ fixed g p₁ True + fixed g (pure False) True + fixed g p₃ True) : E.Pr p ≤ E.Pr p₁ + E.Pr p₃ := by
  simpa only [never, add_zero] using mix_three hE h
theorem worlds : Worlds := fun Q J Y En R S W cell name μ E hE A => by
  refine ⟨fun any => (world_pr ..).trans (congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)), ?_⟩
  · rw [ideal_eq, checks_eq]; simp
  have z (g : (x : Q) → R x) : fixed g (pure False) = (fixed g S.start).bind fun _ => .pure False := (PMF.bind_const ..).symm
  rw [System.real, System.real, world_pr, abs_sub_le_iff]
  constructor <;> refine sub_le_iff_le_add'.2 (mix_two hE fun g => ?_) <;>
    rw [real_start, checks_eq, z] <;> exact off_clash name g fun y i => by rw [real_eq W cell name g μ A y i]; simp
end Vrf.Qrom.Normal
