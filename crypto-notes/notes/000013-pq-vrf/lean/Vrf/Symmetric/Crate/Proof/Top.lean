import Vrf.Symmetric.Crate.Proof.Keyed
import Vrf.Qrom.Proof.Normal.Quantum
import Vrf.Symmetric.Quantum.Proof.Top
/-! # From δ to the game of prediction -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange Law.Calls
attribute [local irreducible] keyOn dataOn commits
theorem scheme_still {Q Y : Type} {R : Q → Type} {S : Scheme Q R} {U : S.Users} (W : Normal.Valued (S.system U)) (μ : PMF Y) {m}
    (h : W.Short m) : (Normal.toScheme (Normal.honest W Y id Normal.named)).Still (fun _ => μ) (m + 2) :=
  have a : (Normal.honest W Y id Normal.named).Still (fun _ => μ) (m + 2) := Normal.still_honest (S := S.system U) _ _ _ h
  still_toScheme a
theorem valued_short (In : Type) (u : Setting) : (valued In u).Short 1 := by
  refine ⟨fun k c s => ?_, fun _ p => p.elim⟩
  show Law.Plain Qrom.all (some <$> (frameOf In u).keyed.value _ _ _) 1
  exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem honestly_still (In : Type) (u : Setting) : (honestly In u).Still (fun _ => unif Dg) 3 :=
  by unfold honestly; exact scheme_still (valued In u) (unif Dg) (valued_short In u)
theorem crateQuantum : CrateQuantum := fun In _ u _ _ ν A q d h n hc hw hν hA hn => ⟨honestly_still In u, by
  set err := quantumErr (params In u) ν n (work q d (h + 1280 + n * npHide (params In u) : ℕ))
  have e0 : 0 ≤ err := by
    have : 0 ≤ (faker (params In u)).stuck := ENNReal.toReal_nonneg
    unfold err quantumErr crowd; positivity
  refine (((Normal.cases _ _ _).1 _ _ _ _).1 (Normal.honest (valued In u) Dg id Normal.named) A.shadow).trans_le ?_
  have w (p) : (beside (aesWorld In u) (.random fun _ : Point In => unif Dg)).Pr p =
      (Env.random (law expand In)).Pr (selfDrawn (aside (fun _ => unif Dg) p)) := (Normal.world_pr ..).trans (pr_tabled ..)
  have w' (p) : (aesWorld In u).Pr p = (Env.random (law expand In)).Pr (selfDrawn p) := pr_tabled ..
  unfold System.Sim.delta Core.System.real System.chance
  rw [w, w, w']
  have : ∀ x, Countable (Ans expand In x) := fun x => by rcases x with x | x; cases x <;> infer_instance; infer_instance
  refine le_root (mul_nonneg (by positivity) (add_nonneg (Env.pr_nonneg ..) e0)) fun τ hτ => ?_
  let X (side) (w : Prop) := mean (unif _) fun s => mean (unif Key) fun k => gameOn side k s A w
  let Y (side) := mean (unif _) fun s => mean (unif Key) fun k => predOn ν q A side k s
  have turn (F : Ω (params In u) → _ → Key → ℝ≥0∞) : (mean (μ _) fun ω => mean (unif (Math.Bits 128)) fun s => mean (unif Key) (F ω s)) =
      mean (unif _) fun s => mean (unif Key) fun k => mean (μ _) fun ω => F ω s k := (mean_comm ..).trans (mean_congr _ fun _ _ => mean_comm ..)
  have st' (side) (ω : Ω (params In u)) (φ) : mean (fixed (both' side ω) (values In u).start) φ =
      mean (unif _) fun s => mean (unif Key) fun k => φ (fun _ => keyOn side k s ω, fun _ => (k, k)) := by
    erw [fixed_map, mean_map, Math.fixed_each, each, mean_bind, crateKeygen_eq]
    refine mean_congr _ fun s _ => mean_congr _ fun k _ => (mean_bind ..).trans ((mean_pure ..).trans ((mean_pure ..).trans (congrArg φ ?_)))
    exact Prod.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  have inj (pk : PK) : Injective (Normal.named (X := In) fun _ : Fin 1 => pk) := fun a b e => Prod.ext (Subsingleton.elim ..) (congrArg (·.2) e)
  have key (side) (w w') : (X side w).toReal ≤ (X side w').toReal + τ / 2 + (4 * d + 1) / (2 * τ) * ((Y side).toReal + err) + 2 / 2 ^ 128 := by
    have one {f : _ → Key → ℝ≥0∞} (hf : ∀ s k, f s k ≤ 1) : (mean (unif (Math.Bits 128)) fun s => mean (unif Key) (f s)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => mean_le _ fun _ _ => hf ..)
    have x1 (w s k) : gameOn side k s A w ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
    have y1 (s k) : predOn ν q A side k s ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
    have : X side w ≤ X side w' + .ofReal (τ / 2) + .ofReal ((4 * d + 1) / (2 * τ)) * (Y side + .ofReal err) + .ofReal (2 / 2 ^ 128) := by
      refine le_trans ?_ (add_le_add le_rfl (mean_le (unif (Math.Bits 128)) fun _ _ => badOffset_le))
      have sum {α : Type} (p : PMF α) {f g y b : α → ℝ≥0∞} {a c e : ℝ≥0∞} (H : ∀ x, f x ≤ g x + a + c * (y x + e) + b x) :
          mean p f ≤ mean p g + a + c * (mean p y + e) + mean p b :=
        (mean_mono _ fun x _ => H x).trans_eq (by rw [mean_add, mean_add, mean_add, mean_const, mean_mul, mean_add, mean_const])
      refine sum _ fun s => sum _ fun k => ?_
      by_cases g : offset k ≠ 0 ∧ offset k ≠ num 1
      · exact le_add_right (good_le side k s hA hn hc hw hν g w w' hτ)
      · rw [ind_pos g]; exact le_add_left (x1 ..)
    have t₁ : X side w' ≠ ⊤ := one (x1 w')
    have t₂ : Y side ≠ ⊤ := one y1
    generalize X side w = a at this ⊢; generalize X side w' = b at this t₁ ⊢; generalize Y side = c at this t₂ ⊢
    rw [← ENNReal.ofReal_toReal t₁, ← ENNReal.ofReal_toReal t₂, ← ENNReal.ofReal_add (by positivity) e0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at this
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have gap (a : ℝ) (ha : a = 1 ∨ a = -1) := (Math.steady_random (law expand In)).three
    (p₁ := selfDrawn (aside (fun _ => unif Dg) ((Normal.hashed (values In u) Dg id Normal.named).bare.run A.shadow ())))
    (p₂ := selfDrawn (aside (fun _ => unif Dg) (((Normal.honest (valued In u) Dg id Normal.named).game fun _ => unif Dg).run A.shadow ())))
    (p₃ := selfDrawn (((probed In u).game ((probed In u).predicts (q + 1))).run (predictor ν A) ())) (a₁ := a) (a₂ := -a)
    (a₃ := -((4 * d + 1) / (2 * τ))) (c := τ / 2 + (4 * d + 1) / (2 * τ) * err + 2 / 2 ^ 128) fun side => by
      have r₁ : (mean (μ _) fun ω => mean (fixed (both' side ω) (aside (fun _ => unif Dg)
          ((Normal.hashed (values In u) Dg id Normal.named).bare.run A.shadow ()))) ind) = X side True := by
        refine .trans (mean_congr _ fun ω _ => ?_) (turn _)
        refine (congrArg (mean · ind) (Normal.real_start ..)).trans ((mean_bind ..).trans ((st' ..).trans ?_))
        exact mean_congr _ fun s _ => mean_congr _ fun k _ => congrArg (mean · ind) (Normal.real_eq (valued In u) _ _ _ _ _ _ (inj _))
      have r₂ : (mean (μ _) fun ω => mean (fixed (both' side ω) (aside (fun _ => unif Dg)
          (((Normal.honest (valued In u) Dg id Normal.named).game fun _ => unif Dg).run A.shadow ()))) ind) = X side False := by
        refine .trans (mean_congr _ fun ω _ => ?_) (turn _)
        exact (congrArg (mean · ind) (Normal.ideal_eq (valued In u) ..)).trans ((mean_bind ..).trans (st' ..))
      have r₃ : (mean (μ _) fun ω => mean (fixed (both' side ω) (((probed In u).game ((probed In u).predicts (q + 1))).run (predictor ν A) ())) ind) =
          Y side := by
        refine .trans (mean_congr _ fun ω _ => ?_) (turn _)
        erw [fixed_bind, mean_bind, fixed_map, mean_map, fixed_bind, mean_bind, crateKeygen_eq]
        refine mean_congr _ fun s _ => mean_congr _ fun k _ => ?_
        erw [fixed_bind, Math.fixed_sample, mean_bind]
        exact mean_congr _ fun a _ => mean_pure ..
      rw [pr_fixed, pr_fixed, pr_fixed, r₁, r₂, r₃]
      rcases ha with rfl | rfl <;> linarith [key side True False, key side False True]
  have fin (x y z c : ℝ) (a : 1 * x + -1 * y + -(c / (2 * τ)) * z ≤ τ / 2 + c / (2 * τ) * err + 2 / 2 ^ 128)
      (b : -1 * x + - -1 * y + -(c / (2 * τ)) * z ≤ τ / 2 + c / (2 * τ) * err + 2 / 2 ^ 128) :
      |x - y| ≤ τ / 2 + c * (z + err) / (2 * τ) + 2 / 2 ^ 128 := by
    rw [mul_div_right_comm, abs_le]
    constructor <;> linarith
  exact fin _ _ _ _ (gap 1 (.inl rfl)) (gap (-1) (.inr rfl))⟩
end Vrf.Symmetric.AsconVrf
