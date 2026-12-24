import Vrf.Symmetric.ManyCrate.Proof.Keyed
import Vrf.Symmetric.Crate.Proof.Tester
/-! # From δ to the game of prediction -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange Law.Calls
attribute [local irreducible] keyOn dataOn commits
theorem valued_short (In : Type) (u : Setting) (N : ℕ) : (valued In u N).Short 1 := by
  refine ⟨fun k c s => ?_, fun _ p => p.elim⟩
  show Law.Plain Qrom.all (some <$> (frameOf In u).keyed.value _ _ _) 1
  exact ⟨rfl, one_pos, fun _ => trivial⟩
theorem honestly_still (In : Type) (u : Setting) (N : ℕ) : (honestly In u N).Still (fun _ => unif Dg) 3 :=
  by unfold honestly; exact scheme_still (valued In u N) (unif Dg) (valued_short In u N)
theorem crateQuantum : CrateQuantum := fun In _ u _ _ N ν A q d h n hc hw hν hA hn => ⟨honestly_still In u N, by
  unfold root
  set err := quantumErr (params In u) ν n (work q d (h + 1280 * N + n * npHide (params In u) : ℕ))
  have e0 : 0 ≤ err := by
    have : 0 ≤ (faker (params In u)).stuck := ENNReal.toReal_nonneg
    unfold err quantumErr crowd; positivity
  refine (((Normal.cases _ _ _).1 _ _ _ _).1 (Normal.honest (valued In u N) Dg id Normal.named) A.shadow).trans_le ?_
  have w (p) : (beside (aesWorld In u) (.random fun _ : Point In => unif Dg)).Pr p =
      (Env.random (law expand In)).Pr (selfDrawn (aside (fun _ => unif Dg) p)) := (Normal.world_pr ..).trans (pr_tabled ..)
  have w' (p) : (aesWorld In u).Pr p = (Env.random (law expand In)).Pr (selfDrawn p) := pr_tabled ..
  unfold System.Sim.delta Core.System.real System.chance
  rw [w, w, w']
  have : ∀ x, Countable (Ans expand In x) := fun x => by rcases x with x | x; cases x <;> infer_instance; infer_instance
  refine le_root (mul_nonneg (by positivity) (add_nonneg (Env.pr_nonneg ..) e0)) fun τ hτ => ?_
  let X (side) (w : Prop) := mean (unif (Seeds N)) fun y => gameOn side y A w
  let Y (side) := mean (unif (Seeds N)) fun y => predOn ν q A side y
  have k0 : 0 ≤ keyErr N := by unfold keyErr; positivity
  let Fine (y : Seeds N) := (∀ i, offset (y i).2 ≠ 0 ∧ offset (y i).2 ≠ num 1) ∧ Injective (sds y)
  let real (side) (y : Seeds N) := mean (μ _) fun ω => mean (fixed (both' side ω) (aside (fun _ => unif Dg) ((A.shadow (keyOn side y ω)).serve
    (Normal.hashed (values In u N) Dg id Normal.named).bare.host (keyOn side y ω, fun i => (ks y i, ks y i)) >>= fun r => pure r.1))) ind
  let Z (side) := mean (unif (Seeds N)) (real side)
  have st' (side) (ω : Ω (params In u)) (φ) : mean (fixed (both' side ω) (values In u N).start) φ =
      mean (unif (Seeds N)) fun y => φ (keyOn side y ω, fun i => (ks y i, ks y i)) := by
    erw [fixed_map, mean_map, keys_law, mean_map]
  have x1 (side w y) : gameOn side y A w ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
  have z1 (side y) : real side y ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
  have zx (side y) (g : Fine y) : real side y = gameOn side y A True := mean_congr _ fun ω _ => congrArg (mean · ind)
    (Normal.real_eq (valued In u N) id Normal.named (both' side ω) (unif Dg) A.shadow (keyOn side y ω, fun i => (ks y i, ks y i)) ((Normal.cases Unit Unit fun _ => Unit).2 _ _ _ _ (key_inj side g.2 ω)))
  have key (side) {f g : Seeds N → ℝ≥0∞} (f1 : ∀ y, f y ≤ 1) (g1 : ∀ y, g y ≤ 1) (w w') (hf : ∀ y, Fine y → f y = gameOn side y A w)
      (hg : ∀ y, Fine y → g y = gameOn side y A w') :
      (mean (unif _) f).toReal ≤ (mean (unif _) g).toReal + τ / 2 + (4 * d + 1) / (2 * τ) * ((Y side).toReal + err) + keyErr N := by
    have one {f : Seeds N → ℝ≥0∞} (hf : ∀ y, f y ≤ 1) : mean (unif _) f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => hf _)
    have y1 (y) : predOn ν q A side y ≤ 1 := mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _
    have : mean (unif _) f ≤ mean (unif _) g + .ofReal (τ / 2) + .ofReal ((4 * d + 1) / (2 * τ)) * (Y side + .ofReal err) + .ofReal (keyErr N) := by
      refine le_trans ?_ (add_le_add le_rfl bad_le)
      have sum {α : Type} (p : PMF α) {f g y b : α → ℝ≥0∞} {a c e : ℝ≥0∞} (H : ∀ x, f x ≤ g x + a + c * (y x + e) + b x) :
          mean p f ≤ mean p g + a + c * (mean p y + e) + mean p b :=
        (mean_mono _ fun x _ => H x).trans_eq (by rw [mean_add, mean_add, mean_add, mean_const, mean_mul, mean_add, mean_const])
      refine sum _ fun y => ?_
      by_cases b : Fine y
      · rw [hf y b, hg y b]; exact le_add_right (good_le side y hA hn hc hw hν b.1 b.2 w w' hτ)
      · rw [ind_pos b]; exact le_add_left (f1 ..)
    have t₁ := one g1
    have t₂ : Y side ≠ ⊤ := one y1
    generalize mean _ f = a at this ⊢; generalize mean _ g = b at this t₁ ⊢; generalize Y side = c at this t₂ ⊢
    rw [← ENNReal.ofReal_toReal t₁, ← ENNReal.ofReal_toReal t₂, ← ENNReal.ofReal_add (by positivity) e0,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) k0] at this
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  have gap (a : ℝ) (ha : a = 1 ∨ a = -1) := (Math.steady_random (law expand In)).three
    (p₁ := selfDrawn (aside (fun _ => unif Dg) ((Normal.hashed (values In u N) Dg id Normal.named).bare.run A.shadow ())))
    (p₂ := selfDrawn (aside (fun _ => unif Dg) (((Normal.honest (valued In u N) Dg id Normal.named).game fun _ => unif Dg).run A.shadow ())))
    (p₃ := selfDrawn (((probed In u N).game ((probed In u N).predicts (q + 1))).run (predictor ν A) ())) (a₁ := a) (a₂ := -a)
    (a₃ := -((4 * d + 1) / (2 * τ))) (c := τ / 2 + (4 * d + 1) / (2 * τ) * err + keyErr N) fun side => by
      have r₁ : (mean (μ _) fun ω => mean (fixed (both' side ω) (aside (fun _ => unif Dg)
          ((Normal.hashed (values In u N) Dg id Normal.named).bare.run A.shadow ()))) ind) = Z side := by
        refine .trans (mean_congr _ fun ω _ => ?_) (mean_comm ..)
        exact (congrArg (mean · ind) (Normal.real_start ..)).trans ((mean_bind ..).trans (st' ..))
      have r₂ : (mean (μ _) fun ω => mean (fixed (both' side ω) (aside (fun _ => unif Dg)
          (((Normal.honest (valued In u N) Dg id Normal.named).game fun _ => unif Dg).run A.shadow ()))) ind) = X side False := by
        refine .trans (mean_congr _ fun ω _ => ?_) (mean_comm ..)
        exact (congrArg (mean · ind) (Normal.ideal_eq (valued In u N) ..)).trans ((mean_bind ..).trans (st' ..))
      have r₃ : (mean (μ _) fun ω => mean (fixed (both' side ω) (((probed In u N).game ((probed In u N).predicts (q + 1))).run (predictor ν A) ())) ind) =
          Y side := by
        refine .trans (mean_congr _ fun ω _ => ?_) (mean_comm ..)
        erw [fixed_bind, mean_bind, fixed_map, mean_map, fixed_bind, mean_bind, fixed_map, mean_map, keys_law, mean_map]
        refine mean_congr _ fun y _ => ?_
        erw [fixed_bind, Math.fixed_sample, mean_bind]
        exact mean_congr _ fun a _ => mean_pure ..
      rw [pr_fixed, pr_fixed, pr_fixed, r₁, r₂, r₃]
      rcases ha with rfl | rfl <;> linarith [key side (z1 side) (x1 side False) True False (zx side) fun _ _ => rfl,
        key side (x1 side False) (z1 side) False True (fun _ _ => rfl) (zx side)]
  have fin (x y z c : ℝ) (a : 1 * x + -1 * y + -(c / (2 * τ)) * z ≤ τ / 2 + c / (2 * τ) * err + keyErr N)
      (b : -1 * x + - -1 * y + -(c / (2 * τ)) * z ≤ τ / 2 + c / (2 * τ) * err + keyErr N) :
      |x - y| ≤ τ / 2 + c * (z + err) / (2 * τ) + keyErr N := by
    rw [mul_div_right_comm, abs_le]
    constructor <;> linarith
  exact fin _ _ _ _ (gap 1 (.inl rfl)) (gap (-1) (.inr rfl))⟩
theorem crateTester : CrateTester := fun In _ u _ _ N ν A q d h n hc hw hν hA hn => by
  have fit (b) : (answering A b).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((answering A b).tree k).skel n :=
    ⟨⟨hA.1, fun k => caps_answers _ b (hA.2 k) _⟩, fun k => calls_answers _ b (hn k) _⟩
  have one (b) := (delta_same _ (honestly In u N) (beside (aesWorld In u) (.random fun _ => unif Vole.Cipher.Dg))
    ((((deltaHides _ _ (outputs In u N) fun _ => unif Vole.Cipher.Dg).2 b).2.2 A).2 q d h hA).2).trans_le
    (crateQuantum In u N ν (answering A b) q d h n hc hw hν (fit b).1 (fit b).2).2
  refine ⟨fit, ((deltaHides _ _ (outputs In u N) _).1 (honestly In u N) _ A.shadow).trans ((add_le_add (one true) (one false)).trans_eq ?_)⟩
  ring
end Vrf.Symmetric.AsconVrf.Owners
