import FeistelBeyondBirthday.Contracting.States
import Shared.Probability.Part

/-! # On two words, the contracting network is the balanced one

The paper treats both kinds of network together. Here a balanced block is a pair and a contracting block is a tuple, and this file
translates between them. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function Contracting

variable {G : Type} [AddCommGroup G] {r ℓ h : ℕ}

/-- A key of the contracting network on two words, as a key of the balanced network. -/
def balancedKey (G : Type) (r : ℕ) : (Fin r → Table G 1) ≃ (Fin r → G → G) :=
  piCongrRight fun _ => (funUnique _ _).arrowCongr (.refl _)

theorem firstRounds_balancedKey (key : Fin r → Table G 1) (hr : h ≤ r) (x : Block G 1) :
    firstRounds feistelRound (balancedKey G r key) h (finTwoArrowEquiv G x) = finTwoArrowEquiv G (state key h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [firstRounds_succ _ _ hr, Perm.mul_apply, ih (by omega), state_succ hr, input]
    generalize state key h x = y
    exact Prod.ext rfl (congrArg (y 0 + key ⟨h, hr⟩ ·) (funext fun i => by rw [Subsingleton.elim i 0]; rfl))

/-- The two networks have the same distribution. -/
theorem contracting_two_words (b r : ℕ) : (contracting b 1 r).map (finTwoArrowEquiv (Word b)).permCongr = balanced b r := by
  rw [balanced, unif_map, ← law_equiv (balancedKey (Word b) r)]
  refine law_congr fun key => Equiv.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (finTwoArrowEquiv _).surjective x
  rw [permCongr_apply, symm_apply_apply]
  exact (firstRounds_balancedKey key le_rfl x).symm

/-- A key whose first `ℓ` rounds are good has the peeling property of Definition 9.4. -/
theorem IsGoodKey.peels {D : ℝ} {key : Fin (ℓ + r) → Table G 1}
    (good : IsGoodKey D fun i => balancedKey G _ key (Fin.castAdd r i)) : Contracting.Peels ℓ ⌊D⌋₊ key := fun T hT hD => by
  classical
  let pair := finTwoArrowEquiv G
  obtain ⟨_, mem, h, hℓ, alone⟩ := good (T.image pair) (hT.image _)
    ((Nat.cast_le.2 card_image_le).trans ((Nat.le_floor_iff' hT.card_pos.ne').1 hD))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 mem
  refine ⟨x, hx, h, hℓ, fun j hj x' hx' ne collide => alone _ (mem_image_of_mem _ hx') (pair.injective.ne ne) ?_⟩
  obtain rfl : j = h := by have := mem_Ico.1 hj; omega
  simp only [entry, pair, firstRounds_castAdd _ (balancedKey G _ key) hℓ.le, firstRounds_balancedKey key (by omega : j ≤ ℓ + r)]
  exact congrFun collide 0

theorem pr_isGoodKey_le_pr_peels [Fintype G] (ℓ r : ℕ) (D : ℝ) :
    (unif (Fin ℓ → G → G)).pr (IsGoodKey D) ≤ (unif (Fin (ℓ + r) → Table G 1)).pr (Contracting.Peels ℓ ⌊D⌋₊) := by
  rw [← pr_unif_comp (law_restrict (Fin.castAdd_injective ℓ r)), ← pr_unif_equiv (balancedKey G (ℓ + r))]
  exact Law.pr_mono _ fun _ => IsGoodKey.peels

variable {V V' : Type} [Fintype V] [Fintype V']

/-- Biases do not depend on how the blocks are written. -/
theorem BiasAtMost.rename {μ : Law (Perm V)} {t : ℕ} {β : ℝ} (h : BiasAtMost μ t β) (e : V ≃ V') :
    BiasAtMost (μ.map e.permCongr) t β := fun φ hφ => by
  have test : IsTest fun X : Fin t → V => φ (e ∘ X) := ⟨fun X hX => hφ.eq_zero _ fun hi => hX hi.of_comp, fun a X => by
    simp only [comp_update]
    exact (Equiv.sum_comp e fun v => φ (update (e ∘ X) a v)).trans (hφ.sum_eq_zero a _)⟩
  have sums (f : (Fin t → V') → ℝ) : ∑ X : Fin t → V, f (e ∘ X) = ∑ X, f X := Equiv.sum_comp (piCongrRight fun _ => e) f
  rw [← sums, ← sums]
  simpa [transition, comp_def] using h _ test

end FeistelBeyondBirthday
