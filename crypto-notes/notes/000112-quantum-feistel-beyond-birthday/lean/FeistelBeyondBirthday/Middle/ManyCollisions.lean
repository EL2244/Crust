import FeistelBeyondBirthday.Middle.Patterns
import FeistelBeyondBirthday.Middle.Walks
import FeistelBeyondBirthday.Outer

/-! # Patterns with many collisions

A pattern with many collisions is unlikely for random plaintexts, and the spreading part makes any plaintexts nearly as random as that.
So after the spreading part, the term of such a pattern has a small operator norm. This is Step 3 in the proof of
Proposition 12.1. Since the bound is on the operator norm, any fixed power of `B` for each plaintext is enough.

The proof is Schur's test, here weighted by the *potential* of a tuple: an exponential moment of its number of collisions. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

namespace Middle
variable {G : Type} [DecidableEq G] {s t : ℕ} {w z : ℝ}

/-- The Cauchy–Schwarz inequality with a weight. -/
theorem sq_ex_le_mul {α : Type} (μ : Law α) (u : α → ℝ) {Z : α → ℝ} (hZ : ∀ x, 0 < Z x) :
    μ.ex u ^ 2 ≤ μ.ex Z * μ.ex fun x => u x ^ 2 / Z x := by
  simpa only [mul_div_cancel₀ _ (Real.sqrt_pos.2 (hZ _)).ne', div_pow, Real.sq_sqrt (hZ _).le] using
    μ.ex_mul_sq_le (fun x => √(Z x)) fun x => u x / √(Z x)

/-- At least half of the colliding plaintexts repeat an earlier entry. -/
theorem pow_colliding_le (hw : 1 ≤ w) (y : Fin t → G) : w ^ #(colliding y) ≤ repeatWeight (w ^ 2) y := by
  have shared : 2 * #((colliding y).image y) ≤ #(colliding y) := mul_card_image_le_card _ _ <| forall_mem_image.2 fun a ha => by
    obtain ⟨a', ne, same⟩ := (mem_filter.1 ha).2
    exact one_lt_card.2 ⟨a', mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, a, ne.symm, same.symm⟩, same⟩, a, mem_filter.2 ⟨ha, rfl⟩, ne⟩
  have all : #(univ.image y) ≤ #((colliding y).image y) + #(colliding y)ᶜ := by
    rw [← union_compl (colliding y), image_union]
    exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have total : #(colliding y) + #(colliding y)ᶜ = t := by simp
  rw [repeatWeight, ← pow_mul]
  exact pow_le_pow_right₀ hw (by omega)

variable [AddCommGroup G] [Fintype G] (U : Law G)

/-- The mean of `z` to the number of repeated entries, when the plaintexts `X` walk through the shifted network. -/
def potential (z : ℝ) (g : Fin s → G → G) (X : Fin t → G × G) : ℝ :=
  ((U.iid G).iid (Fin s)).ex fun ψ => (unif (Fin s → Fin t → Kick (G × G))).ex fun k =>
    ∏ h, repeatWeight z fun a => walk (g + ψ) (k · a) (X a) h

theorem potential_pos (hz : 0 < z) (g : Fin s → G → G) (X : Fin t → G × G) : 0 < potential U z g X :=
  Law.ex_pos _ fun _ => Law.ex_pos _ fun _ => prod_pos fun _ _ => pow_pos hz _

theorem potential_succ (g : Fin (s + 1) → G → G) (X : Fin t → G × G) :
    potential U z g X = (repeatWeight z fun a => (X a).2) * ((U.iid G).prod (unif (Fin t → Kick (G × G)))).ex fun ω =>
      potential U z (Fin.tail g) fun a => kick (ω.2 a) (feistelRound (g 0 + ω.1) (X a)) := by
  simp only [potential, ex_iid_succ, ex_unif_succ, Law.ex_prod, ← Law.ex_const_mul, Fin.prod_univ_succ, walk, tail_add_cons]
  exact Law.ex_congr _ fun ψ => Law.ex_comm ..

/-- The mean potential is small if walks rarely hit lists, whatever the shifts. -/
theorem ex_potential_le {g : Fin s → G → G} {m : ℕ} {M : ℝ} (hz : 0 ≤ z) (hM : 0 ≤ M) (ht : t ≤ m)
    (hg : ∀ ψ : Fin s → G → G, (∀ h y, ψ h y ∈ U.support) →
      RarelyHits (fun ω : (G × G) × (Fin s → Kick (G × G)) => walk (g + ψ) ω.2 ω.1) m z M) :
    (unif (Fin t → G × G)).ex (potential U z g) ≤ M ^ t := by
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const_support _ fun ψ hψ => ?_)
  let regroup : (Fin t → G × G) × (Fin s → Fin t → Kick (G × G)) ≃ (Fin t → (G × G) × (Fin s → Kick (G × G))) :=
    (prodCongrRight fun _ => piComm _).trans (arrowProdEquivProdArrow ..).symm
  have := (hg ψ (by simpa using hψ)).tuple hz hM ht
  rwa [← ex_unif_equiv regroup, ex_unif_pair] at this

/-- The term of a pattern with many collisions lives on the tuples of large potential. -/
theorem weighted_energy_term_le (hw : 1 ≤ w) (g : Fin s → G → G) (C : Fin s → Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) :
    ((unif _).ex fun X => term U g C φ X ^ 2 / potential U (w ^ 2) g X) ≤ (4 ^ t) ^ s / w ^ (∑ h, #(C h)) * energy φ := by
  have w_pos : 0 < w := by linarith
  induction s with
  | zero => simp [term, potential, energy]
  | succ s ih =>
    set u := term U (Fin.tail g) (Fin.tail C) φ with hu
    have Z_pos := potential_pos (t := t) U (pow_pos w_pos 2) (Fin.tail g)
    let noise := (U.iid G).prod (unif (Fin t → Kick (G × G)))
    let next (ω : (G → G) × (Fin t → Kick (G × G))) (X : Fin t → G × G) (a) := kick (ω.2 a) (feistelRound (g 0 + ω.1) (X a))
    let Q (X) := u X ^ 2 / potential U (w ^ 2) (Fin.tail g) X
    have one_round (X) : term U g C φ X ^ 2 / potential U (w ^ 2) g X ≤ 4 ^ t / w ^ #(C 0) * noise.ex fun ω => Q (next ω X) := by
      have Q_nonneg : 0 ≤ noise.ex fun ω => Q (next ω X) := Law.ex_nonneg _ _ fun _ => div_nonneg (sq_nonneg _) (Z_pos _).le
      have mean_pos := noise.ex_pos fun ω => Z_pos (next ω X)
      have weight (k : Fin t → Kick (G × G)) : (∏ a, kickWeight (k a)) ^ 2 = 4 ^ t := by
        have (k : Kick (G × G)) : kickWeight k ^ 2 = 4 := by rw [kickWeight]; split_ifs <;> norm_num
        simp [← prod_pow, this]
      have schwarz := sq_ex_le_mul noise (fun ω => (∏ a, kickWeight (ω.2 a)) * u (next ω X)) fun ω => Z_pos (next ω X)
      simp only [mul_pow, weight, mul_div_assoc, Law.ex_const_mul] at schwarz
      rw [term, step, potential_succ]
      split_ifs with hC
      · refine (div_le_div₀ (by positivity) schwarz (mul_pos (pow_pos w_pos _) mean_pos)
          (mul_le_mul_of_nonneg_right (hC ▸ pow_colliding_le hw _) mean_pos.le)).trans_eq ?_
        rw [mul_comm (w ^ _), mul_div_mul_left _ _ mean_pos.ne', mul_div_right_comm]
      · rw [zero_pow two_ne_zero, zero_div]; positivity
    calc _ ≤ 4 ^ t / w ^ #(C 0) * (unif _).ex Q := by
          rw [← ex_ex_injective noise (e := next)
            (fun ω X Y h => funext fun a => Equiv.injective _ (kick_injective _ (congrFun h a))) Q, ← Law.ex_const_mul]
          exact Law.ex_mono _ one_round
      _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left (ih _ _) (by positivity)).trans_eq ?_
          rw [Fin.sum_univ_succ, pow_add w, pow_succ', ← mul_assoc, div_mul_div_comm]
          rfl

/-- **Many collisions give a small norm**, after a cipher `μ` that spreads the plaintexts. -/
theorem energy_outer_term_le {μ : Law (Perm (G × G))} {Δ M : ℝ} (hμ : Spreads μ t Δ) (hΔ : 0 ≤ Δ) (hw : 1 ≤ w)
    {g : Fin s → G → G} (hg : (unif (Fin t → G × G)).ex (potential U (w ^ 2) g) ≤ M ^ t) (hM : 0 ≤ M)
    (C : Fin s → Finset (Fin t)) (φ : (Fin t → G × G) → ℝ) :
    energy (fun X => if Injective X then transition μ (term U g C φ) X else 0) ≤
      (4 ^ s * Δ * M) ^ t / w ^ (∑ h, #(C h)) * energy φ := by
  have Z_pos := potential_pos (t := t) U (by positivity : 0 < w ^ 2) g
  let Q (X) := term U g C φ X ^ 2 / potential U (w ^ 2) g X
  have spread {X : Fin t → G × G} (hX : Injective X) : (μ.ex fun π => potential U (w ^ 2) g (π ∘ X)) ≤ Δ ^ t * M ^ t :=
    calc _ = ∑ Y, (μ.pr fun π => π ∘ X = Y) * potential U (w ^ 2) g Y := (μ.map fun π => π ∘ X).ex_eq_sum _
      _ ≤ ∑ Y, (Δ / Fintype.card (G × G)) ^ t * potential U (w ^ 2) g Y :=
        sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right (hμ X Y hX) (Z_pos Y).le
      _ = Δ ^ t * (unif _).ex (potential (t := t) U (w ^ 2) g) := by
        rw [ex_unif, ← mul_sum, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ (unif _).ex fun X : Fin t → G × G => Δ ^ t * M ^ t * μ.ex fun π => Q (π ∘ X) := by
        refine Law.ex_mono _ fun X => ?_
        have Q_nonneg : 0 ≤ μ.ex fun π => Q (π ∘ X) := Law.ex_nonneg _ _ fun _ => div_nonneg (sq_nonneg _) (Z_pos _).le
        dsimp only
        split_ifs with hX
        · exact (sq_ex_le_mul μ _ fun π => Z_pos (π ∘ X)).trans (mul_le_mul_of_nonneg_right (spread hX) Q_nonneg)
        · rw [zero_pow two_ne_zero]; positivity
    _ = Δ ^ t * M ^ t * (unif _).ex Q := by
        rw [Law.ex_const_mul, ex_ex_injective μ (e := fun π (X : Fin t → G × G) => π ∘ X) (fun π => π.injective.comp_left) Q]
    _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (weighted_energy_term_le U hw g C φ) (by positivity)).trans_eq ?_
        rw [pow_right_comm]; ring

end Middle

end FeistelBeyondBirthday
