import LubyRackoffSix.Statements
import LubyRackoffSix.Fewer.Means

/-! # Five rounds against chosen plaintexts, and four against known plaintexts (Theorem 5.3)

Both networks are first compared with a random function. The birthday bound on whole blocks then passes to a random bijection. -/

noncomputable section
namespace LubyRackoffSix
open Cryptography Function

variable {G H A B : Type} [Group G] [Group H] [Fintype G] [Fintype H] {q : ℕ}

private theorem few_le_card (few : 24 * q ≤ halfSize G H) : q ≤ Fintype.card (G × H) :=
  le_trans (by omega) (halfSize_le_left (H := H) |>.trans (Fintype.card_le_of_surjective Prod.fst Prod.fst_surjective))

/-- There is room in the constant for the birthday bound. -/
private theorem add_birthday_le :
    (97 * (q / halfSize G H) ^ 2 + q.choose 2 / Fintype.card (G × H) : ℝ) ≤ 100 * q ^ 2 / halfSize G H ^ 2 := by
  have pos : (0 : ℝ) < halfSize G H := Nat.cast_pos.2 halfSize_pos
  have blocks : halfSize G H ^ 2 ≤ Fintype.card (G × H) := by
    rw [sq, Fintype.card_prod]
    exact Nat.mul_le_mul halfSize_le_left halfSize_le_right
  have birthday : (q.choose 2 / Fintype.card (G × H) : ℝ) ≤ q ^ 2 / halfSize G H ^ 2 :=
    div_le_div₀ (sq_nonneg _) (by exact_mod_cast Nat.choose_le_pow q 2) (pow_pos pos 2) (by exact_mod_cast blocks)
  rw [mul_div_assoc, ← div_pow] at *
  linarith [sq_nonneg (q / halfSize G H : ℝ)]

private theorem without_birthday_le : (97 * (q / halfSize G H) ^ 2 : ℝ) ≤ 100 * q ^ 2 / halfSize G H ^ 2 :=
  le_of_add_le_of_nonneg_left add_birthday_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-! ## Five rounds -/

theorem five_rounds_against_function (few : 24 * q ≤ halfSize G H) :
    QueryIndist q (97 * (q / halfSize G H) ^ 2) (forwardOracle (Ψ₅ G H)) (randomOracle (G × H) (H × G)) := by
  refine queryIndist_of_strategies (few_le_card few) fun s => (Law.ex_mono _ fun ω => ?_).trans (s.ex_shortfall_le few)
  have firstRound : Fintype.card (H × G) ^ q * (forwardOracle (Ψ₅ G H)).pr (s.Receives · ω) =
      (s.afterFirstRound ω).ex fun l => middleRatio (fun i => (s.query ω i).2) l (firstHalves ω) (secondHalves ω) := by
    simp only [middleRatio, Law.ex_const_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact congrArg _ (transcriptProb_first_round (Ψ₄ H G) (fun i => (s.query ω i).1) (fun i => (s.query ω i).2) ω)
  exact firstRound ▸ shortfall_ex_le _ _

/-- The birthday bound, with the halves of the output exchanged. -/
theorem queryIndist_uniformBijection (q : ℕ) : QueryIndist q (q.choose 2 / Fintype.card (G × H))
    (randomOracle (G × H) (H × G)) (forwardOracle (uniformBijection G H)) := by
  let exchange := Equiv.prodComm G H
  have : Nonempty (G × H ≃ H × G) := ⟨exchange⟩
  have h := ((queryIndist_switching (X := G × H) q).mono (mul_one q).le le_rfl).map
    fun x : G × H => (HasQueries.query x).map exchange
  rw [randomOracle, uniformBijection, ← law_bijective ((Equiv.refl (G × H)).arrowCongr exchange).bijective,
    ← law_bijective ((Equiv.refl (G × H)).equivCongr exchange).bijective]
  exact h

/-- **Theorem 5.3(a).** -/
theorem five_rounds : FiveRounds := fun _ _ _ _ _ _ q few =>
  have h := five_rounds_against_function few
  ⟨h.mono le_rfl without_birthday_le, (h.trans (queryIndist_uniformBijection q)).mono le_rfl add_birthday_le⟩

/-! ## Four rounds -/

section
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- The law of the known plaintexts. -/
private abbrev plaintexts (A : Type) [Fintype A] [Nonempty A] (q : ℕ) : Law (Fin q → A) := (unif _).cond Injective

private theorem injective_of_mem_plaintexts (room : q ≤ Fintype.card A) {x : Fin q → A} (h : x ∈ (plaintexts A q).support) :
    Injective x :=
  ((Law.mem_support_cond (pr_unif_pos ⟨_, (Fintype.equivFin A).symm.injective.comp (Fin.castLE_injective room)⟩)).1 h).2

/-- A bijection takes uniform distinct blocks to uniform distinct blocks. -/
private theorem map_plaintexts (π : A ≃ B) : ((plaintexts A q).map fun x => π ∘ x) = plaintexts B q := by
  rw [plaintexts, plaintexts, ← law_bijective (π.bijective.comp_left (α := Fin q)), law, Law.cond_map]
  simp only [π.injective.of_comp_iff]

private theorem knownPlaintexts_randomOracle (room : q ≤ Fintype.card A) :
    knownPlaintexts q (randomOracle A B) = (plaintexts A q).bind fun x => (unif (Fin q → B)).map fun y i => (x i, y i) :=
  Law.bind_congr_support _ fun x hx =>
    law_comp (law_restrict (injective_of_mem_plaintexts room hx)) fun (y : Fin q → B) i => (x i, y i)

/-- The birthday bound for known plaintexts. -/
theorem close_knownPlaintexts_perm (room : q ≤ Fintype.card A) : Close (q.choose 2 / Fintype.card A)
    (knownPlaintexts q (randomOracle A A)) (knownPlaintexts q (forwardOracle (unif (Equiv.Perm A)))) := by
  rw [knownPlaintexts_randomOracle room]
  refine Close.bind_support _ fun x hx => ?_
  have h := (close_perm_comp (injective_of_mem_plaintexts room hx)).symm.map fun y i => (x i, y i)
  rwa [Fintype.card_fin] at h

end

/-- **Step 6.** Uniform distinct inputs are what one more round at the front makes of uniform distinct inputs. So the estimate for
five rounds, in which the first round function is revealed, is an estimate for four. -/
theorem four_rounds_against_function (few : 24 * q ≤ halfSize G H) : Close (97 * (q / halfSize G H) ^ 2)
    (knownPlaintexts q (forwardOracle (Ψ₄ G H))) (knownPlaintexts q (randomOracle (G × H) (G × H))) := by
  let loss (x : Fin q → G × H) : ℝ :=
    (unif _).ex fun ω => shortfall (middleRatio (firstHalves x) (secondHalves x) (firstHalves ω) (secondHalves ω))
  have outputs x : Close (loss x) ((Ψ₄ G H).map fun π i => π (x i)) (unif _) := by
    refine (close_unif_shortfall _).mono (Law.ex_congr _ fun ω => ?_).le
    simp only [middleRatio, transcriptProb, Law.mass_map, funext_iff, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow,
      Nat.cast_mul]
  rw [knownPlaintexts_randomOracle (few_le_card few)]
  refine (Close.bind_ex (plaintexts (G × H) q) fun x => (outputs x).map fun y i => (x i, y i)).mono ?_
  rw [halfSize_comm] at few ⊢
  calc (plaintexts (G × H) q).ex loss
      = (unif (G → H)).ex fun f => ((plaintexts (H × G) q).map fun x => oneRound f ∘ x).ex loss := by
        simp only [map_plaintexts, Law.ex_const]
    _ = (plaintexts (H × G) q).ex fun x => (unif (G → H)).ex fun f => loss (oneRound f ∘ x) := Law.ex_comm _ _ _
    _ ≤ _ := Law.ex_le_const_support _ fun x hx => (Law.ex_comm _ _ _).trans_le
        ((Strategy.fixed (injective_of_mem_plaintexts (few_le_card few) hx)).ex_shortfall_le few)

/-- **Theorem 5.3(b).** -/
theorem four_rounds : FourRounds := fun _ _ _ _ _ _ _ few =>
  have h := four_rounds_against_function few
  ⟨h.mono without_birthday_le, (h.trans (close_knownPlaintexts_perm (few_le_card few))).mono add_birthday_le⟩

end LubyRackoffSix
