import DeterminantPCP.Verifier.Decoding
import DeterminantPCP.Directions.Degree
import DeterminantPCP.Tests.Distance

/-!
# Soundness

A proof that seldom fails decodes to functions `A` and `G` of low degree. By the vanishing test, `Φ_A = ⟨Z, G⟩` at most
points. Both sides have degree at most 21 along half of the directions, and errors spread, so the identity holds at every
point (Section 8.3).
-/

noncomputable section

namespace DeterminantPCP.Verifier

variable {F V ρ : Type} [Field F] [AddCommGroup V] [Fintype ρ] {I : Identity F V ρ} {H : Law V}
  {f : Place F V ρ → Fin 4 → F} {A : V → F} {G : (Fin 3 → V) → ρ → F}

/-- The difference `Δ` between the two sides of the identity. -/
def discrepancy (I : Identity F V ρ) (A : V → F) (G : (Fin 3 → V) → ρ → F) (M : Fin 3 → V) : F :=
  I.Φ A M - I.Z M ⬝ᵥ G M

/-- The vanishing test reads five values of `f`. If it passes, and they are those of the honest proof for `A` and `G`, then
the identity holds at its point. -/
theorem pr_discrepancy_ne_zero_le [Finite F] [Finite V] {δ : ℝ}
    (hA : ∀ b : Fin 3, (unif (Place F V ρ)).pr (fun x => f x b.castSucc ≠ A (x.1 b)) ≤ δ)
    (hG : (unif (Place F V ρ)).pr (fun x => f x 3 ≠ x.2 ⬝ᵥ G x.1) ≤ δ) :
    (unif (Fin 3 → V)).pr (fun M => discrepancy I A G M ≠ 0) ≤ violation (vanishing I) f + 5 * δ := by
  have blocks := (unif (Place F V ρ)).pr_exists_le_card_mul_const hA
  have shifted := (pr_unif_comp (law_place (fun M v => v + I.Z M) fun _ => law_add_right _) _).trans_le hG
  have union {E E' : Place F V ρ → Prop} {p p' : ℝ} (h : (unif _).pr E ≤ p) (h' : (unif _).pr E' ≤ p') :=
    (Law.pr_or_le _ E E').trans (add_le_add h h')
  have bad := union (violation_vanishing f I).ge (union blocks (union shifted hG))
  rw [← pr_unif_fst (Ξ := ρ → F)]
  refine ((Law.pr_mono _ fun x wrong => ?_).trans bad).trans (by rw [Fintype.card_fin, Nat.cast_ofNat]; linarith)
  by_contra! good
  obtain ⟨passes, readA, readShifted, readG⟩ := good
  simp only [readA, readShifted, readG, add_dotProduct, add_sub_cancel_left] at passes
  exact wrong (sub_eq_zero.2 passes)

variable [Module F V]

theorem degreeAlong_discrepancy {h : Fin 3 → V} (hP : DegreeAlong F I.P 3 h) (hZ : DegreeAlong F I.Z 2 h)
    (hA : ∀ b, DegreeAlong F A 9 (h b)) (hG : DegreeAlong F G 9 h) : DegreeAlong F (discrepancy I A G) 21 h :=
  have block (b : Fin 3) : DegreeAlong F (fun M : Fin 3 → V => A (M b)) 9 h :=
    DegreeAlong.comp (LinearMap.proj b : (Fin 3 → V) →ₗ[F] V) (hA b)
  .sub (.sum _ fun T _ => ((hP.apply T).mul (.prod (term T) fun b _ => block b)).mono <|
      (by decide : ∀ T, 3 + (term T).card * 9 ≤ 21) T)
    ((hZ.dotProduct hG).mono (by omega))

/-- Half of the directions are good for `G` and for all three copies of `A`. -/
theorem half_le_pr_degreeAlong_discrepancy (low : I.LowDegree H) (hA : 7 / 8 ≤ H.pr (DegreeAlong F A 9))
    (hG : 7 / 8 ≤ (H.iid (Fin 3)).pr (DegreeAlong F G 9)) :
    1 / 2 ≤ (H.iid (Fin 3)).pr (DegreeAlong F (discrepancy I A G) 21) := by
  have blocks : (7 / 8) ^ 3 ≤ (H.iid (Fin 3)).pr fun h => ∀ b, DegreeAlong F A 9 (h b) := by
    rw [Law.pr_iid_forall, Fintype.card_fin]
    gcongr
  refine le_trans ?_ (((H.iid (Fin 3)).le_pr_and (fun h => ∀ b, DegreeAlong F A 9 (h b)) (DegreeAlong F G 9)).trans
    (Law.pr_mono_support _ fun h mem good => ?_))
  · linarith
  · obtain ⟨hP, hZ⟩ := low h (Law.mem_support_pi.1 mem)
    exact degreeAlong_discrepancy hP hZ good.1 good.2

variable [Fintype F] [Fintype V]

/-- Each test is run one time in eight. -/
theorem violation_tests_le (τ : Fin 8) : violation (tests I H τ) f ≤ 8 * violation (verifier I H) f := by
  have share : (unif (Fin 8)).mass τ * violation (tests I H τ) f ≤ violation (verifier I H) f :=
    Law.mass_mul_le_ex _ (φ := fun τ => violation (tests I H τ) f) (fun _ => Law.pr_nonneg _ _) τ
  rw [mass_unif, Fintype.card_fin, Nat.cast_ofNat] at share
  linarith

/-- **Soundness.** If some proof is rejected with probability less than `2⁻⁵²`, the identity has a solution. -/
theorem soundness (large : 2 ^ 21 ≤ Fintype.card F) (evading : Evading F H (1 / 2 ^ 20)) (low : I.LowDegree H)
    (accepted : violation (verifier I H) f < 1 / 2 ^ 52) : ∃ A G, I.SolvedBy A G := by
  have passes (τ) : violation (tests I H τ) f ≤ 1 / 2 ^ 49 := (violation_tests_le τ).trans (by linarith)
  obtain ⟨A, closeA, lowA⟩ :=
    decode_witness f large evading (fun | 0 => passes 0 | 1 => passes 1 | 2 => passes 2) (passes 5)
  obtain ⟨G, closeG, lowG⟩ := decode_certificate f large evading (passes 3) (passes 4) (passes 6)
  suffices discrepancy I A G = 0 from ⟨A, G, fun M => sub_eq_zero.1 (congrFun this M)⟩
  by_contra nonzero
  have seldom_nonzero := pr_discrepancy_ne_zero_le (I := I) closeA closeG
  have seldom_zero := errorsSpread F (Fin 3 → V) F (H.iid (Fin 3)) 21 _ ((evading.iid _).mono (by norm_num))
    (half_le_pr_degreeAlong_discrepancy low lowA lowG) nonzero
  have small : 2 * ((21 : ℕ) : ℝ) / Fintype.card F ≤ 1 / 2 := by
    have large : (2 : ℝ) ^ 21 ≤ Fintype.card F := by exact_mod_cast large
    rw [div_le_iff₀ (by linarith), Nat.cast_ofNat]
    linarith
  rw [Law.pr_not] at seldom_nonzero
  linarith [show violation (vanishing I) f ≤ _ from passes 7]

end DeterminantPCP.Verifier
