import Shared.Probability.Coupling
import RandomShortening.Basic.Parameters
import RandomShortening.Basic.Subspaces
import RandomShortening.Bias.Sign

/-!
# Small bias and flatness (Section 5.2)

From here on a code is the distribution `ν` of a random row. A linear form, read down the rows, is a codeword. The main
consequence of small bias is that *a linear map of large rank kills almost no rows*.
-/

noncomputable section

namespace RandomShortening

open Bias Finset Module Submodule

variable {F V W α ι : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The bias of the codeword `c`. It is `0` if the codeword vanishes on a fraction `1/q` of the rows, and `1` if on all. -/
def bias (ν : Law V) (c : Dual F V) : ℝ := (Nat.card F * ν.pr (c · = 0) - 1) / (Nat.card F - 1)

variable (F) in
/-- The rows come from a code of bias at most `β`, of whose positions up to `1/64` may be forbidden. -/
def SmallBias (β : ℝ) (ν : Law V) : Prop :=
  ∃ P : Law V, (∀ c : Dual F V, c ≠ 0 → |bias P c| ≤ β) ∧ ∀ x, ν.mass x ≤ 64 / 63 * P.mass x

variable (F) in
/-- No subspace holds much more than its share of the rows, until the bias takes over. -/
def Flat (β : ℝ) (ν : Law V) : Prop :=
  ∀ U : Submodule F V, ν.pr (· ∈ U) ≤ 64 / 63 * ((Nat.card F : ℝ)⁻¹ ^ codim U + β)

variable {β β' : ℝ} {ν : Law V}

/-! ## Coordinates -/

namespace Bias

variable {d : ℕ}

/-- The linear form with the coefficients `c`. -/
abbrev form (c : Fin d → F) : Dual F (Fin d → F) := dotProductEquiv F (Fin d) c

theorem form_ne_zero {c : Fin d → F} (hc : c ≠ 0) : form c ≠ 0 := (dotProductEquiv F (Fin d)).map_ne_zero_iff.2 hc

theorem bias_form (P : Law (Fin d → F)) (c : Fin d → F) : bias P (form c) = P.ex fun x => sign (c ⬝ᵥ x) :=
  (ex_sign P _).symm

theorem abs_bias_le_one [Finite F] (P : Law V) (c : Dual F V) : |bias P c| ≤ 1 := by
  rw [bias, ← ex_sign]
  exact P.abs_ex_le_const fun _ => abs_sign_le_one _

/-- Coordinates on the quotient by `U`. -/
theorem exists_coordinates_mod [Finite V] (U : Submodule F V) :
    ∃ ψ : V →ₗ[F] Fin (codim U) → F, Function.Surjective ψ ∧ ∀ x, ψ x = 0 ↔ x ∈ U := by
  let e := (finBasisOfFinrankEq F (V ⧸ U) (finrank_quotient_eq_codim U)).equivFun
  exact ⟨e.toLinearMap ∘ₗ U.mkQ, e.surjective.comp U.mkQ_surjective,
    fun x => e.map_eq_zero_iff.trans (Quotient.mk_eq_zero U)⟩

end Bias

/-! ## Flatness -/

theorem SmallBias.mono (h : SmallBias F β ν) (le : β ≤ β') : SmallBias F β' ν :=
  let ⟨P, small, dense⟩ := h
  ⟨P, fun c hc => (small c hc).trans le, dense⟩

/-- A shortened code is a subcode, so its bias is no larger. -/
theorem SmallBias.map (h : SmallBias F β ν) {ψ : V →ₗ[F] W} (onto : Function.Surjective ψ) :
    SmallBias F β (ν.map ψ) := by
  obtain ⟨P, small, dense⟩ := h
  refine ⟨P.map ψ, fun c hc => small (c ∘ₗ ψ) fun zero => hc (LinearMap.ext fun y => ?_), fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := onto y
    exact LinearMap.congr_fun zero x
  · exact Law.pr_le_mul_pr_of_mass_le dense (ψ · = y)

/-- Mixtures of flat distributions are flat. -/
theorem Flat.bind {μ : Law α} {ν : α → Law V} (h : ∀ a ∈ μ.support, Flat F β (ν a)) : Flat F β (μ.bind ν) :=
  fun U => μ.ex_le_const_support fun a ha => h a ha U

variable [Finite V]

theorem Flat.map [Finite W] (h : Flat F β ν) {ψ : V →ₗ[F] W} (onto : Function.Surjective ψ) :
    Flat F β (ν.map ψ) :=
  fun U => codim_comap onto U ▸ h (U.comap ψ)

variable [Finite F]

/-- **Equation (2.1) and Lemma 5.2.** -/
theorem SmallBias.flat (h : SmallBias F β ν) (hβ : 0 ≤ β) : Flat F β ν := by
  classical
  intro U
  obtain ⟨ψ, onto, ker⟩ := exists_coordinates_mod U
  obtain ⟨P, small, dense⟩ := h.map onto
  rw [ν.pr_congr fun x => (ker x).symm]
  refine (Law.pr_le_mul_pr_of_mass_le dense (· = 0)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  -- Average over all the codewords that vanish on `U`. Only the zero codeword has a large bias.
  calc P.pr (· = 0) = (unif _).ex fun c : Fin (codim U) → F => bias P (form c) := by
        simp only [bias_form]
        rw [Law.ex_comm, P.pr_eq]
        exact P.ex_congr fun x => by rw [ex_sign_dotProduct]
    _ ≤ β + (unif (Fin (codim U) → F)).mass 0 :=
        Law.ex_le_add_pr _ hβ (fun c => (abs_le.1 (abs_bias_le_one P _)).2)
          fun c hc => (abs_le.1 (small _ (form_ne_zero hc))).2
    _ = (Nat.card F : ℝ)⁻¹ ^ codim U + β := by
        rw [mass_unif', natCard_eq_pow_finrank (K := F), add_comm]
        simp

theorem Flat.pr_le_of_ne_top {p : Params F} (h : Flat F p.β ν) {U : Submodule F V} (proper : U ≠ ⊤) :
    ν.pr (· ∈ U) ≤ 11 / 20 := by
  have : 1 ≤ codim U := Nat.sub_pos_of_lt (finrank_lt proper)
  linarith [h U, inv_card_pow_le F this, p.β_le]

theorem Flat.pr_le_of_le_codim {p : Params F} (h : Flat F p.β ν) {U : Submodule F V} (hU : p.g ≤ codim U) :
    ν.pr (· ∈ U) ≤ 4 * p.β := by
  have : (Nat.card F : ℝ)⁻¹ ^ codim U ≤ p.β := inv_card_pow_le F hU
  linarith [h U, p.β_pos]

/-- Independent rows stay linearly independent modulo `U` for as long as there is room. -/
theorem Flat.pr_dependent_le [Fintype ι] (h : Flat F β ν) (hβ : 0 ≤ β) (U : Submodule F V) {room : ℕ}
    (hU : Fintype.card ι + room ≤ codim U) :
    (ν.iid ι).pr (fun u => finrank F (U ⊔ rowSpan F u : Submodule F V) ≠ finrank F U + Fintype.card ι) ≤
      2 * (2⁻¹ ^ room + Fintype.card ι * β) := by
  classical
  let reach (S : Finset ι) (u : ι → V) : Submodule F V := U ⊔ span F (u '' S)
  suffices main : ∀ (S : Finset ι) (room : ℕ), #S + room ≤ codim U →
      (ν.iid ι).pr (fun u => finrank F (reach S u) ≠ finrank F U + #S) ≤ 2 * (2⁻¹ ^ room + #S * β) by
    have all (u : ι → V) : reach univ u = U ⊔ rowSpan F u := by simp [reach]
    exact (Law.pr_congr _ fun u => by rw [all]; rfl).trans_le (main univ room hU)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro room _
    rw [Law.pr_eq_zero _ fun u => by rw [show reach ∅ u = U by simp [reach]]; simp]
    simp
  | insert j S hj ih =>
    intro room hS
    rw [card_insert_of_notMem hj] at hS ⊢
    have next (u : ι → V) (x : V) : reach (insert j S) (Function.update u j x) = reach S u ⊔ span F {x} := by
      have : Function.update u j x '' S = u '' S :=
        Set.image_congr fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hj) ..
      simp only [reach, coe_insert, Set.image_insert_eq, this, Function.update_self, span_insert]
      rw [sup_comm (span F {x}), sup_assoc]
    -- If the earlier rows are independent, the new one is unlikely to fall in their span.
    have step (u : ι → V) (hu : finrank F (reach S u) = finrank F U + #S) :
        ν.pr (fun x => finrank F (reach (insert j S) (Function.update u j x)) ≠ finrank F U + (#S + 1)) ≤
          2 * (2⁻¹ ^ (room + 1) + β) := by
      have : room + 1 ≤ codim (reach S u) := by unfold codim at *; omega
      calc _ ≤ ν.pr (· ∈ reach S u) := ν.pr_mono fun x hx => by_contra fun out => hx <| by
              rw [next, finrank_sup_span_singleton out, hu, add_assoc]
        _ ≤ _ := by linarith [h (reach S u), inv_card_pow_le F this, show (0 : ℝ) ≤ 2⁻¹ ^ (room + 1) by positivity]
    rw [Law.pr_pi_update _ j]
    refine (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) fun u hu => step u (not_not.1 hu)).trans ?_
    have := ih (room + 1) (by omega)
    rw [pow_succ] at this ⊢
    push_cast
    linarith

end RandomShortening
