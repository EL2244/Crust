import OneQuantumParty.Decoys.Lemma

/-!
# The picture after the decoys (Lemma 8.4)

Given a history of the decoy experiment, Eve records its answers, and conditions each of the two parties on it
separately. By Pinsker's inequality this picture is nearly right if Alice's side has little information about Bob.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Function Shared.Quantum
variable {X Y B Q α : Type}

/-! ## Bayes' rule -/

open Classical in
/-- The law `ν` given an event of likelihood `π`. If the event is impossible, any law will do. -/
def posterior (ν : Law α) (π : α → ℝ) : Law α :=
  if h : (∀ a, 0 ≤ π a) ∧ ν.ex π ≠ 0 then
    ν.tilt (π · / ν.ex π) (fun a => div_nonneg (h.1 a) (ν.ex_nonneg π h.1)) (by rw [Law.ex_div_const, div_self h.2])
  else ν

theorem mul_ex_posterior (ν : Law α) {π : α → ℝ} (nonneg : ∀ a, 0 ≤ π a) (φ : α → ℝ) :
    ν.ex π * (posterior ν π).ex φ = ν.ex fun a => π a * φ a := by
  by_cases zero : ν.ex π = 0
  · rw [zero, zero_mul, ← ν.ex_const 0]
    exact ν.ex_congr_support fun a ha => by rw [(ν.ex_eq_zero_iff nonneg).1 zero a ha, zero_mul]
  · rw [posterior, dite_eq_left ⟨nonneg, zero⟩]
    simp only [Law.ex_tilt, div_mul_eq_mul_div, Law.ex_div_const, mul_div_cancel₀ _ zero]

theorem support_posterior (ν : Law α) (π : α → ℝ) : (posterior ν π).support ⊆ ν.support := by
  unfold posterior
  split_ifs
  · intro a ha
    rw [Law.mem_support, Law.mass_tilt] at ha
    exact Law.mem_support.2 (left_ne_zero_of_mul ha)
  · exact Subset.rfl

/-! ## The new picture -/

variable [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q] (ξ : Picture X Y B Q) (h : History X Y B)

/-- Step 4 of the attack: the record gains the answers in `h`, ν becomes the law of Bob's view given `h`, and U becomes
the function U_h of (8.1). -/
def after : Picture X Y B Q where
  record x := (h.answers x).or (ξ.record x)
  views := posterior ξ.views fun v => weighted (h.joint ξ.views v) fun G => normSq (ξ.alice G)
  alice G := ((√(h.likelihood ξ.views G) : ℝ) : ℂ) • ξ.alice G

theorem overwrite_after (H : X → Y) : overwrite H (after ξ h).record = overwrite (overwrite H ξ.record) h.answers := by
  funext x
  cases answer : h.answers x <;> simp [overwrite, after, answer]

theorem mass_after : mass (after ξ h).alice = weighted (h.likelihood ξ.views) fun G => normSq (ξ.alice G) :=
  Law.ex_congr _ fun G => (normSq_smul _ _).trans <| by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ((h.isLikelihood _).nonneg G)]

theorem mass_mul_ex_after (φ : View X Y B → ℝ) : mass (after ξ h).alice * (after ξ h).views.ex φ =
    ξ.views.ex fun v => (weighted (h.joint ξ.views v) fun G => normSq (ξ.alice G)) * φ v := by
  rw [(mass_after ξ h).trans (ex_weighted ξ.views (h.joint ξ.views) _).symm]
  exact mul_ex_posterior _ (fun v => (h.isLikelihood_joint _ v).weighted_nonneg _) φ

variable [DecidableEq X]

theorem domain_after : domain (after ξ h).record = domain h.answers ∪ domain ξ.record := by
  ext x
  cases answer : h.answers x <;> simp [after, answer]

theorem mem_unread_after {x : X} : x ∈ (after ξ h).unread ↔ h.answers x = none ∧ x ∈ ξ.unread := by
  simp [after]

variable {ξ h} {k t T : ℕ}

theorem spent_after (within : h.Within ξ.unread t) : (after ξ h).spent = (domain h.answers).card + ξ.spent := by
  rw [Picture.spent, domain_after]
  exact card_union_of_disjoint (disjoint_left.2 fun x hx => mem_compl.1 (within.1 hx))

/-- **Lemma 8.4.** The degree does not increase. -/
theorem valid_after (valid : ξ.Valid k T) (within : h.Within ξ.unread (T - ξ.spent)) : (after ξ h).Valid k T where
  degree := by
    rw [domain_after]
    exact (valid.degree.mono subset_union_right le_rfl).smul fun G G' same => by
      simp only [(h.isLikelihood _).dependsOn fun x hx => same x (mem_union_left _ hx)]
  queried v hv := valid.queried v (support_posterior _ _ hv)
  spent := by
    have := valid.spent
    have := within.2
    rw [spent_after within]
    omega

variable (ξ h) in
/-- Given the history, the true joint state of the parties is close to the new picture. -/
theorem le_ex_after [DecidableEq Y] [DecidableEq Q] {f : B → (X → Y) → Ket Q → ℝ} (tests : ∀ b H, IsTest (f b H))
    {γ : ℝ} (hγ : 0 < γ) :
    (ξ.views.ex fun v => weighted (h.joint ξ.views v) fun G => f v.memory ((after ξ h).oracle v G) (ξ.alice G)) ≤
      (after ξ h).ex f + γ * mass (after ξ h).alice + information ξ.views ξ.alice h / (2 * γ) := by
  have ideal : (after ξ h).ex f = (after ξ h).views.ex fun v =>
      weighted (h.likelihood ξ.views) fun G => f v.memory ((after ξ h).oracle v G) (ξ.alice G) :=
    Law.ex_congr _ fun v => Law.ex_congr _ fun G => ((tests _ _).map_smul _ _).trans <| by
      rw [Real.sq_sqrt ((h.isLikelihood _).nonneg G)]
  have unread (v : View X Y B) (G G' : X → Y) :
      (after ξ h).oracle v ((domain h.answers).piecewise G G') = (after ξ h).oracle v G' := by
    funext x
    cases answer : h.answers x <;> simp [Picture.oracle, overwrite, after, Finset.piecewise, answer]
  rw [ideal, mass_after]
  exact pinsker_side ξ.alice (f := fun v G => f v.memory ((after ξ h).oracle v G)) (h.isLikelihood_joint _)
    (mul_ex_posterior _ fun v => (h.isLikelihood_joint _ v).weighted_nonneg _) (fun _ _ => tests _ _)
    (fun v G G' => by rw [unread]) hγ

end OneQuantumParty.Decoys
