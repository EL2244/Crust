import EvaluationWithoutOT.Release.Adjacent
import EvaluationWithoutOT.Coin.Parameters
import EvaluationWithoutOT.Sanity.Composition

/-!
# Small examples of the definitions

The same message is secure for one table and insecure for another. A coin that Alice announces is exact, and she can
bias it completely.
-/

noncomputable section
namespace EvaluationWithoutOT.Sanity
open Complexity Filter Shared Coin

variable {O : Oracle}

private theorem polyTime_maskIn : PolyTime maskIn := by
  rw [show maskIn = fun t => (t.getD 0 []).getD 0 false from funext fun t => by rcases t with _ | ⟨_ | _, _⟩ <;> rfl]
  polytime

/-- The table of AND has an embedded OR. -/
theorem and_has_embeddedOR : ¬NoEmbeddedOR and := by unfold NoEmbeddedOR; decide

/-! ## Evaluating a table -/

/-- Alice sends her input, which is 0 or 1, and both parties apply `out` to it. -/
def disclose (out : Bool → ℕ) : Protocol ℕ := ⟨1, 3, fun _ v => v.input, fun _ v => out (maskIn v.messages)⟩

private theorem views_disclose (out : Bool → ℕ) (x : Fin 2) (y : BitString) :
    (disclose out).views (encode x) y =
      ((randomString 3).prod (randomString 3)).map fun r => (⟨encode x, r.1, [encode x]⟩, ⟨y, r.2, [encode x]⟩) := by
  fin_cases x <;> rfl

private theorem disclose_efficient (out : Bool → ℕ) : Protocol.IsEfficient .uniform O fun _ => disclose out :=
  have := polyTime_maskIn
  have output : PolyTime fun x : Party × View => out (maskIn x.2.messages) := by
    rw [show out = fun b => if b then out true else out false from funext fun b => by cases b <;> rfl]
    polytime
  ⟨.of_polyTime (f := fun _ : Unit => 1) (by polytime),
    .of_polyTime (f := fun _ : Unit => 3) (by polytime),
    .of_polyTime (f := fun x : Party × View => x.2.input) (by polytime), .of_polyTime output⟩

private theorem disclose_computes (out : Bool → ℕ) :
    (disclose out).Computes fun (x _ : Fin 2) => out (x = 1) := fun x y => by
  rw [Protocol.outputs, views_disclose, Law.map_map, ← Law.map_const ((randomString 3).prod (randomString 3))]
  fin_cases x <;> rfl

/-- If her input is the output, then this is secure. -/
theorem disclose_evaluates :
    SecurelyEvaluates O (fun _ => 1) (fun _ => disclose Bool.toNat) fun (x _ : Fin 2) => (decide (x = 1)).toNat where
  efficient := disclose_efficient _
  rounds _ := le_rfl
  correct := .of_forall fun _ => disclose_computes _
  secure D _ c := .of_forall fun κ => by
    have same (μ : Law View) : distinguishingAdvantage (D κ) μ μ ≤ 1 / (κ : ℝ) ^ c := by
      simp [distinguishingAdvantage]
    refine ⟨fun x y y' _ => ?_, fun x x' y e => ?_⟩
    · simpa only [views_disclose, Law.map_map] using same _
    · obtain rfl : x = x' := by revert x x' y; decide
      exact same _

/-- If the output is always 0, then the protocol is efficient and correct, but Bob learns too much. -/
theorem disclose_leaks :
    let P := disclose fun _ => 0
    let f (_ _ : Fin 2) := 0
    (Protocol.IsEfficient .uniform O fun _ => P) ∧ P.Computes f ∧ (∀ R, ¬SecurelyEvaluates O R (fun _ => P) f) ∧
      ∀ T, Superpolynomial T → ¬WithSecurity O T fun _ D ε => P.Hides f D ε := by
  intro P f
  have := polyTime_maskIn
  have bob := (Efficient.of_polyTime (m := .uniform) (O := O) (f := fun v : View => maskIn v.messages)
    (by polytime)).adversary
  have leaks : ¬∀ᶠ κ : ℕ in atTop, P.Hides f (.pure fun v => maskIn v.messages) (1 / (κ : ℝ) ^ 1) := fun h => by
    obtain ⟨κ, hides, large⟩ := (h.and (eventually_ge_atTop 2)).exists
    have one : maskIn [encode (1 : Fin 2)] = true := rfl
    have zero : maskIn [encode (0 : Fin 2)] = false := rfl
    have gap := hides.2 1 0 0 rfl
    simp [P, views_disclose, distinguishingAdvantage, one, zero] at gap
    exact gap.not_gt (inv_lt_one_of_one_lt₀ (by exact_mod_cast large))
  exact ⟨disclose_efficient _, disclose_computes _, fun R h => leaks (h.secure _ bob.nonuniform 1),
    fun T hT h => leaks (WithSecurity.hides_negligibly (P := fun _ => P) h hT _ bob.nonuniform 1)⟩

/-! ## Tossing a coin -/

/-- A coin that Alice announces is exact. -/
theorem announce_isExact : IsExactCoinToss O (fun _ => 1) fun _ => announce where
  efficient :=
    have := polyTime_maskIn
    ⟨.of_polyTime (f := fun _ : Unit => 1) (by polytime),
      .of_polyTime (f := fun _ : Unit => 1) (by polytime),
      .of_polyTime (f := fun x : Party × View => x.2.tape.take 1) (by polytime),
      .of_polyTime (f := fun x : Party × View => maskIn x.2.messages) (by polytime)⟩
  rounds _ := le_rfl
  tosses := by
    simp only [TossesCoin, outputs_announce, statDist_self]
    exact Asymptotics.superpolynomialDecay_zero _ _
  exact _ := outputs_announce

/-- Its bias is 1/2, since she can always announce 1. -/
theorem announce_biased {β : ℝ} (small : β < 1 / 2) : ¬BiasAtMost O (fun _ => announce) fun _ => β := fun h => by
  have alice := (Efficient.of_polyTime (m := .uniform) (O := O) (f := fun _ : List BitString => some [true])
    (by polytime)).adversary
  obtain ⟨κ, le⟩ := (h bob _ alice.nonuniform).exists
  have always (r : BitString) : announce.outputAgainst bob (fun _ => some [true]) r = true := rfl
  simp only [Protocol.bias, Law.ex_pure, always, Law.pr_true] at le
  linarith [le_abs_self (1 - 1 / 2 : ℝ)]

end EvaluationWithoutOT.Sanity
