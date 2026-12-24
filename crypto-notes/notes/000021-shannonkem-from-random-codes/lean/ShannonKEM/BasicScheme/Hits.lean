import Shared.Probability.Basic
import ShannonKEM.Statements.BasicScheme
/-!
# The rare event

A run of the attacker is a *hit* if she asks for the hash of the message. Without a hit she cannot tell the
shared key from a uniform string. If the transcript is uniform it hides the message perfectly, and a hit is
a lucky guess.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Function Dimensions
variable {D : Dimensions} {W : Type} {m ℓK h : ℕ}

/-- The queries that some steps make. -/
def asked (H : Bits (Fin m) → Bits (Fin ℓK)) : List (Step (hashing m ℓK h) W) → State W → List (Bits (Fin m))
  | [], _ => []
  | step :: rest, s =>
    (match step with | .ask _ query _ => [s.wires ∘ query] | _ => []) ++
      asked H rest (step.run (fun _ => H) s)

variable (H : Bits (Fin m) → Bits (Fin ℓK)) (steps : List (Step (hashing m ℓK h) W)) (s : State W)

theorem length_asked {In : Type} (E : ClassicalProgram (hashing m ℓK h) In Unit) (s) :
    (asked H E.steps s).length = queryCount E := by
  unfold queryCount
  induction E.steps generalizing s with
  | nil => rfl
  | cons step rest ih => cases step <;> simp [asked, ih]

/-- A run does not depend on a value of the hash function that it does not ask for. -/
theorem run_update {μ : Bits (Fin m)} (key : Bits (Fin ℓK)) (miss : μ ∉ asked H steps s) :
    steps.foldl (Step.run (I := hashing m ℓK h) fun _ => update H μ key) s =
      steps.foldl (Step.run fun _ => H) s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih =>
    simp only [asked, List.mem_append, not_or] at miss
    have : Step.run (I := hashing m ℓK h) (fun _ => update H μ key) s step =
        step.run (fun _ => H) s := by
      cases step with
      | ask _ query answer =>
        exact congrArg (s.write answer) (update_of_ne (fun h => miss.1 (List.mem_singleton.2 h.symm)) _ _)
      | _ => rfl
    rw [List.foldl_cons, this, ih _ miss.2, List.foldl_cons]

variable (enc : Bits (Fin m) → Fin D.ℓB → Bits D.Row)
  (E : ClassicalProgram (hashing m ℓK h) (D.Transcript ⊕ Fin ℓK) Unit)

/-- The probability of a hit, if we choose the message, add its encoding to the transcript `τ`, and give
the attacker a uniform key. -/
def hitRate (τ : Bits D.Transcript) : ℝ :=
  (unif _).ex fun μ => (unif _).ex fun key => (unif _).pr fun H =>
    μ ∈ asked H E.steps (.start ((D.transcript 0 (enc μ) + τ) ⧺ key))

/-- **Her advantage is at most the probability of a hit.** -/
theorem advantage_le_hitRate :
    |D.passiveGame enc E true - D.passiveGame enc E false| ≤ D.realTranscript.ex (hitRate enc E) := by
  refine Law.abs_ex_sub_le _ fun A => Law.abs_ex_sub_le _ fun e => Law.abs_ex_sub_le _ fun f =>
    Law.abs_ex_sub_le _ fun μ => ?_
  have input (C) : D.transcript C (D.ciphertext C f (enc μ)) =
      D.transcript 0 (enc μ) + D.transcript C fun j => syndrome C (f j) := by
    funext ⟨r, c⟩
    cases c
    exacts [(zero_add (C r _)).symm, add_comm (syndrome C (f _) r) (enc μ _ r)]
  simp only [input, ite_true, Bool.false_eq_true, ite_false]
  generalize (D.transcript 0 (enc μ) + _) = τ
  have programmed : ((unif (Bits (Fin m) → Bits (Fin ℓK))).ex fun H => E.accepts (fun _ => H) (τ ⧺ H μ)) =
      (unif (Bits (Fin ℓK))).ex fun key => (unif (Bits (Fin m) → Bits (Fin ℓK))).ex fun H =>
        E.accepts (fun _ => update H μ key) (τ ⧺ key) := by
    rw [Law.ex_comm, unif_fun (Bits (Fin m)), Law.ex_pi_update _ μ]
    simp only [update_self]
  rw [Law.ex_const, programmed]
  refine Law.abs_ex_sub_le _ fun key => Law.abs_ex_sub_le _ fun H => ?_
  by_cases hit : μ ∈ asked H E.steps (.start (τ ⧺ key))
  · rw [ite_eq_left hit]; unfold ClassicalProgram.accepts; split_ifs <;> norm_num
  · have same : E.run (fun _ => update H μ key) (τ ⧺ key) = E.run (fun _ => H) (τ ⧺ key) :=
      congrArg (State.wires · ∘ E.output) (run_update H _ _ key hit)
    simp only [ite_eq_right hit, ClassicalProgram.accepts, same, sub_self, abs_zero, le_refl]

/-- **On a uniform transcript a hit is a lucky guess.** -/
theorem hitRate_uniform : (unif _).ex (hitRate enc E) ≤ queryCount E / 2 ^ m := by
  have hidden (μ) := ex_unif_comp (law_add_left (D.transcript 0 (enc μ))) fun τ =>
    (unif _).ex fun key => (unif _).pr fun H => μ ∈ asked H E.steps (.start (τ ⧺ key))
  have guess (l : List (Bits (Fin m))) : (unif _).pr (· ∈ l) ≤ l.length / 2 ^ m := by
    have : (Finset.univ.filter (· ∈ l)).card ≤ l.length :=
      (Finset.card_le_card fun _ h => by simpa using h).trans l.toFinset_card_le
    rw [pr_unif, show (Fintype.card (Bits (Fin m)) : ℝ) = 2 ^ m by simp]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 this) (by positivity)
  unfold hitRate
  rw [Law.ex_comm, Law.ex_congr _ hidden, Law.ex_comm]
  refine Law.ex_le_const _ fun τ => (Law.ex_comm _ _ _).trans_le <| Law.ex_le_const _ fun key =>
    (Law.ex_comm _ _ _).trans_le <| Law.ex_le_const _ fun H => ?_
  rw [← length_asked H E (.start (τ ⧺ key))]
  exact guess _

end ShannonKEM.KEM.Basic
