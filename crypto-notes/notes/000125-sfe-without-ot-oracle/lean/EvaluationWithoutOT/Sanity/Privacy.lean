import EvaluationWithoutOT.Sanity.Protocol

/-!
# The transfer is private against adversaries with few queries

The curious party does not find the other party's secret key. So it sees only its own share of the pads, and Beaver's
protocol is private.
-/

noncomputable section
namespace EvaluationWithoutOT.Sanity
open Shared
open Cryptography (QueryAlg)

variable {κ : ℕ} {p : Party} {i i' : Inputs}

variable (κ p i) in
/-- The view of `p`, from the spare part of its tape, the public keys, its secret key and the session. -/
def viewFrom (spare : BitString) (pk : Role → ℕ) (own : ℕ) (x : Option (Unit → ℕ)) : View :=
  ⟨side i.strings p, writeNumber (keyBits κ) own ++ spare, talk κ pk i (x.map pads)⟩

theorem pr_view_eq {μ : Law (Tables Unit)} (range : ∀ O ∈ μ.support, ∀ k, O (.gen k) < (service k.κ).publicKeys k.κ)
    (A : View → QueryAlg (Query Role) (Answer (Bool × Bool)) Bool) :
    (μ.ex fun O => ((real O κ).viewOf p i.strings).pr fun v => (A v).run (oracle service O) = true) =
      (spareTape κ).ex fun ρ => accepts service μ κ p (viewFrom κ p i ρ) A := by
  refine (Law.ex_congr_support _ fun O hO => ?_).trans (Law.ex_comm ..)
  simp only [Protocol.viewOf, Law.pr_eq, Law.ex_map, ex_views (range O hO)]
  cases p
  · have keys (a b : ℕ) (j : Role) : (if j = false then a else b) = side (a, b) j := by cases j <;> rfl
    refine Law.ex_congr _ fun ρ => Eq.trans (Law.ex_congr _ fun _ => ?_) (Law.ex_const _ _)
    simp only [keys]
    rfl
  · refine Eq.trans (Law.ex_congr _ fun _ => ?_) (Law.ex_const _ _)
    exact Law.ex_congr _ fun ρ => (Law.ex_comm ..).trans rfl

/-- With access to its own session alone, a party cannot tell the two inputs apart at all. -/
theorem session_private (alike : Alike p i i') (ρ : BitString) (pk : Role → ℕ) (own : ℕ)
    (A : View → QueryAlg (Bool × Role) (Bool × Bool) Bool) :
    let chance (i : Inputs) :=
      (service κ).sessionLaw.pr fun x => (A (viewFrom κ p i ρ pk own (some x))).run ((service κ).access p x) = true
    chance i = chance i' := by
  have access (x : Unit → ℕ) : (service κ).access p x = fun r => if r.1 ∧ r.2 = p then share p (pads x) else default :=
    funext fun ⟨shown, j⟩ => by by_cases e : j = p <;> cases shown <;> simp [Service.access, service, e]
  have same := beaver_private alike fun (mine, e, answer) =>
    (A ⟨side i'.strings p, writeNumber (keyBits κ) own ++ ρ,
      [writeNumber (publicBits κ) (pk alice), e :: writeNumber (publicBits κ) (pk bob), answer]⟩).run
        (fun r => if r.1 ∧ r.2 = p then mine else default) = true
  rw [← pads_uniform κ] at same
  simp only [access, viewFrom, alike.input]
  exact same

/-- The views on two inputs that are alike can be told apart only with about `2 ^ κ` queries. -/
theorem hard (alike : Alike p i i') :
    (distinguishing protocol p i.strings i'.strings).HardUnderSources service (2 ^ ·) := by
  refine distinguishing_hard runs ⟨fun t => 4 * (t + 1), by fun_prop, .of_forall fun κ =>
    ⟨Nat.two_pow_pos κ, fun t _ A few μ known source range => ?_⟩⟩
  rw [pr_view_eq range, pr_view_eq range, ← (spareTape κ).ex_const (_ / _), ← Law.ex_add]
  refine Law.ex_mono _ fun ρ => (source.accepts_le (ε := 0) (v' := viewFrom κ p i' ρ) le_rfl (Nat.two_pow_pos _) p
    le_rfl (fun _ _ => by simp only [viewFrom, alike.input]; rfl)
    (fun pk own B _ => ((session_private alike ρ pk own B).trans (add_zero _).symm).le) few).trans ?_
  rw [add_zero, show ((service κ).keys : ℝ) = ((2 ^ κ : ℕ) : ℝ) ^ 2 by exact_mod_cast Nat.pow_mul' 2 2 κ]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  push_cast
  linarith [(by positivity : (0 : ℝ) ≤ t * known.card)]

end EvaluationWithoutOT.Sanity
