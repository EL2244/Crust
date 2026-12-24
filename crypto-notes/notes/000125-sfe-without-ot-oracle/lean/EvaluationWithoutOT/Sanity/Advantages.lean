import EvaluationWithoutOT.Sanity.Protocol
import EvaluationWithoutOT.Background.Averages
import EvaluationWithoutOT.Definitions.Tasks

/-!
# From views that look alike to small advantages

Our definitions of OT and key agreement ask that nobody can guess a certain bit. This follows when the views on inputs
that are alike cannot be told apart.
-/

noncomputable section
namespace EvaluationWithoutOT.Sanity

variable {P : Protocol Bool} {D : Law (View → Bool)} {ε : ℝ} {O : Tables Unit} {κ : ℕ}

variable (P D) in
/-- The probability that `D` accepts the view of `p` on the inputs `i`. -/
def acceptance (p : Party) (i : Inputs) : ℝ := D.ex fun d => (P.viewOf p i.strings).pr (d · = true)

variable (P D ε) in
/-- `D` has an advantage of at most `ε` on inputs that are alike. -/
def Private : Prop := ∀ p i i', Alike p i i' → acceptance P D p i - acceptance P D p i' ≤ ε

theorem Private.nonneg (h : Private P D ε) : 0 ≤ ε := by simpa using h alice default default (by decide)

/-! ## Oblivious transfer -/

variable (P D) in
/-- The chance of guessing a bit `target` of the inputs from the view of `p`. -/
theorem ex_pr_guess (p : Party) (target : Inputs → Bool) :
    (D.ex fun d => P.transfer.pr fun x => d (side (x.aliceView, x.bobView) p) = target ((x.s false, x.s true), x.c)) =
      (unif (Bool × Bool)).ex fun s => (unif Bool).ex fun c =>
        if target (s, c) then acceptance P D p (s, c) else 1 - acceptance P D p (s, c) := by
  rw [← ex_unif_comp (e := fun s : Bool → Bool => (s false, s true)) (law_bijective
    ⟨fun _ _ e => funext (Bool.forall_bool.2 (Prod.mk.inj e)), fun s => ⟨side s, rfl⟩⟩)]
  simp only [Protocol.transfer, Law.pr_bind, Law.pr_map]
  refine (Law.ex_comm ..).trans (Law.ex_congr _ fun s => (Law.ex_comm ..).trans (Law.ex_congr _ fun c => ?_))
  cases target ((s false, s true), c)
  · simp only [pr_bit_false, Law.ex_sub, Law.ex_const]
    rfl
  · rfl

/-- Alice cannot guess Bob's choice. -/
theorem Private.choice_hidden (h : Private P D ε) :
    guessingAdvantage D (P.transfer.map fun t => (t.aliceView, t.c)) ≤ ε := by
  refine (congrArg (· - 1 / 2) (ex_pr_guess P D alice Prod.snd)).trans_le ?_
  have gap (s : Bool × Bool) := h alice (s, true) (s, false) rfl
  simp only [ex_unif_pair, ex_unif_bool, ite_true, Bool.false_eq_true, ite_false]
  linarith [gap (false, false), gap (false, true), gap (true, false), gap (true, true), h.nonneg]

/-- Bob cannot guess the bit that he did not choose. -/
theorem Private.bit_hidden (h : Private P D ε) :
    guessingAdvantage D (P.transfer.map fun t => (t.bobView, t.s !t.c)) ≤ ε := by
  refine (congrArg (· - 1 / 2) (Eq.trans ?_ (ex_pr_guess P D bob fun i => side i.1 !i.2))).trans_le ?_
  · exact Law.ex_congr _ fun d => P.transfer.pr_congr fun ⟨_, c, _, _⟩ => by cases c <;> rfl
  have gap (b : Bool) := h bob ((b, true), false) ((b, false), false) ⟨rfl, rfl⟩
  have gap' (b : Bool) := h bob ((true, b), true) ((false, b), true) ⟨rfl, rfl⟩
  simp only [ex_unif_pair, ex_unif_bool, side, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
  linarith [gap false, gap true, gap' false, gap' true, h.nonneg]

theorem transferFailure_le (typical : Typical service O) {A B : Law (View → Bool)} (hA : Private (real O κ) A ε)
    (hB : Private (real O κ) B ε) : (real O κ).transferFailure A B ≤ ε := by
  refine max_le (le_trans ?_ hA.nonneg) (max_le hA.choice_hidden hB.bit_hidden)
  simp only [Protocol.transfer, Law.pr_eq, Law.ex_bind, Law.ex_map, ex_views typical.gen_lt]
  refine Law.ex_le_const _ fun s => Law.ex_le_const _ fun c => Law.ex_le_const _ fun ρ => Law.ex_le_const _ fun ρ' =>
    Law.ex_le_const_support _ fun a ha => Law.ex_le_const_support _ fun b hb => (ite_eq_right (not_not.2 ?_)).le
  exact (output_bob typical ha hb ..).trans (by cases c <;> rfl)

/-! ## Key agreement -/

theorem keys_agree (typical : Typical service O) : (((real O κ).outputs [] []).pr fun k => k.1 ≠ k.2) ≤ 0 := by
  simp only [Protocol.outputs, Law.pr_eq, Law.ex_map, ex_views typical.gen_lt]
  exact Law.ex_le_const _ fun ρ => Law.ex_le_const _ fun ρ' => Law.ex_le_const_support _ fun a ha =>
    Law.ex_le_const_support _ fun b hb =>
      (ite_eq_right (not_not.2 ((output_alice a [] ρ _).trans (output_bob typical ha hb [] ρ' (offer [] ρ)).symm))).le

variable (O κ) in
/-- The law of the transcript on the inputs `i`. -/
def overheard (i : Inputs) : Law (List BitString) :=
  ((randomKey κ).prod (randomKey κ)).map fun k => heard O κ (side k) i

theorem pr_messages (typical : Typical service O) (e : List BitString → Bool) (p : Party) (i : Inputs) :
    (((real O κ).viewOf p i.strings).pr fun v => e v.messages = true) = (overheard O κ i).pr (e · = true) := by
  simp only [Protocol.viewOf, overheard, Law.pr_eq, Law.ex_map, Law.ex_prod, ex_views typical.gen_lt]
  exact Eq.trans (Law.ex_congr _ fun _ => Eq.trans (by cases p <;> rfl) ((spareTape κ).ex_const _)) (Law.ex_const _ _)

/-- Without inputs, the key is Alice's first bit, and Bob chooses it. -/
theorem pr_guess_key (typical : Typical service O) (e : List BitString → Bool) :
    (((real O κ).views [] []).pr fun v => e v.2.messages = (real O κ).output bob v.2) =
      (unif Bool).ex fun key => (overheard O κ ((key, false), false)).pr (e · = key) := by
  simp only [overheard, Law.pr_eq, Law.ex_map, Law.ex_prod, ex_views typical.gen_lt]
  refine (ex_randomString_succ (publicBits κ) _).trans (Law.ex_congr _ fun key =>
    Eq.trans (Law.ex_congr _ fun ρ => Eq.trans (Law.ex_congr _ fun ρ' => ?_) (Law.ex_const _ _)) (Law.ex_const _ _))
  refine Law.ex_congr_support _ fun a ha => Law.ex_congr_support _ fun b hb => ?_
  simp only [output_bob typical ha hb [] ρ']
  rfl

/-- An eavesdropper cannot tell whether Bob took the key, and if he did not, then even he knows nothing about it. This
is the argument of Section 5.2 that OT gives key agreement. -/
theorem agreementFailure_le (typical : Typical service O) {eve : Law (List BitString → Bool)}
    (h : Private (real O κ) (eve.map fun e v => e v.messages) ε) : (real O κ).agreementFailure eve ≤ 2 * ε := by
  refine max_le ((keys_agree typical).trans (by linarith [h.nonneg])) ?_
  have declines := h alice ((true, false), false) ((true, false), true) (by decide)
  have flips := h bob ((true, false), true) ((false, false), true) (by decide)
  have takes := h alice ((false, false), true) ((false, false), false) (by decide)
  simp only [acceptance, Law.ex_map, pr_messages typical] at declines flips takes
  simp only [guessingAdvantage, Law.pr_map, pr_guess_key typical, ex_unif_bool, pr_bit_false, Law.ex_div_const,
    Law.ex_add, Law.ex_sub, Law.ex_const]
  linarith [h.nonneg]

end EvaluationWithoutOT.Sanity
