import EkexMemory.Dialogue.Verdict

/-!
# The short messages of a run

If Alice decodes correctly, the short messages can be drawn in two independent parts. One is the values xₜ, yₜ of the forms,
which are uniform. The other is a *script*, which lists the endings, Bob's bits `g` and the errors, and fixes Bob's verdict. The
messages are linear in the values and the errors. On agreeing runs the script has the same law for both bits.
-/

noncomputable section
namespace EkexMemory
open Dialogue

/-- A dialogue without its true values: the bit it is about, Bob's first message, and the errors of its numbers. -/
structure Line (F : Type) where
  v : Bool
  g : Bool
  errors : ℕ → F

variable {F : Type} [Field F]

/-- The dialogues that a script gives, for the values `N` of the forms. -/
def recite (M : ℕ) (N : Fin 8 → Numbers F) (s : Dialogues 8 (Line F)) : Dialogues 8 (Bool × List F) := fun i =>
  (s i).map fun d => (spoken (form M i) d.1.v d.1.g (N i) d.1.errors, d.2)

theorem Odds.sum_initial (a : Bool) (f : Evidence → ℝ) : ∑ e, initial a e * f e = f .nothing := by
  simp [Evidence.sum_eq, initial]

variable [Fintype F] (S : Strategy 8) (M : ℕ) (a : Bool)

def lineTalk (f : Form) (a b : Bool) : Talk (Line F) := fun Q asks =>
  (Q.endings (accident F) a asks).bind fun d => (errorsGiven f Q d).map fun ε => (⟨Q.v, Q.v ^^ f.j ^^ asks ^^ b, ε⟩, d)

variable (F) in
/-- The script of a run and Bob's bit, given Alice's bit `a` and Bob's bits `b`. -/
def script (b : Fin 8 → Bool) : Law (Dialogues 8 (Line F) × Option Bool) :=
  S.play (accident F) (fun i => lineTalk (form M i) a (b i)) .initial .nothing

/-- The verdict does not depend on Bob's bits. -/
theorem pr_script (b : Fin 8 → Bool) (x : Bool) : (script F S M a b).pr (·.2 = some x) = S.keeps (accident F) a x .initial := by
  refine (Odds.sum_initial a _).symm.trans (S.sum_pr_verdict (accident_mem F) _ (fun i Q asks => ?_) Odds.nonneg_initial x)
  ext φ
  simp [lineTalk]

/-- **On agreeing runs, the script has the same law for both bits.** -/
theorem script_hides (ψ : Dialogues 8 (Line F) → ℝ) :
    ((unif (Fin 8 → Bool)).bind (script F S M a)).ex (fun s => if s.2 = some a then ψ s.1 else 0) =
      ((unif (Fin 8 → Bool)).bind (script F S M false)).ex fun s => if s.2 = some false then ψ s.1 else 0 := by
  -- Bob's uniform bit for the form hides whether he asks.
  let messages (i : Fin 8) (Q : Topic) (d : Ending) : Law (Line F) :=
    (unif Bool).bind fun g => (errorsGiven (form M i) Q d).map fun ε => ⟨Q.v, g, ε⟩
  have padded (a : Bool) : (unif (Fin 8 → Bool)).bind (script F S M a) =
      S.play (accident F) (fun i => Strategy.showingOnlyEnding (accident F) a (messages i)) .initial .nothing := by
    rw [unif_fun]
    refine (S.play_bind _ (fun i => lineTalk (form M i) a) _ _).symm.trans (congrArg (S.play _ · _ _) ?_)
    ext i Q asks φ
    simp only [lineTalk, Strategy.showingOnlyEnding, messages, Law.ex_bind, Law.ex_map]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun d => ?_
    cases (Q.v ^^ (form M i).j ^^ asks) <;> simp [ex_unif_bool, add_comm]
  obtain ⟨mean, h⟩ := S.hides (accident_mem F) messages Odds.nonneg_initial ψ
  simp only [Odds.sum_initial] at h
  rw [padded, padded, h, h]

theorem pr_script_hides (E : Dialogues 8 (Line F) → Prop) :
    ((unif (Fin 8 → Bool)).bind (script F S M a)).pr (fun s => E s.1 ∧ s.2 = some a) =
      ((unif (Fin 8 → Bool)).bind (script F S M false)).pr fun s => E s.1 ∧ s.2 = some false := by
  classical
  rw [Law.pr_eq, Law.pr_eq]
  simpa only [← ite_and, and_comm] using script_hides S M a fun s => if E s then 1 else 0

variable (F) in
/-- The parties agree equally often on both bits. -/
theorem keeps_self : S.keeps (accident F) a a .initial = S.keeps (accident F) false false .initial := by
  have := script_hides (F := F) S 0 a fun _ => 1
  simp only [← Law.pr_eq, Law.pr_bind, pr_script, Law.ex_const] at this
  exact_mod_cast this

variable (F) in
/-- The script of a run on which the parties agree. -/
def agreeingScript : Law (Dialogues 8 (Line F)) :=
  (((unif (Fin 8 → Bool)).bind (script F S M false)).cond (·.2 = some false)).map Prod.fst

/-- Hiding, in the form of a simulator that does not know the bit. -/
theorem ex_script_agreeing (ψ : Dialogues 8 (Line F) → ℝ) :
    ((unif (Fin 8 → Bool)).bind (script F S M a)).ex (fun s => if s.2 = some a then ψ s.1 else 0) =
      S.keeps (accident F) false false .initial * (agreeingScript F S M).ex ψ := by
  rw [script_hides, ← Law.pr_mul_ex_cond]
  simp only [Law.pr_bind, pr_script, Law.ex_const]
  rfl

/-- **The values of all forms are uniform and independent**, for all bits of the parties. -/
theorem law_numbers (b : Fin 8 → Bool) :
    ((Law.pi fun i => uniformUpTo (form M i).T).bind fun drew => (Law.pi fun i => uniformUpTo (form M i).T).bind fun o =>
      law fun (first : Fin 8 → F) i => (form M i).numbers a (drew i) ⟨b i, o i⟩ (first i)) =
        Law.pi fun i => uniformNumbers (form M i).T := by
  rw [← funext fun i => (form M i).law_numbers (F := F) a (b i)]
  simp only [Law.pi_bind, ← law_pi_eq_pi]

variable [DecidableEq F] {M a}

/-- **The short messages are a script, recited with the values of the forms**, if Alice decodes correctly. This holds for all
fixed choices of the parties in the long messages. -/
theorem shortMessages_eq [NeZero (2 : F)] {A : Fin 8 → AliceKnows F} {B : Fin 8 → BobKnows F}
    (right : ∀ i, (A i).Right (form M i) a (B i)) :
    shortMessages S M a A B = (unif (Fin 8 → F)).bind fun first => (script F S M a fun i => (B i).b).map fun s =>
      (recite M (fun i => (form M i).numbers a (A i).drew (B i) (first i)) s.1, s.2) := by
  have ideal : (fun i => dialogue (form M i) a (A i) (B i)) = fun i Q asks => _ :=
    funext fun i => funext fun Q => funext (dialogue_eq_ideal (right i) Q)
  rw [shortMessages, ideal, unif_fun]
  refine (S.play_bind _ (fun i first => idealDialogue _ a (B i).b ((form M i).numbers a (A i).drew (B i) first)) _ _).trans ?_
  exact Law.bind_congr _ fun first => S.play_map (fun i => lineTalk (form M i) a (B i).b)
    (fun i l => spoken (form M i) l.v l.g ((form M i).numbers a (A i).drew (B i) (first i)) l.errors) _ _

theorem pr_shortMessages [NeZero (2 : F)] {A : Fin 8 → AliceKnows F} {B : Fin 8 → BobKnows F}
    (right : ∀ i, (A i).Right (form M i) a (B i)) (x : Bool) :
    (shortMessages S M a A B).pr (·.2 = some x) = S.keeps (accident F) a x .initial := by
  simp only [shortMessages_eq S right, Law.pr_bind, Law.pr_map, pr_script, Law.ex_const]

/-- If both parties copy, the last number differs from the uniform first one by a constant, whatever Alice has decoded. -/
theorem robust_dialogue (f : Form) (A : AliceKnows F) (B : BobKnows F) : Strategy.Robust (accident F) a (dialogue f a A B) := by
  intro Q asks
  let g := Q.v ^^ f.j ^^ asks ^^ B.b
  let sender (i : ℕ) := if aliceSends f Q.v i then alice f.T A g (a == Q.v) 0 else bob f.T B g asks
  refine ⟨law fun start => decide (exchange sender start (f.T + 1) = 0), fun same loud => ?_, fun φ => ?_⟩
  · have copies (i) : (sender i).copies = true := by simp only [sender]; split <;> simp [alice, bob, same, loud]
    have shift (start i) : exchange sender start i = start + exchange sender 0 i := by
      induction i with
      | zero => simp [exchange, copies]
      | succ i ih => simp only [exchange, copies, ite_true]; rw [ih, add_assoc]
    rw [law, Law.map_eq_coin, Law.pr_congr _ (F := (· = -exchange sender 0 (f.T + 1))), pr_unif_eq]
    · simp [accident]
    · intro start; rw [decide_eq_true_eq, shift, add_eq_zero_iff_eq_neg]
  · refine (ex_coin_rat (Q.force_nonneg a) (Q.force_le_one a) _).trans ?_
    congr 2
    simp [ending]

/-- Whatever Alice decodes, Bob rarely keeps the wrong bit. -/
theorem pr_shortMessages_wrong (A : Fin 8 → AliceKnows F) (B : Fin 8 → BobKnows F) :
    (shortMessages S M a A B).pr (·.2 = some (!a)) ≤ S.risk (accident F) a .initial .nothing :=
  S.pr_wrong_le_risk (accident_mem F) _ (fun _ => robust_dialogue _ _ _) Odds.nonneg_initial _

end EkexMemory
