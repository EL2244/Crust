import SemiHonest.Deterministic.Learner.Independence
import SemiHonest.Background.Cheap

/-!
# Cut and paste

**Lemma 8.7.** If no test tells the inputs `(x, y)` from `(x, y')` or from `(x', y)`, then Alice cannot tell `(x', y)` from
`(x', y')`. For, given the learner's findings, she knows no more about Bob's choice than the learner does; and what the learner
knows is open to a test.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Cryptography

/-- Cut and paste, for any experiment in which the second party's option can be guessed. -/
theorem Guessable.paste {K A B : Type} {π : Bool → Bool → Law (K × A × B)} {guess : K → Law (Bool × B)} {ξ d d' : ℝ}
    (h : Guessable ξ π guess) (W : A → Prop)
    (other : ∀ g : K → ℝ, (∀ σ, g σ ∈ unitInterval) → |(π false false).ex (g ·.1) - (π false true).ex (g ·.1)| ≤ d)
    (own : ∀ g : K → ℝ, (∀ σ, g σ ∈ unitInterval) → |(π false false).ex (g ·.1) - (π true false).ex (g ·.1)| ≤ d') :
    (π true false).pr (W ·.2.1) - (π true true).pr (W ·.2.1) ≤ d + d' + 6 * ξ := by
  let β (y : Bool) (σ : K) := (guess σ).pr (·.1 = y)
  have β_nonneg (y σ) : 0 ≤ β y σ := Law.pr_nonneg _ _
  -- Does the learner favour the first option, and by what share of that option's probability?
  let favours (σ : K) : ℝ := if β true σ < β false σ then 1 else 0
  let share (σ : K) : ℝ := if β true σ < β false σ then (β false σ - β true σ) / β false σ else 0
  let event (a : A) : ℝ := if W a then 1 else 0
  have favours_mem (σ) : favours σ ∈ unitInterval := by simp only [favours]; split_ifs <;> simp
  have event_mem (a) : event a ∈ unitInterval := by simp only [event]; split_ifs <;> simp
  have share_mem (σ) : share σ ∈ unitInterval := by
    simp only [share]
    split_ifs with lt
    · exact unitInterval.div_mem (by linarith) (β_nonneg false σ) (by linarith [β_nonneg true σ])
    · exact unitInterval.zero_mem
  have share_eq (σ) : β false σ * share σ + β true σ * favours σ = β false σ * favours σ := by
    simp only [share, favours]
    split_ifs with lt
    · rw [mul_div_cancel₀ _ ((β_nonneg true σ).trans_lt lt).ne']; ring
    · ring
  have event_le (σ a) : β false σ * event a ≤ β false σ * share σ + β true σ * event a := by
    have := share_eq σ
    simp only [favours, event] at this ⊢
    split_ifs at this ⊢ <;> linarith
  have first := sum_le_sum fun y (_ : y ∈ univ) => (π true y).ex_mono fun w => event_le w.1 w.2.1
  have second := sum_congr (rfl (a := univ)) fun y _ => (π false y).ex_congr fun w => share_eq w.1
  simp only [Law.ex_add, sum_add_distrib] at first second
  have e₀ := abs_le.1 (h.option true false (fun _ => event) fun _ => event_mem)
  have e₁ := abs_le.1 (h.option true true (fun _ => event) fun _ => event_mem)
  have s₁ := abs_le.1 (h.option true false (fun σ _ => share σ) fun σ _ => share_mem σ)
  have s₀ := abs_le.1 (h.option false false (fun σ _ => share σ) fun σ _ => share_mem σ)
  have f₀ := abs_le.1 (h.option false false (fun σ _ => favours σ) fun σ _ => favours_mem σ)
  have f₁ := abs_le.1 (h.option false true (fun σ _ => favours σ) fun σ _ => favours_mem σ)
  have := abs_le.1 (other favours favours_mem)
  have := abs_le.1 (own share share_mem)
  change (π true false).ex (event ·.2.1) - (π true true).ex (event ·.2.1) ≤ _
  simp only [β] at first second
  linarith

variable {Z V S M α : Type}

/-- No test with `Q` queries tells the two experiments apart, from their messages and oracles, with advantage above `d`. -/
def Alike (Q : ℕ) (d : ℝ) (π π' : Law (Play Z V S M)) : Prop :=
  ∀ g : List M → (Z → V) → ℝ, (∀ h, CheapTest Q (g h)) →
    |(π.ex fun w => g w.messages w.oracle) - π'.ex fun w => g w.messages w.oracle| ≤ d

variable [Fintype Z] [Finite V] [Nonempty V] {C : Conversation Z V S M} {k t Q : ℕ}

/-- **Lemma 8.7.** The event `W` is about what the party `i` computes after `t` messages. -/
theorem cut_and_paste (few : C.QueriesAtMost k) {next : List M → S → QueryAlg Z V α}
    (few' : ∀ h a H, #((next h a).asked H).toFinset ≤ k) (hk : 1 ≤ k) (large : learnerCost k t (1 / 4000) ≤ Q)
    {i : Bool} {μ₀ μ₁ ν₀ ν₁ : Law S} {d d' : ℝ} (other : Alike Q d (play C i μ₀ ν₀ t) (play C i μ₀ ν₁ t))
    (own : Alike Q d' (play C i μ₀ ν₀ t) (play C i μ₁ ν₀ t)) (W : α → Prop) :
    ((play C i μ₁ ν₀ t).pr fun w => W ((next w.messages w.own).run w.oracle)) -
      ((play C i μ₁ ν₁ t).pr fun w => W ((next w.messages w.own).run w.oracle)) ≤ d + d' + 1 / 40 := by
  obtain ⟨learn, guess, cheap, guessable⟩ :=
    exists_guessable i few few' hk (by norm_num) (by norm_num) large (cond · μ₁ μ₀) (cond · ν₁ ν₀)
  have test (g : List M × Table Z V → ℝ) (bounds : ∀ σ, g σ ∈ unitInterval) (h : List M) :
      CheapTest Q fun H => g (h, learn h H) :=
    CheapTest.after (n := 0) (cheap h) fun σ => .const (bounds (h, σ)).1 (bounds (h, σ)).2
  have := guessable.paste (d := d) (d' := d') (W ·.2.1)
    (fun g bounds => by simpa [parts] using other _ (test g bounds))
    (fun g bounds => by simpa [parts] using own _ (test g bounds))
  simp only [parts, Law.pr_bind, Law.pr_map, Bool.cond_true, Bool.cond_false, Fintype.card_bool, Nat.cast_ofNat] at this
  simp only [Law.pr, Law.ex_const] at this ⊢
  linarith

end SemiHonest.Deterministic
