import SemiHonest.Deterministic.Learner.Independence
import SemiHonest.Background.Cheap

/-!
# Changing Bob's input

**Lemma 8.8.** Suppose that Bob, with the input `y`, cannot tell `x` from `x'`. He can run the learner, drop his view, and go on
from the learner's guess at a view with a random input. In this way he reproduces the runs against a random input, provided that
the learner finds them plausible for `y`. So on those runs no test can tell `x` from `x'`.

Bob's two options are `false` for the input `y` and `true` for a random input.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Cryptography

section Options
variable {I K A B : Type} {π : I → Bool → Law (K × A × B)} {ξ θ : ℝ} (guess : K → Law (Bool × B))

/-- The learner gives the option `false` a probability of at least `θ`. -/
def plausible (θ : ℝ) (σ : K) : ℝ := if θ ≤ (guess σ).pr (·.1 = false) then 1 else 0

/-- Bob goes on with this probability, which cancels the bias of the learner's findings towards his real option. -/
def goOn (θ : ℝ) (σ : K) : ℝ := plausible guess θ σ * (θ / (guess σ).pr (·.1 = false))

theorem plausible_mem (σ : K) : plausible guess θ σ ∈ unitInterval := by
  unfold plausible; split_ifs <;> simp

theorem goOn_mem (pos : 0 < θ) (σ : K) : goOn guess θ σ ∈ unitInterval := by
  unfold goOn plausible
  split_ifs with le
  · rw [one_mul]; exact unitInterval.div_mem pos.le (pos.le.trans le) le
  · simp

variable {guess}

/-- Runs with the option `false` are almost all plausible for it. -/
theorem Guessable.implausible_le (h : Guessable ξ π guess) (pos : 0 < θ) (x : I) :
    ((π x false).ex fun w => 1 - plausible guess θ w.1) ≤ 2 * θ + ξ := by
  have near := abs_le.1 (h.option x false (fun σ _ => 1 - plausible guess θ σ) fun σ _ =>
    Set.Icc.one_sub_mem (plausible_mem guess σ))
  have small (y) : ((π x y).ex fun w => (guess w.1).pr (·.1 = false) * (1 - plausible guess θ w.1)) ≤ θ :=
    Law.ex_le_const _ fun w => by unfold plausible; split_ifs <;> linarith
  rw [Fintype.sum_bool] at near
  linarith [small false, small true]

/-- With the option `false`, Bob reproduces a share `θ` of the plausible runs with the option `true`. -/
theorem Guessable.reproduces (h : Guessable ξ π guess) (pos : 0 < θ) (le_one : θ ≤ 1) (x : I) (φ : A → B → ℝ)
    (bounds : ∀ a b, φ a b ∈ unitInterval) :
    |((π x false).ex fun w => goOn guess θ w.1 * (guess w.1).ex fun v => if v.1 = true then φ w.2.1 v.2 else 0) -
      θ * (π x true).ex fun w => plausible guess θ w.1 * φ w.2.1 w.2.2| ≤ 2 * ξ := by
  have unbiased (σ) (c : ℝ) : (guess σ).pr (·.1 = false) * (goOn guess θ σ * c) = θ * (plausible guess θ σ * c) := by
    unfold goOn plausible
    split_ifs with le
    · have := (pos.trans_le le).ne'; field_simp
    · ring
  have dropped := h.option x false (fun σ a => goOn guess θ σ * (guess σ).ex fun v => if v.1 = true then φ a v.2 else 0)
    fun σ a => unitInterval.mul_mem (goOn_mem guess pos σ)
      ⟨Law.ex_nonneg _ _ fun v => by split_ifs; exacts [(bounds _ _).1, le_rfl],
        Law.ex_le_const _ fun v => by split_ifs; exacts [(bounds _ _).2, zero_le_one]⟩
  have guessed := h x true (fun σ a b => θ * (plausible guess θ σ * φ a b))
    fun σ a b => unitInterval.mul_mem ⟨pos.le, le_one⟩ (unitInterval.mul_mem (plausible_mem guess σ) (bounds a b))
  have factor (c : Prop) [Decidable c] (a b : ℝ) : (if c then a * b else 0) = a * if c then b else 0 := by simp
  simp only [unbiased, factor, Law.ex_const_mul] at dropped guessed
  rw [abs_le] at dropped guessed ⊢
  constructor <;> linarith

end Options

variable {Z V S M : Type} [Nonempty V] {C : Conversation Z V S M} {k t Q s : ℕ} {η : ℝ}

/-- A party can work out which queries it has asked. -/
theorem hasQueries_queries (few : C.QueriesAtMost k) (i : Bool) (a : S) (h : List M) : HasQueries (C.queries i a h) k := by
  obtain ⟨A, same⟩ : ∃ A : QueryAlg Z V Unit, ∀ H, (A.asked H).toFinset = C.queries i a h H := by
    induction h using List.reverseRec with
    | nil => exact ⟨.ret (), by simp⟩
    | append_singleton h m ih =>
      obtain ⟨A, same⟩ := ih
      by_cases turn : speaker h.length = i
      · exact ⟨A.bind fun _ => (C.next a h).map fun _ => (), fun H => by ext; simp [C.mem_queries_snoc, ← same, turn]⟩
      · exact ⟨A, fun H => by rw [C.queries_snoc_of_ne _ _ _ _ _ turn, same]⟩
  exact ((hasQueries_of_card_le (A := A.withTrace) fun H => by simpa [same] using few i a h H).map
    fun r => (r.2.map Prod.fst).toFinset).congr (by simp [same])

variable [Finite V]

/-- A test can be run against an oracle some of whose answers have been replaced by known ones. -/
theorem cheapTest_overwrite {g : (Z → V) → ℝ} (cheap : CheapTest s g) (f : Z → V → V) :
    CheapTest s fun H : Z → V => g fun z => f z (H z) :=
  (cheap.comp (C := fun H z => f z (H z)) fun z => (HasQueries.query z).map (f z)).mono (by simp)

/-- **Lemma 8.8.** The sender of message `t` draws its secret from `μ` or `μ'`, which a receiver with a secret from `ν` cannot
tell apart. The secrets for random inputs come from `ρ` and `υ`. -/
theorem change_input [Fintype Z] (few : C.QueriesAtMost k) (hk : 1 ≤ k) (pos : 0 < η) (le_one : η ≤ 1)
    (large : learnerCost k t (η ^ 2 / 120) ≤ Q) (μ μ' ρ ν υ : Law S)
    (privacy : ∀ D : S → List M → (Z → V) → ℝ, (∀ b h, CheapTest (Q + (k + (k + s))) (D b h)) →
      |((play C (speaker t) μ ν (t + 1)).ex fun w => D w.other w.messages w.oracle) -
        (play C (speaker t) μ' ν (t + 1)).ex fun w => D w.other w.messages w.oracle| ≤ η ^ 2 / 10) :
    ∃ A : List M → (Z → V) → ℝ, (∀ h, CheapTest Q (A h)) ∧ (∀ h H, A h H = 0 ∨ A h H = 1) ∧
      ((play C (speaker t) ρ ν t).ex fun w => 1 - A w.messages w.oracle) ≤ η ∧
      ∀ g : List M → (Z → V) → ℝ, (∀ h, CheapTest s (g h)) →
        |((play C (speaker t) μ υ (t + 2)).ex fun w => A (w.messages.take t) w.oracle * g w.messages w.oracle) -
          (play C (speaker t) μ' υ (t + 2)).ex fun w => A (w.messages.take t) w.oracle * g w.messages w.oracle| ≤ η := by
  obtain ⟨learn, guess, cheap, guessable⟩ := exists_guessable (speaker t) (next := fun h a => (C.next a h).map (h ++ [·])) few
    (by simpa using few.one_message) hk (by positivity) (by nlinarith) large
    (fun x : Option Bool => x.elim ρ (cond · μ' μ)) (cond · υ ν)
  rw [show 2 * (Fintype.card (Option Bool) : ℝ) * (η ^ 2 / 120) = η ^ 2 / 20 by simp; ring] at guessable
  have third : 0 < η / 3 := by positivity
  refine ⟨fun h H => plausible guess (η / 3) (h, learn h H), fun h => ?_, fun h H => ?_, ?_, fun g test => ?_⟩
  · exact CheapTest.after (n := 0) (cheap h) fun σ => .const (plausible_mem guess (h, σ)).1 (plausible_mem guess (h, σ)).2
  · simp only [plausible]; split_ifs <;> simp
  · have := guessable.implausible_le third none
    simp only [parts, Law.ex_bind, Law.ex_map, Law.ex_const] at this
    exact this.trans (by nlinarith)
  -- From the messages `h` and the guessed view `v`, the receiver replies and runs the test.
  let reply (h : List M) (H : Z → V) (v : S × Table Z V) : ℝ :=
    g (h ++ [(C.next v.1 h).run fun z => (v.2 z).getD (H z)]) fun z => (v.2 z).getD (H z)
  let D (b : S) (h : List M) (H : Z → V) : ℝ := (learn (h.take t) H).law.ex fun G =>
    goOn guess (η / 3) (h.take t, learn (h.take t) H) * (guess (h.take t, learn (h.take t) H)).ex fun v =>
      if v.1 = true then reply h ((C.queries (!speaker t) b (h.take t) H).piecewise G H) v.2 else 0
  have cheap_reply (h v) : CheapTest (k + s) (reply h · v) :=
    cheapTest_overwrite (.after (hasQueries_of_card_le (few.one_message h v.1)) fun m => test (h ++ [m]))
      fun z => (v.2 z).getD
  have cheap_rest (h) (σ : Table Z V) (E : Finset Z) (G) : CheapTest (k + s) fun H =>
      goOn guess (η / 3) (h.take t, σ) * (guess (h.take t, σ)).ex fun v =>
        if v.1 = true then reply h (E.piecewise G H) v.2 else 0 := by
    refine ((CheapTest.const (n := 0) (goOn_mem guess third _).1 (goOn_mem guess third _).2).mul
      (.mix (n := k + s) _ fun v => ?_)).mono (by omega)
    split_ifs
    exacts [cheapTest_overwrite (cheap_reply h v.2) fun z c => if z ∈ E then G z else c, .const le_rfl zero_le_one]
  have alike := privacy D fun b h => CheapTest.after (cheap (h.take t)) fun σ =>
    CheapTest.after (hasQueries_queries few (!speaker t) b (h.take t)) fun E => .mix σ.law (cheap_rest h σ E)
  -- With the real view in place of the guess, the oracle and the reply are the real ones.
  have restore (E : Finset Z) (H G : Z → V) (z) : (Table.of H E z).getD (E.piecewise G H z) = H z := by
    by_cases hz : z ∈ E <;> simp [Table.of, hz]
  have reproduces (x : Bool) :
      |((play C (speaker t) (cond x μ' μ) ν (t + 1)).ex fun w => D w.other w.messages w.oracle) -
        η / 3 * (play C (speaker t) (cond x μ' μ) υ (t + 2)).ex fun w =>
          plausible guess (η / 3) (w.messages.take t, learn (w.messages.take t) w.oracle) * g w.messages w.oracle| ≤
        2 * (η ^ 2 / 20) := by
    have := guessable.reproduces third (by linarith) (some x) (fun a => reply a.2.1 a.2.2)
      fun _ _ => ⟨(test _).nonneg _, (test _).le_one _⟩
    simp only [play, D, Law.ex_bind, Law.ex_map, C.take_history _ _ _ _ (Nat.le_add_right t _)]
    simpa [play, parts, reply, Conversation.view, Conversation.history, restore] using this
  have h₀ := reproduces false
  have h₁ := reproduces true
  simp only [Bool.cond_true, Bool.cond_false] at h₀ h₁
  rw [abs_le] at alike h₀ h₁ ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ third <;> nlinarith

end SemiHonest.Deterministic
