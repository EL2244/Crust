import SemiHonest.Deterministic.Learner.Algorithm

/-!
# The learner of Barak and Mahmoody

**Lemma 8.6.** Given the messages and the learner's findings, Bob's view is nearly independent of everything else: Alice's
secret, whatever she computes next, and the oracle with his answers drawn afresh. The learner has also probably asked every query
that the two parties have in common.

It is used with parties who choose at random among a few *options*, and `exists_guessable` puts it in that form.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Cryptography

/-- The first messages of an execution, from the point of view of one party. -/
structure Play (Z V S M : Type) where
  own : S
  other : S
  messages : List M
  oracle : Z → V

/-- A bound on the learner's queries, for parties with `k` queries, `t` messages and the error `ξ`. -/
def learnerCost (k t : ℕ) (ξ : ℝ) : ℝ := 288 * k ^ 2 * (t + 1) ^ 3 / ξ ^ 2

theorem learnerCost_le {k t : ℕ} {ξ Λ : ℝ} (two : 2 ≤ Λ) (short : t + 1 ≤ 2 * Λ) (pos : 0 < ξ) (small : 1 / ξ ≤ Λ ^ 12) :
    learnerCost k t ξ ≤ k ^ 2 * Λ ^ 39 :=
  calc learnerCost k t ξ = k ^ 2 * (288 * (t + 1) ^ 3 * (1 / ξ) ^ 2) := by unfold learnerCost; field_simp
    _ ≤ k ^ 2 * (2 ^ 9 * (2 * Λ) ^ 3 * (Λ ^ 12) ^ 2) := by gcongr; norm_num
    _ ≤ k ^ 2 * (Λ ^ 9 * (Λ * Λ) ^ 3 * (Λ ^ 12) ^ 2) := by gcongr
    _ = _ := by ring

variable {Z V S M α : Type} [Fintype Z] [Finite V] [Nonempty V] (C : Conversation Z V S M) (i : Bool)

/-- The first `t` messages, when the party `i` draws its secret from `μ` and the other party draws from `ν`. -/
def play (μ ν : Law S) (t : ℕ) : Law (Play Z V S M) :=
  μ.bind fun a => ν.bind fun b => (unif (Z → V)).map fun H => ⟨a, b, C.history i a b H t, H⟩

theorem ex_play_swap (μ ν : Law S) (t : ℕ) (φ : Play Z V S M → ℝ) :
    (play C (!i) ν μ t).ex φ = (play C i μ ν t).ex fun w => φ ⟨w.other, w.own, w.messages, w.oracle⟩ := by
  simp only [play, Law.ex_bind, Law.ex_map, C.history_swap]
  exact Law.ex_comm _ _ _

theorem ex_play_take (μ ν : Law S) {t t' : ℕ} (le : t ≤ t') (φ : Play Z V S M → ℝ) :
    (play C i μ ν t).ex φ = (play C i μ ν t').ex fun w => φ ⟨w.own, w.other, w.messages.take t, w.oracle⟩ := by
  simp only [play, Law.ex_bind, Law.ex_map, C.take_history _ _ _ _ le]

/-- Split an execution into three parts: what the learner knows; the secret of the party `i`, the result of its next
computation, and the oracle with the other party's private answers drawn afresh; and the other party's view. -/
def parts (learn : List M → (Z → V) → Table Z V) (next : List M → S → QueryAlg Z V α) (w : Play Z V S M) :
    Law ((List M × Table Z V) × (S × α × (Z → V)) × (S × Table Z V)) :=
  (learn w.messages w.oracle).law.map fun G =>
    ((w.messages, learn w.messages w.oracle),
      (w.own, (next w.messages w.own).run w.oracle, (C.queries (!i) w.other w.messages w.oracle).piecewise G w.oracle),
      C.view (!i) w.other w.messages w.oracle)

variable {C} {k t Q : ℕ} {ξ : ℝ} {next : List M → S → QueryAlg Z V α}

/-- The other party's view can be replaced by the learner's guess. -/
theorem Learner.Fits.close {L : Learner Z V S M} (fits : L.Fits k) (enough : 1 ≤ L.q ^ 2 * L.budget)
    (few : ∀ h a H, #((next h a).asked H).toFinset ≤ k) :
    let π := (play L.toConversation i (L.secret i) (L.secret !i) t).bind (parts L.toConversation i (L.learn t) next)
    Close ((t + 2) * (6 * k * L.q)) π (π.bind fun x => (L.guess (!i) x.1.1 x.1.2).map fun v => (x.1, x.2.1, v)) := by
  intro π
  refine close_of_pr_le fun E => ?_
  let ψ (h σ x v) : ℝ := if E ((h, σ), x, v) then 1 else 0
  have h0 (h σ x v) : 0 ≤ ψ h σ x v := by simp only [ψ]; split_ifs <;> norm_num
  have h1 (h σ x v) : ψ h σ x v ≤ 1 := by simp only [ψ]; split_ifs <;> norm_num
  let gap (h) (σ : Table Z V) (ω : Outcome Z V S) : ℝ := σ.law.ex fun G =>
    let x := (ω.2 i, (next h (ω.2 i)).run ω.1, (L.asked (!i) h ω).piecewise G ω.1)
    ψ h σ x (L.view (!i) (ω.2 !i) h ω.1) - (L.guess (!i) h σ).ex (ψ h σ x)
  have difference : π.pr E - (π.bind fun x => (L.guess (!i) x.1.1 x.1.2).map fun v => (x.1, x.2.1, v)).pr E =
      (L.world .empty).ex fun ω => gap (L.transcript t ω) (L.found t ω) ω := by
    refine (Law.ex_sub π _ _).symm.trans ?_
    simp only [Learner.world, Law.ex_prod', Table.law_empty, Learner.found, L.transcript_eq i]
    exact (ex_pi_bool L.secret i _).symm
  have success := L.ex_le_of_states (n := t) (c := 8 * k * L.q) (L.reveals_learn t)
    (fun h σ ω => if L.Light h σ ∧ L.StayApart i (next h) h σ ω then gap h σ ω else 0) fun h σ => by
      by_cases light : L.Light h σ
      · simpa only [light, ite_true, ite_and] using light.ex_sub_guess_le i fits (few h) (h0 h σ) (h1 h σ)
      · simp only [light, false_and, ite_false, ite_self, Law.ex_const]
        positivity [fits.pos]
  have failure := (fits.pr_not_stayApart_le (n := t) i few).trans (add_le_add (fits.pr_fails_le enough t) le_rfl)
  have both := add_le_add success failure
  rw [Law.pr_eq, ← Law.ex_add] at both
  rw [← sub_le_iff_le_add', difference]
  refine le_trans (Law.ex_mono _ fun ω => ?_) (both.trans (by linarith))
  split_ifs
  · exact (add_zero _).ge
  · exact Law.ex_le_const _ fun G => (sub_le_sub (h1 _ _ _ _) (Law.ex_nonneg _ _ (h0 _ _ _))).trans (by norm_num)

/-- The learner probably knows every query that the parties have in common. -/
theorem Learner.Fits.caught {L : Learner Z V S M} (fits : L.Fits k) (enough : 1 ≤ L.q ^ 2 * L.budget)
    (few : ∀ h a H, #((next h a).asked H).toFinset ≤ k) :
    ((play L.toConversation i (L.secret i) (L.secret !i) t).pr fun w =>
      ¬L.extended i (next w.messages) w.messages w.own w.oracle ∩ L.queries (!i) w.other w.messages w.oracle ⊆
        (L.learn t w.messages w.oracle).dom) ≤ t * (6 * k * L.q) + 4 * k * L.q := by
  refine le_trans (le_of_eq ?_) ((Law.pr_mono _ fun ω => mt And.right).trans
    ((fits.pr_not_stayApart_le (n := t) i few).trans (add_le_add (fits.pr_fails_le enough t) le_rfl)))
  simp only [Law.pr, Learner.world, Law.ex_prod', Table.law_empty, Learner.found, L.transcript_eq i, Learner.StayApart, play,
    Law.ex_bind, Law.ex_map]
  rw [← ex_pi_bool L.secret i]
  congr!

/-- **Lemma 8.6.** The learner asks at most `Q` queries and records their answers. It probably finds every query that the party `i`,
which goes on to run `next`, has in common with the other party (ii), whose view can be replaced by a guess (i). -/
theorem exists_learner (few : C.QueriesAtMost k) (few' : ∀ h a H, #((next h a).asked H).toFinset ≤ k) (hk : 1 ≤ k)
    (pos : 0 < ξ) (le_one : ξ ≤ 1) (large : learnerCost k t ξ ≤ Q) (μ ν : Law S) :
    ∃ (learn : List M → (Z → V) → Table Z V) (guess : List M × Table Z V → Law (S × Table Z V)),
      (∀ h, HasQueries (learn h) Q) ∧ (∀ h H, (learn h H).Agrees H) ∧
      ((play C i μ ν t).pr fun w => ¬(C.queries i w.own w.messages w.oracle ∪ ((next w.messages w.own).asked w.oracle).toFinset) ∩
        C.queries (!i) w.other w.messages w.oracle ⊆ (learn w.messages w.oracle).dom) ≤ ξ ∧
      let π := (play C i μ ν t).bind (parts C i learn next)
      Close ξ π (π.bind fun x => (guess x.1).map fun v => (x.1, x.2.1, v)) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0 : ℝ) ≤ t := by positivity
  obtain ⟨q, hq, rfl⟩ : ∃ q, 0 < q ∧ ξ = 12 * k * (t + 1) * q :=
    ⟨ξ / (12 * k * (t + 1)), by positivity, by field_simp⟩
  have kq : q ≤ k * q := le_mul_of_one_le_left hq.le hk
  have tkq := mul_nonneg ht (hq.le.trans kq)
  let L : Learner Z V S M := ⟨C, fun j => if j = i then μ else ν, q, ⌈1 / q ^ 2⌉₊⟩
  have fits : L.Fits k := ⟨few, hq, show 8 * k * q ≤ 1 by nlinarith⟩
  have enough : 1 ≤ L.q ^ 2 * L.budget := by rw [mul_comm, ← div_le_iff₀ (pow_pos hq 2)]; exact Nat.le_ceil _
  have close := fits.close i (t := t) enough few'
  have caught := fits.caught i (t := t) enough few'
  rw [show L.secret i = μ from ite_eq_left rfl, show L.secret (!i) = ν from ite_eq_right (by simp)] at close caught
  refine ⟨L.learn t, fun x => L.guess (!i) x.1 x.2, fun h => (L.hasQueries_learn t h).mono ?_, L.agrees_learn t,
    caught.trans (by nlinarith), Close.mono close (by nlinarith)⟩
  have one : 1 ≤ 1 / q ^ 2 := by rw [le_div_iff₀ (pow_pos hq 2), one_mul]; exact pow_le_one₀ hq.le (by nlinarith)
  have budget : (L.budget : ℝ) ≤ 2 * (1 / q ^ 2) := Nat.ceil_le_two_mul (by linarith)
  have cost : learnerCost k t (12 * k * (t + 1) * q) = (t + 1) * (2 * (1 / q ^ 2)) := by unfold learnerCost; field_simp; ring
  have : (t : ℝ) * L.budget ≤ Q := by grw [budget, ← large, cost]; linarith
  exact_mod_cast this

/-! ## Parties with options -/

/-- One party chooses an option `x`, the other chooses one of two options `y`, and `π x y` is the law of the three parts. From its
own part the learner guesses the second party's option and view. A guess of the option `y`, made against either real option,
is as good as a real view with the option `y`. -/
def Guessable {I K A B : Type} (ξ : ℝ) (π : I → Bool → Law (K × A × B)) (guess : K → Law (Bool × B)) : Prop :=
  ∀ x y (g : K → A → B → ℝ), (∀ σ a b, g σ a b ∈ unitInterval) →
    |((π x y).ex fun w => g w.1 w.2.1 w.2.2) -
      ∑ y', (π x y').ex fun w => (guess w.1).ex fun v => if v.1 = y then g w.1 w.2.1 v.2 else 0| ≤ ξ

/-- Equation (8.1): given the learner's part, the second party's option is nearly independent of the first party's part. -/
theorem Guessable.option {I K A B : Type} {π : I → Bool → Law (K × A × B)} {guess : K → Law (Bool × B)}
    (h : Guessable ξ π guess) (x y) (g : K → A → ℝ) (bounds : ∀ σ a, g σ a ∈ unitInterval) :
    |((π x y).ex fun w => g w.1 w.2.1) - ∑ y', (π x y').ex fun w => (guess w.1).pr (·.1 = y) * g w.1 w.2.1| ≤ ξ := by
  simpa only [Law.ex_ite, mul_zero, add_zero] using h x y (fun σ a _ => g σ a) fun σ a _ => bounds σ a

theorem exists_guessable {I : Type} [Fintype I] [Nonempty I] (few : C.QueriesAtMost k)
    (few' : ∀ h a H, #((next h a).asked H).toFinset ≤ k) (hk : 1 ≤ k) (pos : 0 < ξ) (le_one : ξ ≤ 1)
    (large : learnerCost k t ξ ≤ Q) (μ : I → Law S) (ν : Bool → Law S) :
    ∃ learn guess, (∀ h, HasQueries (learn h) Q) ∧
      Guessable (2 * Fintype.card I * ξ) (fun x y => (play C i (μ x) (ν y) t).bind (parts C i learn next)) guess := by
  -- Each party chooses its option uniformly, and keeps it as part of its secret.
  obtain ⟨x₀⟩ := ‹Nonempty I›
  let C' : Conversation Z V ((I × Bool) × S) M := ⟨fun s => C.next s.2⟩
  let μ' := (unif I).bind fun x => (μ x).map fun a => ((x, false), a)
  let ν' := (unif Bool).bind fun y => (ν y).map fun b => ((x₀, y), b)
  obtain ⟨learn, guess, cheap, -, -, close⟩ := exists_learner (C := C') i (next := fun h a => next h a.2)
    (fun j a => few j a.2) (fun h a => few' h a.2) hk pos le_one large μ' ν'
  have history (a b H n) : C'.history i a b H n = C.history i a.2 b.2 H n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Conversation.history, ih]; split_ifs <;> rfl
  have mixture (φ) : ((play C' i μ' ν' t).bind (parts C' i learn fun h a => next h a.2)).ex φ =
      (unif I).ex fun x => (unif Bool).ex fun y => ((play C i (μ x) (ν y) t).bind (parts C i learn next)).ex fun w =>
        φ (w.1, (((x, false), w.2.1.1), w.2.1.2), ((x₀, y), w.2.2.1), w.2.2.2) := by
    simp only [play, μ', ν', Law.ex_bind, Law.ex_map, history]
    exact Law.ex_congr _ fun x => Law.ex_comm _ _ _
  refine ⟨learn, fun σ => (guess σ).map fun v => (v.1.1.2, v.1.2, v.2), cheap, fun x y g bounds => ?_⟩
  have near := Close.abs_ex_sub_le close
    (φ := fun w => if w.2.1.1.1.1 = x then
      if w.2.2.1.1.2 = y then g w.1 (w.2.1.1.2, w.2.1.2) (w.2.2.1.2, w.2.2.2) else 0 else 0)
    (fun w => by split_ifs; exacts [(bounds _ _ _).1, le_rfl, le_rfl])
    (fun w => by split_ifs; exacts [(bounds _ _ _).2, zero_le_one, zero_le_one])
  have pull {β : Type} (ρ : Law β) (c : Prop) [Decidable c] (f : β → ℝ) :
      (ρ.ex fun b => if c then f b else 0) = if c then ρ.ex f else 0 := by split_ifs <;> simp
  have card : (0 : ℝ) < 2 * Fintype.card I := by positivity
  rw [mixture, Law.ex_bind, mixture] at near
  simp only [Law.ex_map, pull] at near
  simp only [ex_unif, sum_ite_eq', mem_univ, ite_true, Fintype.card_bool, Nat.cast_ofNat, div_div, ← sub_div] at near
  rw [abs_div, abs_of_pos card, div_le_iff₀' card] at near
  exact near

end SemiHonest.Deterministic
