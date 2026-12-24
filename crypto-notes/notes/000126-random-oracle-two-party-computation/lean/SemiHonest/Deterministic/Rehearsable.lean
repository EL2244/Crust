import SemiHonest.Deterministic.Announcing
import SemiHonest.Deterministic.ChangingInput
import SemiHonest.Deterministic.CutAndPaste

/-!
# A correct and private protocol can be rehearsed

The rehearsal knows a protocol only through its runs. Privacy reaches it through Lemma 8.8, and correctness through Lemma 8.7,
as in the last step of the proof of Lemma 8.15.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Cryptography

section Runs
variable {X Y O : Type} (P : Protocol X Y O O) [Nonempty P.Message]

/-- The runs of the protocol, with the output announced in one more message. -/
def announcedRuns (x : X) (y : Y) : Law (Run P.Point (Word P.width) (Utterance P)) :=
  (P.execute x y).map fun w => (w.transcript.map (·, none) ++ [announcement P w.outputs], w.oracle)

variable [Fintype P.Point]

theorem ex_announcedRuns (x : X) (y : Y) (g : Run P.Point (Word P.width) (Utterance P) → ℝ) :
    (announcedRuns P x y).ex g = (playOn P false (x, y) (P.messages + 1)).ex fun w => g (w.messages, w.oracle) :=
  (ex_playOn P false (x, y) fun _ h H => g (h, H)).2.symm

theorem ex_onCells_announcedRuns (u v : Law (X × Y)) (g : Run P.Point (Word P.width) (Utterance P) → ℝ) :
    (onCells (announcedRuns P) u v).ex g =
      (play (announcing P) false (u.bind (secret P false)) (v.bind (secret P true)) (P.messages + 1)).ex fun w =>
        g (w.messages, w.oracle) := by
  simp only [onCells, Law.ex_bind, ex_announcedRuns, playOn, play]
  exact Law.ex_congr _ fun e => (Law.ex_comm (secret P false e) v _).symm

theorem ex_given_announcedRuns (ρ : Law (X × Y)) (i : Bool) (e : X × Y) (g : Run P.Point (Word P.width) (Utterance P) → ℝ) :
    (given (announcedRuns P) ρ i e).ex g =
      (play (announcing P) i (secret P i e) (ρ.bind (secret P !i)) (P.messages + 1)).ex fun w => g (w.messages, w.oracle) := by
  cases i
  · exact ex_onCells_announcedRuns P _ _ g
  · exact (ex_onCells_announcedRuns P _ _ g).trans (ex_play_swap _ true _ _ _ _)

variable {P} {dom : Set (X × Y)} {f : X → Y → O} {k Q s t : ℕ} {η : ℝ}

/-- Lemma 8.8, for the runs of a protocol. -/
theorem change_input_announcedRuns (few : P.QueriesAtMost k) (hk : 1 ≤ k) (pos : 0 < η) (le_one : η ≤ 1)
    (large : learnerCost k t (η ^ 2 / 120) ≤ Q) (twice : 2 * k ≤ Q) (correct : P.Correct dom f f (η ^ 2 / 100))
    (privacy : P.Private dom f f (2 * Q + s) (η ^ 2 / 100)) (ρ : Law (X × Y)) (lt : t < P.messages + 1) {e e' : X × Y}
    (adjacent : Adjacent dom f (!speaker t) e e') :
    ∃ A, Test t Q A ∧ (∀ ω, A ω = 0 ∨ A ω = 1) ∧ ((given (announcedRuns P) ρ (!speaker t) e).ex fun ω => 1 - A ω) ≤ η ∧
      ∀ h, Test (t + 2) s h → |((given (announcedRuns P) ρ (speaker t) e).ex fun ω => A ω * h ω) -
        (given (announcedRuns P) ρ (speaker t) e').ex fun ω => A ω * h ω| ≤ η := by
  obtain ⟨A, cheap, deterministic, likely, alike⟩ := change_input (s := s) (few_announcing P few).1 hk pos le_one large
    (secret P (speaker t) e) (secret P (speaker t) e') (ρ.bind (secret P (speaker t)))
    (secret P (!speaker t) e) (ρ.bind (secret P !speaker t)) fun D cheap => by
      have := private_announcing correct privacy adjacent fun b h => (cheap b (h.take (t + 1))).mono (by omega)
      simp only [playOn, ex_play_swap, Bool.not_not, ← adjacent.input.secret_eq P] at this
      simp only [ex_play_take _ _ _ _ (show t + 1 ≤ P.messages + 1 from lt)]
      exact this.trans (by nlinarith)
  refine ⟨fun ω => A (ω.1.take t) ω.2, ⟨A, cheap, fun _ => rfl⟩, fun _ => deterministic _ _, ?_, fun h ⟨g, test, hg⟩ => ?_⟩
  · rw [ex_play_take _ _ _ _ lt.le] at likely
    simpa only [ex_given_announcedRuns, ex_play_swap, Bool.not_not] using likely
  · have := alike (fun h => g (h.take (P.messages + 1))) fun _ => test _
    simp only [ex_play_take _ _ _ _ (show t + 2 ≤ P.messages + 2 by omega)] at this
    simp only [ex_given_announcedRuns, hg]
    rw [ex_play_take _ _ _ _ (Nat.le_succ _), ex_play_take _ _ _ _ (Nat.le_succ (P.messages + 1))]
    simpa only [List.take_take, Nat.min_eq_left lt.le, Nat.min_eq_left (Nat.le_add_right t 2), Nat.min_comm (t + 2)] using this

/-- If neither input of a cell can be told from a random one, then by cut and paste the announcement on random inputs is the
value in that cell. -/
theorem must_reveal_announcedRuns [Nonempty O] (few : P.QueriesAtMost k) (hk : 1 ≤ k)
    (large : learnerCost k (P.messages + 1) (1 / 4000) ≤ Q) (correct : P.Correct dom f f (1 / 40)) (ρ : Law (X × Y)) :
    ∃ usual : Law O, ∀ e ∈ dom, ∀ d : Bool → ℝ,
      (∀ i h, Test (P.messages + 1) Q h →
        |(onCells (announcedRuns P) ρ ρ).ex h - (given (announcedRuns P) ρ i e).ex h| ≤ d i) →
      usual.pr (· ≠ f e.1 e.2) ≤ 2 * d false + d true + 1 / 20 := by
  let heard (h : List (Utterance P)) : O := (h.getLast?.bind Prod.snd).elim (Classical.arbitrary O) (Sum.elim id id)
  let runs (u v : Law (X × Y)) := play (announcing P) false (u.bind (secret P false)) (v.bind (secret P true)) (P.messages + 1)
  refine ⟨(runs ρ ρ).map (heard ·.messages), fun e he d close => ?_⟩
  have alike {u v c} (close : ∀ h, Test (P.messages + 1) Q h →
      |(onCells (announcedRuns P) ρ ρ).ex h - (onCells (announcedRuns P) u v).ex h| ≤ c) :
      Alike Q c (runs ρ ρ) (runs u v) := fun g cheap => by
    have := close _ ⟨g, cheap, fun _ => rfl⟩
    simpa only [ex_onCells_announcedRuns, runs, play, Law.ex_bind, Law.ex_map, Conversation.take_history _ _ _ _ _ le_rfl]
      using this
  have paste : (runs (.pure e) ρ).pr (heard ·.messages ≠ f e.1 e.2) -
      (runs (.pure e) (.pure e)).pr (heard ·.messages ≠ f e.1 e.2) ≤ d true + d false + 1 / 40 :=
    cut_and_paste (few_announcing P few).1 (next := fun h _ => .ret (heard h)) (by simp) hk large
      (alike (close true)) (alike (close false)) (· ≠ f e.1 e.2)
  have right : (runs (.pure e) (.pure e)).pr (heard ·.messages ≠ f e.1 e.2) ≤ 1 / 40 := by
    have real := ex_onCells_announcedRuns P (.pure e) (.pure e) fun ω => if heard ω.1 ≠ f e.1 e.2 then 1 else 0
    simp only [← Law.pr_eq] at real
    refine real.ge.trans (le_trans ?_ (correct e.1 e.2 he))
    simp only [onCells, Law.pure_bind, announcedRuns, Law.pr_map]
    refine Law.pr_mono _ fun w => mt fun same => ?_
    simp only [heard, same, announcement]
    split_ifs <;> simp
  have alice := alike (close false) (fun h _ => if heard h ≠ f e.1 e.2 then 1 else 0) fun h => by
    split_ifs <;> exact .const (by norm_num) (by norm_num)
  rw [← Law.pr_eq, ← Law.pr_eq, abs_le] at alice
  rw [Law.pr_map]
  linarith

end Runs

/-- The runs of a correct and private protocol, with the output announced in one more message, can be rehearsed. -/
theorem exists_rehearsable : ∃ c : ℕ, ∀ {X Y O : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (P : Protocol X Y O O) {dom : Set (X × Y)} {f : X → Y → O} {k Q s : ℕ} {η : ℝ},
    1 ≤ k → 0 < η → η < 1 → k ^ 2 * (2 * P.messages / η) ^ c ≤ Q → P.QueriesAtMost k →
    P.Correct dom f f (η ^ 2 / 100) → P.Private dom f f (2 * Q + s) (η ^ 2 / 100) →
    ∃ (M : Type) (runs : X → Y → Law (Run P.Point (Word P.width) M)), Rehearsable runs dom f (P.messages + 1) Q s η := by
  refine ⟨39, fun {X Y O} _ _ _ _ P dom f k Q s η hk pos lt large few correct privacy => ?_⟩
  have := nonempty_message P
  have := Fintype.ofFinite P.Point
  have : Nonempty O := ⟨f (Classical.arbitrary X) (Classical.arbitrary Y)⟩
  have one : (1 : ℝ) ≤ P.messages := by exact_mod_cast P.messages_pos
  have rounds : 2 * P.messages ≤ 2 * P.messages / η := le_div_self (by positivity) pos lt.le
  have inverse : 1 / η ≤ 2 * P.messages / η := by gcongr; linarith
  generalize 2 * P.messages / η = Λ at large rounds inverse
  have two : 2 ≤ Λ := by linarith
  have cost {t ξ} (le : t ≤ P.messages + 1) (pos : 0 < ξ) (small : 1 / ξ ≤ Λ ^ 12) : learnerCost k t ξ ≤ Q := by
    have : (t : ℝ) ≤ P.messages + 1 := by exact_mod_cast le
    exact (learnerCost_le two (by linarith) pos small).trans large
  have twice : 2 * k ≤ Q := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (2 * k : ℝ) ≤ Q := by nlinarith [two.trans (le_self_pow₀ (by linarith) (by norm_num : 39 ≠ 0))]
    exact_mod_cast this
  refine ⟨_, announcedRuns P, fun x y x' y' => ?_, fun x y y' => ?_, fun ρ t ht e e' => ?_, ?_⟩
  · simp [announcedRuns, Protocol.execute]
  · ext φ
    simp only [Law.ex_map, ex_announcedRuns, playOn, play, Law.ex_bind,
      Conversation.take_history _ _ _ _ _ (Nat.le_add_left 1 _)]
    simp [Conversation.history, secret]
  · refine change_input_announcedRuns few hk pos lt.le (cost ht.le (by positivity) ?_) twice correct privacy ρ ht
    calc 1 / (η ^ 2 / 120) = 120 * (1 / η) ^ 2 := by field_simp
      _ ≤ 2 ^ 10 * (1 / η) ^ 2 := by gcongr; norm_num
      _ ≤ Λ ^ 10 * Λ ^ 2 := by gcongr
      _ = Λ ^ 12 := by ring
  · exact must_reveal_announcedRuns few hk (cost le_rfl (by norm_num) (by grw [← two]; norm_num))
      fun x y h => (correct x y h).trans (by nlinarith)

end SemiHonest.Deterministic
