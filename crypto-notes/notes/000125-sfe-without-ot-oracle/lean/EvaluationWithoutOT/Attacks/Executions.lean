import EvaluationWithoutOT.Attacks.Dialogue
import EvaluationWithoutOT.OneOracle.Goals
import Shared.Probability.Basic

/-!
# Executions of a protocol, round by round

These are the plain facts about transcripts and views that all three attacks use.
-/

noncomputable section
namespace EvaluationWithoutOT

/-- A party's input and its tape. -/
abbrev Secret := BitString × BitString

/-- The input `x` with a uniform tape of `n` bits. -/
def secret (x : BitString) (n : ℕ) : Law Secret := (randomString n).map (x, ·)

/-- The secrets of an execution without inputs. -/
def twoTapes (n : ℕ) : Law (Secret × Secret) := (secret [] n).prod (secret [] n)

/-- The party who speaks when `k` messages have been sent. -/
def speaker (k : ℕ) : Party := k % 2 = 1

theorem speaker_succ (k : ℕ) : speaker (k + 1) = !speaker k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [speaker, Nat.add_mod, h]

namespace Protocol
variable {Z : Type} (P : Protocol Z)

/-- The message that `p` sends. -/
def next (p : Party) (v : View) : BitString := (P.say p v).take P.length

/-- The first `k` messages of an honest execution. -/
def history (r : Secret × Secret) : ℕ → List BitString
  | 0 => []
  | k + 1 => history r k ++ [P.next (speaker k) ⟨(side r (speaker k)).1, (side r (speaker k)).2, history r k⟩]

/-- The view of `p` after `k` messages. -/
def view (r : Secret × Secret) (p : Party) (k : ℕ) : View := ⟨(side r p).1, (side r p).2, P.history r k⟩

/-- The output of `p` at the end. -/
def result (r : Secret × Secret) (p : Party) : Z := P.output p (P.view r p P.rounds)

variable (r : Secret × Secret)

theorem history_succ (k : ℕ) :
    P.history r (k + 1) = P.history r k ++ [P.next (speaker k) (P.view r (speaker k) k)] := rfl

@[simp] theorem length_history (k : ℕ) : (P.history r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [history_succ, ih]

theorem extend_eq (A B : Strategy) (l : List BitString) :
    P.extend A B l = l ++ ((side (A, B) (speaker l.length) l).map (List.take P.length)).toList := by
  rcases Nat.mod_two_eq_zero_or_one l.length with h | h
  · cases e : A l <;> simp [extend, side, speaker, h, e]
  · cases e : B l <;> simp [extend, side, speaker, h, e]

/-- The transcript when the parties are honest for `j` messages, and then the speaker quits. -/
theorem transcript_eq_history {A B : Strategy} {j : ℕ} (le : j ≤ P.rounds)
    (honest : ∀ i < j, side (A, B) (speaker i) (P.history r i) = some (P.say (speaker i) (P.view r (speaker i) i)))
    (quits : j < P.rounds → side (A, B) (speaker j) (P.history r j) = none) : P.transcript A B = P.history r j := by
  suffices ∀ k ≤ P.rounds, (P.extend A B)^[k] [] = P.history r (min k j) by
    rw [transcript, this _ le_rfl, Nat.min_eq_right le]
  intro k hk
  induction k with
  | zero => simp [history]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), extend_eq, length_history]
    rcases Nat.lt_or_ge k j with h | h
    · rw [Nat.min_eq_left h.le, Nat.min_eq_left h, honest k h]; rfl
    · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega), quits (by omega)]; simp

/-- An honest execution is a function of the two secrets, which are independent. -/
theorem views_eq (x y : BitString) : P.views x y =
    ((secret x P.length).prod (secret y P.length)).map fun r => (P.view r alice P.rounds, P.view r bob P.rounds) := by
  rw [views, secret, secret, Law.map_prod_map, Law.map_map]
  refine Law.map_congr _ fun r => ?_
  have := P.transcript_eq_history ((x, r.1), (y, r.2)) (A := P.honest alice x r.1) (B := P.honest bob y r.2) le_rfl
    (fun i _ => by cases speaker i <;> rfl) (by simp)
  simp only [this]
  rfl

/-! ## Views that are too long do not matter -/

/-- The list could be a transcript of `P`. -/
def Short (l : List BitString) : Prop := l.length ≤ P.rounds ∧ ∀ m ∈ l, m.length ≤ P.length

theorem short_iterate (A B : Strategy) {k : ℕ} (le : k ≤ P.rounds) : P.Short ((P.extend A B)^[k] []) := by
  suffices ((P.extend A B)^[k] []).length ≤ k ∧ ∀ m ∈ (P.extend A B)^[k] [], m.length ≤ P.length from
    ⟨this.1.trans le, this.2⟩
  clear le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', extend]
    split
    · refine ⟨by simpa using ih.1, fun m hm => (List.mem_append.1 hm).elim (ih.2 m) fun h => ?_⟩
      exact List.mem_singleton.1 h ▸ List.length_take_le ..
    · exact ⟨by omega, ih.2⟩

variable {P} {P' : Protocol Z} {x y tape : BitString} {l : List BitString}

theorem Short.fits (h : P.Short l) (hx : x.length ≤ 2) (hr : tape ∈ (randomString P.length).support) :
    View.Fits ⟨x, tape, l⟩ P := by
  obtain ⟨f, rfl⟩ := mem_support_law.1 hr
  exact ⟨hx, by simp, h.1, h.2⟩

theorem fits_of_mem_views (hx : x.length ≤ 2) (hy : y.length ≤ 2) {v : View × View} (h : v ∈ (P.views x y).support) :
    v.1.Fits P ∧ v.2.Fits P := by
  obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 h
  rw [Law.mem_support_prod] at hr
  exact ⟨(P.short_iterate _ _ le_rfl).fits hx hr.1, (P.short_iterate _ _ le_rfl).fits hy hr.2⟩

theorem Agrees.transcript_eq (h : P.Agrees P') {A B A' B' : Strategy} (hA : ∀ l, P.Short l → A l = A' l)
    (hB : ∀ l, P.Short l → B l = B' l) : P.transcript A B = P'.transcript A' B' := by
  suffices ∀ k ≤ P.rounds, (P.extend A B)^[k] [] = (P'.extend A' B')^[k] [] by
    rw [transcript, transcript, ← h.rounds, this _ le_rfl]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have short := P.short_iterate A B (k := k) (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (by omega)]
    generalize (P.extend A B)^[k] [] = l at short
    simp only [extend, hA l short, hB l short, h.length]

theorem Agrees.honest_eq (h : P.Agrees P') (p : Party) (hx : x.length ≤ 2) (hr : tape ∈ (randomString P.length).support)
    (l : List BitString) (short : P.Short l) : P.honest p x tape l = P'.honest p x tape l :=
  congrArg some (h.say p _ (short.fits hx hr))

theorem Agrees.views_eq (h : P.Agrees P') (hx : x.length ≤ 2) (hy : y.length ≤ 2) : P.views x y = P'.views x y := by
  rw [views, views, ← h.length]
  refine Law.map_congr_support _ fun r hr => ?_
  rw [Law.mem_support_prod] at hr
  simp only [h.transcript_eq (h.honest_eq alice hx hr.1) (h.honest_eq bob hy hr.2)]

theorem Agrees.outputs_eq (h : P.Agrees P') (hx : x.length ≤ 2) (hy : y.length ≤ 2) :
    P.outputs x y = P'.outputs x y := by
  rw [outputs, outputs, ← h.views_eq hx hy]
  exact Law.map_congr_support _ fun v hv => by
    rw [h.output _ _ (fits_of_mem_views hx hy hv).1, h.output _ _ (fits_of_mem_views hx hy hv).2]

end Protocol

/-! ## An execution makes few queries -/

namespace QueryProtocol.Within
variable {Q R Z : Type} {ok ok' : Set Q} {t : ℕ} {π : QueryProtocol Q R Z}

theorem next (h : π.Within ok t) (p : Party) (v : View) : Queryable ok t fun O => (π.run O).next p v :=
  (Queryable.run (h.say p v)).map (List.take π.length)

theorem history (h : π.Within ok t) (r : Secret × Secret) (k : ℕ) :
    Queryable ok (k * t) fun O => (π.run O).history r k := by
  induction k with
  | zero => exact .const []
  | succ k ih =>
    exact (ih.bind fun l => (h.next (speaker k) ⟨(side r (speaker k)).1, (side r (speaker k)).2, l⟩).map
      fun m => l ++ [m]).of_le (Nat.succ_mul k t).ge

theorem view (h : π.Within ok t) (sub : ok ⊆ ok') (r : Secret × Secret) (p : Party) {k : ℕ} (le : k ≤ π.rounds) :
    Queryable ok' (t * t) fun O => (π.run O).view r p k :=
  ((h.history r k).map (View.mk _ _)).mono sub (Nat.mul_le_mul_right _ (le.trans h.rounds))

theorem output_view (h : π.Within ok t) (sub : ok ⊆ ok') (r : Secret × Secret) (p : Party) {k : ℕ} (le : k ≤ π.rounds) :
    Queryable ok' (t * t + t) fun O => (π.run O).output p ((π.run O).view r p k) :=
  (h.view sub r p le).bind fun v => (Queryable.run (h.output p v)).mono sub le_rfl

theorem result (h : π.Within ok t) (sub : ok ⊆ ok') (r : Secret × Secret) (p : Party) :
    Queryable ok' (t * t + t) fun O => (π.run O).result r p :=
  h.output_view sub r p le_rfl

end QueryProtocol.Within
end EvaluationWithoutOT
