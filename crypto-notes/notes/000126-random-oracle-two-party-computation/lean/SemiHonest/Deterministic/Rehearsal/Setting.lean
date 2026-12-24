import SemiHonest.Deterministic.Rehearsal.Stable

/-!
# The tests of one step

This is Section 8.4. Each round has three kinds of test. The test `D` gives a party's score in a rehearsal. The tests `L` and `U`
say whether a run has revealed little so far. Adjacent inputs choose nearly the same tests on the runs that are plausible for
the other party, and on the remaining runs the other party almost always has a high score (Lemma 8.11).

Rounds are numbered from 0, so the message of round `t` is the last of the first `t + 1`. In place of an input we pass a whole
cell of the table, of which the sender of the round uses its own half.
-/

noncomputable section
namespace SemiHonest.Deterministic
open Finset

/-- The numbers of one step. There are `R` messages. The learner asks `Q` queries, `D` asks `S₀`, `L` runs `D` some `N` times,
and `U` asks `S` queries. The step cuts off a share `τ` of the weight, and `ζ` is a much smaller error. -/
structure Budget where
  R : ℕ
  Q : ℕ
  S₀ : ℕ
  N : ℕ
  S : ℕ
  τ : ℝ
  ζ : ℝ
  two_le : 2 ≤ R
  τ_eq : τ = 1 / (1000 * R)
  ζ_pos : 0 < ζ
  ζ_le : ζ ≤ τ
  S₀_pos : 0 < S₀
  S₀_large : 4 * Q ≤ S₀ * ζ ^ 4
  N_large : 1 ≤ N * (1 / 64 / R) ^ 2 * ζ
  S_large : 4 * (N * S₀ + Q : ℕ) ≤ S * ζ ^ 4

namespace Budget
variable (b : Budget)

theorem R_pos : 0 < b.R := two_pos.trans_le b.two_le

theorem τ_pos : 0 < b.τ := b.ζ_pos.trans_le b.ζ_le

positivity_lemma R_pos τ_pos ζ_pos

theorem R_mul_τ : b.R * b.τ = 1 / 1000 := by rw [b.τ_eq]; field_simp

theorem τ_le : b.τ ≤ 1 / 2000 := by grw [b.τ_eq, ← b.two_le]; norm_num

theorem ζ_le_one : b.ζ ≤ 1 := by linarith [b.ζ_le, b.τ_le]

theorem ζ_pow_le : b.ζ ^ 4 ≤ b.ζ := pow_le_of_le_one b.ζ_pos.le b.ζ_le_one (by norm_num)

theorem le_S : b.N * b.S₀ + b.Q ≤ b.S := by
  have : 4 * (b.N * b.S₀ + b.Q) ≤ b.S := by
    exact_mod_cast b.S_large.trans (mul_le_of_le_one_right b.S.cast_nonneg (b.ζ_pow_le.trans b.ζ_le_one))
  omega

theorem S₀_le : b.S₀ ≤ b.S := by
  have pos : 0 < b.N := Nat.pos_of_ne_zero fun h => by have := b.N_large; norm_num [h] at this
  exact (Nat.le_mul_of_pos_left _ pos).trans ((Nat.le_add_right _ _).trans b.le_S)

/-- How `D` is chosen in round `t`. -/
abbrev choiceD (t : ℕ) : Choice :=
  ⟨t + 1, b.Q, b.S₀, b.τ, b.ζ, b.ζ_pos, b.ζ_le, by linarith [b.τ_le], b.S₀_pos, b.S₀_large⟩

/-- How `U` is chosen in round `t`. -/
abbrev choiceU (t : ℕ) : Choice :=
  ⟨t, b.N * b.S₀ + b.Q, b.S, b.τ, b.ζ, b.ζ_pos, b.ζ_le, by linarith [b.τ_le], b.S₀_pos.trans_le b.S₀_le, b.S_large⟩

end Budget

/-- A protocol to rehearse, and a weight `ρ` on the cells of its table. -/
structure Setting (Z V M X Y O : Type) extends Budget where
  P : X → Y → Law (Run Z V M)
  dom : Set (X × Y)
  f : X → Y → O
  ρ : Law (X × Y)
  rehearsable : Rehearsable P dom f R Q (3 * S) (ζ ^ 4)

namespace Setting
variable {Z V M X Y O : Type} (s : Setting Z V M X Y O) {t : ℕ} {e e' : X × Y}

/-- The runs on two independent random inputs. -/
abbrev random : Law (Run Z V M) := onCells s.P s.ρ s.ρ

/-- The runs in which the sender of round `t` has its input from `e`, and the receiver has a random one. -/
abbrev runs (t : ℕ) (e : X × Y) : Law (Run Z V M) := given s.P s.ρ (speaker t) e

theorem runs_congr (same : SameInput (speaker t) e e') : s.runs t e = s.runs t e' := by
  ext φ
  cases h : speaker t <;> simp_all [runs, SameInput, given, onCells]

/-- Until a party has spoken, no test depends on its input. -/
theorem ex_given_of_silent {i : Bool} {n : ℕ} {g : Run Z V M → ℝ} (test : Test t n g) (silent : t = 0 ∨ t = 1 ∧ i = true) :
    (given s.P s.ρ i e).ex g = s.random.ex g := by
  obtain ⟨g₀, -, eq⟩ := test
  rcases silent with rfl | ⟨rfl, rfl⟩
  · obtain ⟨c, hc⟩ : ∃ c, ∀ x y, (s.P x y).ex g = c := ⟨(s.P e.1 e.2).ex g, fun x y => by
      rw [funext eq]; exact congrArg (Law.ex · (g₀ [])) (s.rehearsable.oracle_first x y e.1 e.2)⟩
    cases i <;> simp [given, onCells, hc]
  · refine s.ρ.ex_congr fun a => ((s.ρ.ex_congr fun b => ?_).trans (s.ρ.ex_const _)).symm
    rw [funext eq]
    exact congrArg (Law.ex · fun w => g₀ w.1 w.2) (s.rehearsable.alice_first a.1 b.2 e.2)

variable [Finite V]

/-- The score of `e` in round `t`. This test accepts if the messages up to this one rule out the sender's input. -/
def D (t : ℕ) (e : X × Y) : Run Z V M → ℝ := (s.choiceD t).chosen s.random (s.runs t e)

/-- This test accepts if the earlier messages are much more likely on the sender's input than on a random one. -/
def U (t : ℕ) (e : X × Y) : Run Z V M → ℝ := (s.choiceU t).chosen (s.runs t e) s.random

theorem test_D (t : ℕ) (e : X × Y) : Test (t + 1) s.S₀ (s.D t e) := (s.choiceD t).test_chosen _ _

theorem test_U (t : ℕ) (e : X × Y) : Test t s.S (s.U t e) := (s.choiceU t).test_chosen _ _

theorem rare_D (t : ℕ) (e : X × Y) : (s.runs t e).ex (s.D t e) ≤ s.τ := (s.choiceD t).chosen_rare _ _

theorem rare_U (t : ℕ) (e : X × Y) : s.random.ex (s.U t e) ≤ s.τ := (s.choiceU t).chosen_rare _ _

/-- The share of the inputs that the message of round `t` rules out. -/
def meanD (t : ℕ) (ω : Run Z V M) : ℝ := s.ρ.ex (s.D t · ω)

theorem test_meanD (t : ℕ) : Test (t + 1) s.S₀ (s.meanD t) := .mix s.ρ (s.test_D t)

/-- The share that the first `t` messages rule out. The paper calls it `Z_t`. -/
def ruledOut (t : ℕ) (ω : Run Z V M) : ℝ := ∑ j ∈ range t, s.meanD j ω

theorem ruledOut_mono {j : ℕ} (le : j ≤ t) (ω : Run Z V M) : s.ruledOut j ω ≤ s.ruledOut t ω :=
  sum_le_sum_of_subset_of_nonneg (range_mono le) fun j _ _ => (s.test_meanD j).nonneg ω

theorem exists_L (t : ℕ) : ∃ L, Test t (s.N * s.S₀) L ∧
    (t ≤ s.R → ∀ ω, (s.ruledOut t ω ≤ 1 / 32 → 1 - s.ζ ≤ L ω) ∧ (1 / 16 ≤ s.ruledOut t ω → L ω ≤ s.ζ)) := by
  have pos : (0 : ℝ) < s.R := by positivity
  have test := Test.mix (t := t) (s := s.S₀) (unifOn _ (nonempty_range_iff.2 s.R_pos.ne'))
    (g := fun j ω => if j < t then s.meanD j ω else 0) fun j => by
      by_cases h : j < t <;> simp only [h, ite_true, ite_false]
      exacts [(s.test_meanD j).mono h le_rfl, .const le_rfl zero_le_one]
  obtain ⟨L, test, right⟩ := test.estimate (3 / 64 / s.R) (by positivity) s.ζ_pos s.N_large
  refine ⟨L, test, fun le ω => ?_⟩
  have early : {j ∈ range s.R | j < t} = range t := by grind
  have := right ω
  rw [ex_unifOn, ← sum_filter, early, card_range, ← sub_div, ← add_div, div_le_div_iff_of_pos_right pos,
    div_le_div_iff_of_pos_right pos] at this
  exact ⟨fun h => this.1 (h.trans (by norm_num)), fun h => this.2 (le_trans (by norm_num) h)⟩

/-- This test accepts if the messages before round `t` have ruled out few inputs (equation 8.3). -/
def L (t : ℕ) : Run Z V M → ℝ := (s.exists_L t).choose

theorem test_L (t : ℕ) : Test t (s.N * s.S₀) (s.L t) := (s.exists_L t).choose_spec.1

theorem L_accepts (le : t ≤ s.R) {ω : Run Z V M} : s.ruledOut t ω ≤ 1 / 32 → 1 - s.ζ ≤ s.L t ω :=
  ((s.exists_L t).choose_spec.2 le ω).1

theorem L_rejects (le : t ≤ s.R) {ω : Run Z V M} : 1 / 16 ≤ s.ruledOut t ω → s.L t ω ≤ s.ζ :=
  ((s.exists_L t).choose_spec.2 le ω).2

/-! ## Adjacent inputs choose nearly the same tests -/

/-- `A` is the event that the run before round `t` is plausible for the receiver's input in `e`. Within it, the sender's inputs in
`e` and `e'` look alike (equation 8.5). Only the analysis knows this event. -/
structure Plausible (t : ℕ) (e e' : X × Y) (A : Run Z V M → ℝ) : Prop where
  test : Test t s.Q A
  zero_or_one : ∀ ω, A ω = 0 ∨ A ω = 1
  likely : ((given s.P s.ρ (!speaker t) e).ex fun ω => 1 - A ω) ≤ s.ζ ^ 4
  alike : AlikeOn A (t + 2) (3 * s.S) (s.ζ ^ 4) (s.runs t e) (s.runs t e')

omit [Finite V] in
theorem exists_plausible (lt : t < s.R) (adjacent : Adjacent s.dom s.f (!speaker t) e e') : ∃ A, s.Plausible t e e' A :=
  let ⟨A, test, zero_or_one, likely, alike⟩ := s.rehearsable.change_input s.ρ t lt e e' adjacent
  ⟨A, test, zero_or_one, likely, alike⟩

namespace Plausible
variable {s} {A : Run Z V M → ℝ}

/-- **Lemma 8.11(i).** -/
theorem agree_D (h : s.Plausible t e e' A) : (s.random.ex fun ω => A ω * |s.D t e ω - s.D t e' ω|) ≤ 6 * s.ζ :=
  (s.choiceD t).chosen_stable (h.test.mono t.le_succ le_rfl) (.refl (by positivity))
    (h.alike.mono (Nat.le_succ _) (show s.S₀ + s.S₀ ≤ _ by have := s.S₀_le; omega))

/-- **Lemma 8.11(i).** -/
theorem agree_U (h : s.Plausible t e e' A) : ((s.runs t e).ex fun ω => A ω * |s.U t e ω - s.U t e' ω|) ≤ 6 * s.ζ :=
  (s.choiceU t).chosen_stable (h.test.mono le_rfl (Nat.le_add_left _ _))
    (h.alike.mono (Nat.le_add_right _ _) (show s.S + s.S ≤ _ by omega)) (.refl (by positivity))

/-- **Lemma 8.11(ii).** An implausible run has almost always given the receiver a high score. -/
theorem rarely_fails (h : s.Plausible t e e' A) : (s.random.pr fun ω => A ω = 0 ∧ ∀ j < t, s.D j e ω ≤ 1 / 2) ≤ 4 * s.ζ := by
  have rejects := h.test.one_sub
  have likely := h.likely
  have pos := s.ζ_pos
  cases t with
  | zero =>
    rw [s.ex_given_of_silent rejects (.inl rfl)] at likely
    exact (Law.pr_le_ex _ rejects.nonneg fun ω hω => by simp [hω.1]).trans (by linarith [s.ζ_pow_le])
  | succ t =>
    rw [speaker_succ, Bool.not_not] at likely
    have rare : ((s.runs t e).ex fun ω => 1 - A ω) / s.τ ≤ s.ζ ^ 2 :=
      calc _ ≤ s.ζ ^ 4 / s.ζ ^ 2 := by gcongr; nlinarith [s.ζ_le, s.ζ_le_one]
        _ = s.ζ ^ 2 := by field_simp
    have caught : (s.random.ex fun ω => (1 - A ω) * (1 - s.D t e ω)) ≤ 2 * s.ζ :=
      le_of_sq_le_sq (((s.choiceD t).chosen_catches s.random (s.runs t e) rejects).trans (by dsimp only; linarith)) (by linarith)
    refine (Law.pr_le_ex _ (φ := fun ω => 2 * ((1 - A ω) * (1 - s.D t e ω)))
      (fun ω => mul_nonneg zero_le_two ((rejects.mul (s.test_D t e).one_sub).nonneg ω)) fun ω hω => ?_).trans ?_
    · rw [hω.1]; linarith [hω.2 t t.lt_succ_self]
    · rw [Law.ex_const_mul]; linarith

end Plausible
end Setting
end SemiHonest.Deterministic
