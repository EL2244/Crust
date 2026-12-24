import ShortCollisions.Selection.Conversation
import ShortCollisions.Selection.Gambling

/-!
# What Bob saves on one hole

Fix the oracle, and let the holes and the sample targets be random. Bob's bet on a hole whose answer has preference `g` earns him
about `ln (g / b)`, unless the entry is so heavy that the sample conversations are likely to ask about it. On any hole he loses at
most a constant.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {Ω Q R V X ι I : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype X] [Fintype ι]
  [Fintype I] {M : Model Ω Q R V}

/-- The standing assumptions on a table, a selector with targets `ι` and `T` queries, and a sequence with positions `I`. -/
structure Setting (tb : Table M X) (ι I : Type) [Fintype ι] [Fintype I] (T : ℕ) (L : ℝ) : Prop where
  hides : tb.Hides T L
  targets : card ι ≤ T
  time_pos : 1 ≤ T
  one_le : 1 ≤ L
  time : 16 * T ≤ card V
  positions : 4 * card I ≤ card V
  vertices : card V ≤ exp L
  entries : card X ≤ exp L

/-- Bob's plan for the entries of weight at most `θ`: `k` conversations of length `b`. They are enough to estimate the preferences
among `D` targets, and too few to ask about a given entry. -/
structure Plan (D N T : ℕ) (L θ b : ℝ) (k : ℕ) : Prop where
  one_le : 1 ≤ b
  pos : 0 < k
  enough : D ≤ k * b
  discreet : k * θ * L ≤ 1
  few : 4 * (k * T : ℝ) ≤ N

variable {tb : Table M X} {T k : ℕ} {L θ b ρ : ℝ} (setting : Setting tb ι I T L)
include setting

theorem Setting.card_talk_le : card (X ⊕ ι × V) ≤ exp (3 * L) := by
  have two : 2 ≤ exp L := by linarith [add_one_le_exp L, setting.one_le]
  have targets : (card ι : ℝ) ≤ exp L :=
    (Nat.cast_le.2 (by linarith [setting.targets, setting.time] : card ι ≤ card V)).trans setting.vertices
  have pairs := mul_le_mul targets setting.vertices (Nat.cast_nonneg _) (exp_pos L).le
  rw [card_sum, card_prod, show 3 * L = L + L + L by ring, exp_add, exp_add]
  push_cast
  nlinarith [setting.entries, mul_le_mul_of_nonneg_left two (mul_self_nonneg (exp L))]

variable (plan : Plan (card ι) (card V) T L θ b k) (sel : Selector Q R ι) (E : Exploration M I)
include plan

theorem bobsGuess_le (z : X → Bool) (ys : Fin k → ι → R) (F : Ω) (v : V) : tb.bobsGuess sel T b z ys F v ≤ 2 * T :=
  (guess_le plan.one_le plan.pos _ v).trans (by exact_mod_cast (by linarith [setting.targets, setting.time_pos]))

variable {F : Ω} {i : I} (new : E.New F i) {p : X → ℝ} (dense : 1 ≤ ρ * T) (lower : ∀ x, ρ ≤ p x) (upper : ∀ x, p x ≤ 1)
  (tilt : ∑ x, (p x - ρ) ≤ ρ * card V) (hole : p (tb.entry F (E.query F i)) = 1)
include new dense lower upper tilt hole

/-- A bet on a light hole is almost always fair. -/
theorem pr_unfair_le (light : tb.weight sel T F (tb.entry F (E.query F i)) ≤ θ) :
    ((holes p).ex fun z => ((unif (ι → R)).iid (Fin k)).ex fun ys =>
      ind (¬tb.Fair T (tb.knownAt E (tb.heard sel T z ys F) F i) F (E.query F i))) ≤ 2 / L := by
  have hL : 0 < L := one_pos.trans_le setting.one_le
  let Asked (ys : Fin k → ι → R) (x : X) : Prop := ∃ j, tb.Reads (sel (ys j)) T F x
  have asked : ((unif (ι → R)).iid (Fin k)).pr (Asked · (tb.entry F (E.query F i))) ≤ 1 / L := by
    refine (Law.pr_exists_le_card_mul_const _ (p := θ) fun j => ?_).trans (by rw [card_fin, le_div_iff₀ hL]; exact plan.discreet)
    exact (Law.pr_pi_apply (fun _ : Fin k => unif (ι → R)) j fun y => tb.Reads (sel y) T F _).le.trans light
  have hidden (ys : Fin k → ι → R) :
      ((holes p).pr fun z => ¬tb.Fair T (tb.knownAt E (tb.heard sel T z ys F) F i) F (E.query F i)) ≤
        ind (Asked ys (tb.entry F (E.query F i))) + 1 / L := by
    by_cases h : Asked ys (tb.entry F (E.query F i))
    · rw [ind_of h]; exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (by positivity))
    have sampled : count (Asked ys) ≤ k * T := (count_le_sum fun _ h => h).trans
      ((Finset.sum_le_sum fun j _ => tb.count_reads_le (sel (ys j)) T F).trans (by simp))
    have replayed : (count fun x => ∃ j, E.rank j < E.rank i ∧ tb.entry F (E.query F j) = x) ≤ card I :=
      count_le_card_of_surj (fun j => tb.entry F (E.query F j)) fun _ ⟨j, _, e⟩ => ⟨j, e.symm⟩
    have few : 2 * count (tb.knownAt E (Asked ys) F i) ≤ card V := by
      have both := (count_le_add (p := tb.knownAt E (Asked ys) F i) fun _ h => h).trans (add_le_add sampled replayed)
      have : (4 : ℝ) * card I ≤ card V := by exact_mod_cast setting.positions
      linarith [plan.few]
    have known (z : X → Bool) : tb.knownAt E (tb.heard sel T z ys F) F i = fun x => z x = false ∨ tb.knownAt E (Asked ys) F i x :=
      funext fun _ => propext or_assoc
    simp only [ind_of_not h, zero_add, known]
    exact setting.hides F _ _ few (fun old => old.elim h fun ⟨j, lt, e⟩ => new j lt ((tb.entry_eq_iff _ _ _).1 e))
      ρ p dense lower upper tilt hole
  refine (Law.ex_comm _ _ _).le.trans ((Law.ex_mono _ hidden).trans ?_)
  rw [Law.ex_add, Law.ex_const, ex_ind, show 2 / L = 1 / L + 1 / L by ring]
  exact add_le_add asked le_rfl

/-- **The saving on one hole**, when conversations have expected length at most `b`. -/
theorem le_ex_profit (pos : 0 < ρ) (short : 3 * L * (∑ x, p x * tb.weight sel T F x + 1) + 1 ≤ b) :
    ind (tb.weight sel T F (tb.entry F (E.query F i)) ≤ θ) * log (1 + M.preference sel T F (M.vertex (E.answer F i)) / b) - 18 ≤
      (holes p).ex fun z => ((unif (ι → R)).iid (Fin k)).ex fun ys =>
        tb.profit E T (tb.heard sel T z ys F) (tb.bobsGuess sel T b z ys F) F i := by
  have hL : 0 < L := one_pos.trans_le setting.one_le
  have hb : 0 < b := one_pos.trans_le plan.one_le
  let Light : Prop := tb.weight sel T F (tb.entry F (E.query F i)) ≤ θ
  -- A fair bet earns the logarithm of the guess at the answer, less that of its price. An unfair bet forgoes at most `L`.
  have each (z : X → Bool) (ys : Fin k → ι → R) :
      ind Light * (log (tb.bobsGuess sel T b z ys F (M.vertex (E.answer F i))) -
          L * ind (¬tb.Fair T (tb.knownAt E (tb.heard sel T z ys F) F i) F (E.query F i))) - 5 -
        (unif V).ex (tb.bobsGuess sel T b z ys F) ≤ tb.profit E T (tb.heard sel T z ys F) (tb.bobsGuess sel T b z ys F) F i := by
    have one_le : ∀ v, 1 ≤ tb.bobsGuess sel T b z ys F v := one_le_guess _
    have moderate := bobsGuess_le setting plan sel z ys F (M.vertex (E.answer F i))
    generalize tb.bobsGuess sel T b z ys F = f at *
    have mean := (unif V).const_le_ex one_le
    have fpos := one_pos.trans_le (one_le (M.vertex (E.answer F i)))
    by_cases fair : tb.Fair T (tb.knownAt E (tb.heard sel T z ys F) F i) F (E.query F i)
    · have price := log_le_add_div (show 0 < 64 * (unif V).ex f by linarith) 6
      rw [Table.profit, ind_of fair, ind_of_not (not_not.2 fair), log_div fpos.ne' (by linarith), mul_zero, sub_zero]
      push_cast at price
      linarith [ind_mul_le Light (log_nonneg (one_le (M.vertex (E.answer F i))))]
    · have room : (2 : ℝ) * T ≤ card V := by exact_mod_cast (by linarith [setting.time])
      have : log (f (M.vertex (E.answer F i))) ≤ L := (log_le_iff_le_exp fpos).2 (by linarith [setting.vertices])
      rw [Table.profit, ind_of_not fair, ind_of fair]
      nlinarith [ind_nonneg Light]
  -- By the covering lemma the guess is large at a preferred answer, and its price is constant.
  have large := (holes p).const_le_ex fun z => Table.le_ex_log_bobsGuess (tb := tb) (sel := sel) (T := T) (z := z) (F := F)
    (by linarith [setting.time, setting.time_pos]) hb plan.pos plan.enough (M.vertex (E.answer F i))
  have small : ((holes p).ex fun z => ((unif (ι → R)).iid (Fin k)).ex fun ys => (unif V).ex (tb.bobsGuess sel T b z ys F)) ≤ 5 := by
    refine (Law.ex_mono _ fun z => Table.ex_mean_bobsGuess_le setting.card_talk_le (by positivity) hb plan.pos plan.enough).trans ?_
    simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_div_const, ex_sum_holes (fun x => pos.le.trans (lower x)) upper]
    linarith [(div_le_one hb).2 short]
  refine le_trans ?_ (Law.ex_mono _ fun z => Law.ex_mono _ (each z))
  simp only [Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  change ind Light * _ - _ ≤ _
  by_cases light : Light
  · have unfair := (le_div_iff₀' hL).1 (pr_unfair_le setting plan sel E new dense lower upper tilt hole light)
    rw [ind_of light]; linarith
  · rw [ind_of_not light]; linarith

end ShortCollisions.Selection
