import ShortCollisions.Selection.Covering
import ShortCollisions.Selection.Table

/-!
# Bob executes the selector, and asks Alice at the holes

He does so on `k` public tuples of targets. After each conversation he needs no more help to list all the tuples that would have led
to the same one, and from these cells he forms his guess.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

variable {Ω Q R V X ι : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype ι]
  {M : Model Ω Q R V}

theorem Model.preference_nonneg (M : Model Ω Q R V) (sel : Selector Q R ι) (T : ℕ) (F : Ω) (v : V) : 0 ≤ M.preference sel T F v :=
  mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg _ _)

/-- A vertex can be selected only when it is among the targets. -/
theorem Model.preference_le (M : Model Ω Q R V) (sel : Selector Q R ι) (T : ℕ) (F : Ω) (v : V) : M.preference sel T F v ≤ card ι := by
  have pos : (0 : ℝ) < card V := Nat.cast_pos.2 card_pos
  have each (i : ι) : ((unif (ι → R)).pr fun y => M.vertex (y i) = v) ≤ 1 / card V := by
    rw [unif_fun, Law.pr_pi_apply (fun _ : ι => unif R) i (M.vertex · = v), M.pr_vertex (· = v), count_eq]
  rw [Model.preference, ← le_div_iff₀' pos, ← mul_one_div]
  exact (Law.pr_mono _ fun _ h => h.imp fun _ h => h.2).trans (Law.pr_exists_le_card_mul_const _ each)

namespace Selection.Table
variable (tb : Table M X) (sel : Selector Q R ι) (T : ℕ) {k : ℕ}

/-- The weight of an entry: how likely the selector is to read it. This is the paper's `w`. -/
def weight (F : Ω) (x : X) : ℝ := (unif (ι → R)).pr fun y => tb.Reads (sel y) T F x

/-- The conversation on the targets `y`: the holes that Bob asks about, and the target that is selected. -/
def talk (z : X → Bool) (F : Ω) (y : ι → R) : X ⊕ ι × V → Prop :=
  Sum.elim (fun x => z x ∧ tb.Reads (sel y) T F x) fun p => (sel y).result (M.answer F) T = some p.1 ∧ M.vertex (y p.1) = p.2

/-- The entries that Bob knows after the conversations on the tuples `ys`. -/
def heard (z : X → Bool) (ys : Fin k → ι → R) (F : Ω) (x : X) : Prop := z x = false ∨ ∃ j, tb.Reads (sel (ys j)) T F x

/-- His guess after those conversations. -/
def bobsGuess (b : ℝ) (z : X → Bool) (ys : Fin k → ι → R) (F : Ω) : V → ℝ :=
  guess M.vertex b fun j => (tb.talk sel T z F · = tb.talk sel T z F (ys j))

theorem sum_weight_le [Fintype X] (F : Ω) : ∑ x, tb.weight sel T F x ≤ T :=
  (ex_count (unif (ι → R)) fun y => tb.Reads (sel y) T F).ge.trans (Law.ex_le_const _ fun y => tb.count_reads_le (sel y) T F)

variable {tb sel T} {z : X → Bool} {F F' : Ω} {b L : ℝ}

omit [Fintype ι] in
theorem Agree.talk_eq {y : ι → R} (h : tb.Agree (tb.Reads (sel y) T F) F F') : tb.talk sel T z F' y = tb.talk sel T z F y := by
  rw [talk, talk, h.reads_eq, Strategy.result_eq h.view_eq]

/-- **The rectangle property**: what Bob has heard determines his guess. -/
theorem bobsGuess_congr {ys : Fin k → ι → R} (h : tb.Agree (tb.heard sel T z ys F) F F') :
    tb.heard sel T z ys F' = tb.heard sel T z ys F ∧ tb.bobsGuess sel T b z ys F' = tb.bobsGuess sel T b z ys F := by
  have sample {F F'} (h : tb.Agree (tb.heard sel T z ys F) F F') (j) : tb.Agree (tb.Reads (sel (ys j)) T F) F F' :=
    h.mono fun _ hx => .inr ⟨j, hx⟩
  have same : tb.heard sel T z ys F' = tb.heard sel T z ys F := funext fun x => by simp only [heard, fun j => (sample h j).reads_eq]
  -- Any other tuple of the cell asks about the same holes.
  have cell {F F'} (h : tb.Agree (tb.heard sel T z ys F) F F') {y j} (e : tb.talk sel T z F y = tb.talk sel T z F (ys j)) :
      tb.talk sel T z F' y = tb.talk sel T z F' (ys j) := by
    have other : tb.Agree (tb.Reads (sel y) T F) F F' := h.mono fun x hx => by
      by_cases hole : z x = true
      · exact .inr ⟨j, ((congrFun e (.inl x)).mp ⟨hole, hx⟩).2⟩
      · exact .inl (by simpa using hole)
    rw [other.talk_eq, (sample h j).talk_eq, e]
  exact ⟨same, congrArg (guess M.vertex b) (funext fun j => funext fun y => propext ⟨cell (same.symm ▸ h.symm), cell h⟩)⟩

/-- The guess is large where the selector's preference is. -/
theorem le_ex_log_bobsGuess (sixteen : 16 ≤ card V) (hb : 0 < b) (hk : 0 < k) (enough : card ι ≤ k * b) (v : V) :
    log (1 + M.preference sel T F v / b) - 6 ≤ ((unif (ι → R)).iid (Fin k)).ex fun ys => log (tb.bobsGuess sel T b z ys F v) :=
  le_ex_log_guess M.law_vertex hb hk enough (tb.talk sel T z F) v (M.preference_nonneg sel T F v)
    (preference_le_noticed M.law_vertex _ v sixteen fun _ ⟨i, selected⟩ => ⟨i, fun _ e => ((congrFun e (.inr (i, v))).mpr selected).2⟩)

/-- Its mean is constant if `b` bounds the length of a conversation, which is `L` for each hole that it meets. -/
theorem ex_mean_bobsGuess_le [Fintype X] (small : card (X ⊕ ι × V) ≤ exp L) (hL : 0 ≤ L) (hb : 0 < b) (hk : 0 < k)
    (enough : card ι ≤ k * b) : (((unif (ι → R)).iid (Fin k)).ex fun ys => (unif V).ex (tb.bobsGuess sel T b z ys F)) ≤
      3 + 2 * ((L * (∑ x, ind (z x) * tb.weight sel T F x + 1) + 1) / b) := by
  have length : ((unif (ι → R)).ex fun y => count (tb.talk sel T z F y)) ≤ ∑ x, ind (z x) * tb.weight sel T F x + 1 := by
    refine (Law.ex_mono _ (ψ := fun y => ∑ x, ind (z x) * ind (tb.Reads (sel y) T F x) + 1) fun y => ?_).trans ?_
    · rw [count, Fintype.sum_sum_type]
      refine add_le_add (Finset.sum_le_sum fun x _ => (ind_and _ _).le) (count_le_one (p := fun p => tb.talk sel T z F y (.inr p)) ?_)
      rintro ⟨i, v⟩ ⟨j, w⟩ ⟨hi, hv⟩ ⟨hj, hw⟩
      obtain rfl : i = j := Option.some.inj (hi.symm.trans hj)
      exact congrArg _ (hv.symm.trans hw)
    · simp only [Law.ex_add, Law.ex_sum, Law.ex_const_mul, Law.ex_const]; exact le_rfl
  refine (Law.ex_comm _ _ _).le.trans
    ((Law.ex_mono _ fun v => ex_guess_le M.law_vertex hb hk enough (tb.talk sel T z F) v).trans ?_)
  rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_div_const]
  have := (ex_noticed_le M.law_vertex (tb.talk sel T z F) small).trans
    (add_le_add (mul_le_mul_of_nonneg_left length hL) le_rfl)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hb.le) (by norm_num))

end Selection.Table
end ShortCollisions
