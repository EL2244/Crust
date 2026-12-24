import ShortCollisions.Selection.Table

/-!
# A random table cannot be compressed

The paper encodes the erased answers and counts the encodings. Here Bob bets on them instead, which is the same thing: an answer
that he could write with `n` fewer bits multiplies his capital by `2ⁿ`. He knows part of the table, replays the sequence of queries,
and spreads his capital over the possible answers in proportion to a weight `f`. For a uniform oracle he makes no profit on average.
-/

noncomputable section
namespace ShortCollisions.Selection.Table
open Real Fintype

variable {Ω Q R V X I : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] {M : Model Ω Q R V}
  (tb : Table M X) (E : Exploration M I) (T : ℕ)

/-- The entries that Bob knows at position `i`, if he knew those in `base` at the start. -/
def knownAt (base : X → Prop) (F : Ω) (i : I) (x : X) : Prop :=
  base x ∨ ∃ j, E.rank j < E.rank i ∧ tb.entry F (E.query F j) = x

/-- The logarithm of the factor by which a bet at position `i` multiplies his capital. Only fair bets count. -/
def profit (base : X → Prop) (f : V → ℝ) (F : Ω) (i : I) : ℝ :=
  ind (tb.Fair T (tb.knownAt E base F i) F (E.query F i)) * log (f (M.vertex (E.answer F i)) / (64 * (unif V).ex f))

variable {tb E T}

theorem Agree.sameBefore {base : X → Prop} {F F' : Ω} {i : I} (h : tb.Agree (tb.knownAt E base F i) F F') : E.SameBefore i F F' :=
  fun j lt => h.answer_eq (.inr ⟨j, lt, rfl⟩)

theorem knownAt_congr (base : X → Prop) {F F' : Ω} {i : I} (h : E.SameBefore i F F') :
    tb.knownAt E base F' i = tb.knownAt E base F i :=
  funext fun _ => propext (or_congr_right (exists_congr fun j => and_congr_right fun lt => by
    rw [h.query_eq lt.le, tb.entry_congr F F' _ (h j lt)]))

/-- Bob knows everything about a bet except its outcome. -/
theorem Agree.profit_eq {base : X → Prop} {F F' : Ω} {i : I} (h : tb.Agree (tb.knownAt E base F i) F F') (f : V → ℝ) :
    tb.profit E T base f F' i = ind (tb.Fair T (tb.knownAt E base F i) F (E.query F i)) *
      log (f (M.vertex (M.answer F' (E.query F i))) / (64 * (unif V).ex f)) := by
  rw [profit, knownAt_congr base h.sameBefore, h.fair_eq, Exploration.answer, h.sameBefore.query_eq le_rfl]

/-- One bet does not increase the expected capital. -/
theorem ex_exp_profit_le (base : X → Prop) {f : V → ℝ} (one_le : ∀ v, 1 ≤ f v) (moderate : ∀ v, f v ≤ 2 * T) (F : Ω) (i : I) :
    ((unif Ω).ex fun F' => ind (tb.Agree (tb.knownAt E base F i) F F') * exp (tb.profit E T base f F' i)) ≤
      (unif Ω).pr (tb.Agree (tb.knownAt E base F i) F) := by
  classical
  by_cases fair : tb.Fair T (tb.knownAt E base F i) F (E.query F i)
  · have pos : 0 < 64 * (unif V).ex f := by linarith [(unif V).const_le_ex one_le]
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (Law.pr_nonneg _ _) ((div_le_one pos).2 (fair f one_le moderate)))
    rw [← Law.ex_div_const, Law.pr_mul_ex_cond]
    refine Law.ex_congr _ fun F' => ?_
    split_ifs with h
    · rw [h.profit_eq, ind_of h, ind_of fair, one_mul, one_mul, exp_log (div_pos (one_pos.trans_le (one_le _)) pos)]
    · rw [ind_of_not h, zero_mul]
  · rw [← ex_ind]
    exact Law.ex_mono _ fun F' =>
      ((ind_mul_congr (y := 1) fun h => by rw [h.profit_eq, ind_of_not fair, zero_mul, exp_zero]).trans (mul_one _)).le

/-- **Bob makes no profit on a uniform oracle.** The entries `base` may be found adaptively, and they determine the weight. -/
theorem gambling [Fintype I] {base : Ω → X → Prop} {f : Ω → V → ℝ} {bets : Ω → I → Prop} (one_le : ∀ F v, 1 ≤ f F v)
    (moderate : ∀ F v, f F v ≤ 2 * T) (settled : ∀ F F', tb.Agree (base F) F F' → base F' = base F ∧ f F' = f F)
    (predictable : ∀ F F' i, tb.Agree (base F) F F' → E.SameBefore i F F' → (bets F' i ↔ bets F i)) :
    ExpTail fun F => ∑ i, ind (bets F i) * tb.profit E T (base F) (f F) F i := by
  classical
  let gain (F : Ω) (i : I) : ℝ := ind (bets F i) * tb.profit E T (base F) (f F) F i
  -- Add the bets one at a time, in the order in which they are made.
  suffices h : ∀ s : Finset I, ExpTail fun F => ∑ i ∈ s, gain F i from h Finset.univ
  intro s
  induction s using Finset.induction_on_max_value E.rank with
  | empty => simp [ExpTail]
  | insert i s fresh last ih =>
    -- Group the oracles by what Bob knows before the last bet. Within a group his capital so far is fixed, and the bet is fair.
    let same (F F' : Ω) : Prop := tb.Agree (tb.knownAt E (base F) F i) F F'
    have start {F F'} (h : same F F') : tb.Agree (base F) F F' := Agree.mono h fun _ => .inl
    have known {F F'} (h : same F F') : tb.knownAt E (base F') F' i = tb.knownAt E (base F) F i := by
      rw [(settled F F' (start h)).1, knownAt_congr _ (Agree.sameBefore h)]
    have equivalence : Equivalence same :=
      ⟨fun _ _ _ => rfl, fun h x hx => (h x (known h ▸ hx)).symm, fun h h' x hx => (h' x ((known h).symm ▸ hx)).trans (h x hx)⟩
    have past {F F'} (h : same F F') : ∑ j ∈ s, gain F' j = ∑ j ∈ s, gain F j := Finset.sum_congr rfl fun j hj => by
      have lt : E.rank j < E.rank i := (last j hj).lt_of_ne fun e => fresh (E.rank_injective e ▸ hj)
      have earlier : tb.Agree (tb.knownAt E (base F) F j) F F' :=
        Agree.mono h fun _ => Or.imp_right fun ⟨k, hk, e⟩ => ⟨k, hk.trans lt, e⟩
      simp only [gain]
      rw [predictable F F' j (start h) earlier.sameBefore, (settled F F' (start h)).1, (settled F F' (start h)).2,
        earlier.profit_eq, Agree.sameBefore h j lt]
      rfl
    refine le_trans (ex_le_of_fibres same same (fun _ => (exp_pos _).le) fun F _ => ?_) ih
    simp only [classes_eq_iff equivalence]
    calc ((unif Ω).ex fun F' => ind (same F F') * exp (∑ j ∈ insert i s, gain F' j))
        = ((unif Ω).ex fun F' => ind (same F F') * exp (ind (bets F i) * tb.profit E T (base F) (f F) F' i)) *
            exp (∑ j ∈ s, gain F j) := by
          simp only [← Law.ex_mul_const, mul_assoc]
          refine Law.ex_congr _ fun F' => ind_mul_congr fun h => ?_
          rw [Finset.sum_insert fresh, past h, exp_add]
          simp only [gain]
          rw [predictable F F' i (start h) (Agree.sameBefore h), (settled F F' (start h)).1, (settled F F' (start h)).2]
      _ ≤ (unif Ω).pr (same F) * exp (∑ j ∈ s, gain F j) := by
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          by_cases bet : bets F i
          · simpa only [ind_of bet, one_mul] using ex_exp_profit_le (tb := tb) (E := E) (base F) (one_le F) (moderate F) F i
          · simp only [ind_of_not bet, zero_mul, exp_zero, mul_one]; exact le_rfl
      _ = _ := by
          rw [← ex_ind, ← Law.ex_mul_const]
          exact Law.ex_congr _ fun F' => ind_mul_congr fun h => by rw [past h]

end ShortCollisions.Selection.Table
