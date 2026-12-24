import EvaluationWithoutOT.Learner.Process.Steps
import EvaluationWithoutOT.Learner.Record

/-!
# There are few heavy items to find (Lemma 6.5(b))

Marking a heavy item raises the expected number of the parties' items that are public by the threshold, so Eve soon runs
out of them. Heaviness is measured on average over her record. So the number of marks is fixed in advance, and the
process never has to abort.
-/

noncomputable section
namespace EvaluationWithoutOT.Process
open Setting

variable {Addr Req Ans Obs V Msg : Type} (E : Setting Addr Req Ans Obs) (D : Dialogue (Query Req) (Answer Ans) V Msg)

/-- Eve gets from the stage `X` to `X'` by following `rules`, which make at most `k` marks, all small. -/
structure Marking (X X' : Stage Addr Req Ans Obs V Msg) (k : ℕ) (rules : List (Record Msg Obs → Mark)) : Prop where
  few : rules.length ≤ k
  small : ∀ rule ∈ rules, ∀ σ, (rule σ).item.Small E.s E.t
  eq : X' = rules.foldl (mark E) X

/-- After `i` moves, at most `k` marks lead from `X` to `X'`, and add at most `δ` to the probability of failure. -/
structure Leads (i : ℕ) (X X' : Stage Addr Req Ans Obs V Msg) (k : ℕ) (δ : ℝ) : Prop where
  marking : ∃ rules, Marking E X X' k rules
  risk : failure E D X' i ≤ failure E D X i + δ

/-- A small item of the kind `I`, or the dummy item that Eve marks when she has nothing better. -/
structure Eligible (I : Log Req Ans → Set Item) (x : Item) : Prop where
  small : x.Small E.s E.t
  kind : x = default ∨ ∃ log, x ∈ I log

open Classical in
/-- The expected number of the items `F` that are public. -/
def learned (F : World Addr V → Finset Item) (X : Stage Addr Req Ans Obs V Msg) : ℝ :=
  (world E D).ex fun ω => ((F ω).filter (E.Public (X ω).σ.marks)).card

variable {E D} {X X' X'' : Stage Addr Req Ans Obs V Msg} {I : Log Req Ans → Set Item} {i m k k' : ℕ} {δ δ' θ : ℝ}

theorem Marking.apply {rules : List (Record Msg Obs → Mark)} (h : Marking E X X' k rules) (ω : World Addr V) :
    X' ω = ⟨rules.foldl (Record.mark (E.see ω.1)) (X ω).σ, (X ω).side⟩ := by
  rw [h.eq]
  clear h
  induction rules generalizing X with
  | nil => rfl
  | cons rule rules ih => exact ih

namespace Leads

theorem refl : Leads E D i X X 0 0 := ⟨⟨[], le_rfl, by simp, rfl⟩, (add_zero _).ge⟩

theorem single {rule : Record Msg Obs → Mark} (small : ∀ σ, (rule σ).item.Small E.s E.t)
    (risk : failure E D (mark E X rule) i ≤ failure E D X i + δ) : Leads E D i X (mark E X rule) 1 δ :=
  ⟨⟨[rule], le_rfl, List.forall_mem_singleton.2 small, rfl⟩, risk⟩

theorem mono (h : Leads E D i X X' k δ) (marks : k ≤ k') (risk : δ ≤ δ') : Leads E D i X X' k' δ' :=
  ⟨h.marking.imp fun _ h => { h with few := h.few.trans marks }, h.risk.trans (add_le_add le_rfl risk)⟩

theorem trans (h : Leads E D i X X' k δ) (h' : Leads E D i X' X'' k' δ') : Leads E D i X X'' (k + k') (δ + δ') := by
  obtain ⟨rules, first⟩ := h.marking
  obtain ⟨more, second⟩ := h'.marking
  exact ⟨⟨rules ++ more, List.length_append ▸ Nat.add_le_add first.few second.few,
    List.forall_mem_append.2 ⟨first.small, second.small⟩, by rw [List.foldl_append, second.eq, first.eq]⟩,
    by linarith [h.risk, h'.risk]⟩

theorem side_eq (h : Leads E D i X X' k δ) (ω : World Addr V) : (X' ω).side = (X ω).side := by
  obtain ⟨rules, marking⟩ := h.marking
  rw [marking.apply]

theorem later (h : Leads E D i X X' k δ) (ω : World Addr V) : (X ω).σ.marks <:+ (X' ω).σ.marks := by
  obtain ⟨rules, marking⟩ := h.marking
  rw [marking.apply]
  exact marks_suffix_foldl ..

theorem valid (h : Leads E D i X X' k δ) (valid : Valid E X i m) : Valid E X' i (m + k) := by
  obtain ⟨⟨rules, few, small, rfl⟩, -⟩ := h
  refine Valid.mono ?_ (Nat.add_le_add_left few m)
  clear few
  induction rules generalizing X m with
  | nil => exact valid
  | cons rule rules ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 small
    exact (ih (valid.mark first) rest).mono (by rw [List.length_cons]; omega)

end Leads

/-- If something is heavy, then Eve can name an item from whose marking she learns `θ` more of the parties' items. -/
theorem exists_progress (valid : Valid E X i m) (modest : E.Modest I) {F : World Addr V → Finset Item}
    (mem : ∀ ω p, ∀ x ∈ I ((X ω).log p), x ∈ F ω) (heavy : ¬NothingHeavy E D X I θ) :
    ∃ item : Record Msg Obs → Item, (∀ σ, Eligible E I (item σ)) ∧ ∀ X' : Stage Addr Req Ans Obs V Msg,
      (∀ ω, (X ω).σ.marks <:+ (X' ω).σ.marks) → (∀ ω, Marked (X' ω).σ.marks (item (X ω).σ)) →
      learned E D F X + θ ≤ learned E D F X' := by
  classical
  obtain ⟨p, heavy⟩ := not_forall.1 heavy
  obtain ⟨rule, heavy⟩ := not_forall.1 heavy
  rw [not_le, stateLaw, Law.pr_map, Law.pr_eq] at heavy
  refine ⟨fun σ => if Eligible E I (rule (σ, True)) then rule (σ, True) else default, fun σ => ?_,
    fun X' later marked => ?_⟩
  · dsimp only
    split_ifs with eligible
    exacts [eligible, ⟨Nat.zero_le _, .inl rfl⟩]
  -- No public item is lost, and whenever the rule names a private item, there is one more.
  refine (add_le_add le_rfl heavy.le).trans ((Law.ex_add ..).symm.trans_le (Law.ex_mono _ fun ω => ?_))
  have kept : (F ω).filter (E.Public (X ω).σ.marks) ⊆ (F ω).filter (E.Public (X' ω).σ.marks) :=
    Finset.monotone_filter_right _ fun _ _ => Or.imp_left (marked_mono (later ω))
  split_ifs with hit
  · obtain ⟨good, has, new⟩ := hit
    simp only [summary] at good has new
    rw [eq_true good] at has new
    have eligible : Eligible E I (rule ((X ω).σ, True)) :=
      ⟨modest.small (valid.before ω p) (valid.agrees ω p).fits _ has, .inr ⟨_, has⟩⟩
    have more := Finset.card_le_card (Finset.insert_subset
      (Finset.mem_filter.2 ⟨mem ω p _ has, Or.inl (by simpa only [ite_eq_left eligible] using marked ω)⟩) kept)
    rw [Finset.card_insert_of_notMem fun hx => new (Finset.mem_filter.1 hx).2] at more
    exact_mod_cast more
  · simpa using Finset.card_le_card kept

/-- **Lemma 6.5(b).** Suppose that Eve can mark any item of the kind `I` and restore the invariant `P`, at the cost of
`k` marks and a risk `δ`. Then after doing so at most `2 N / θ` times, she finds no such item heavier than `θ`. -/
theorem exists_nothingHeavy (valid : Valid E X i m) (modest : E.Modest I) {K : ℕ} (enough : 2 * E.N < K * θ)
    (nonneg : 0 ≤ δ) {P : Stage Addr Req Ans Obs V Msg → Prop} (start : P X)
    (step : ∀ X', Valid E X' i (m + K * k) → P X' → ∀ item : Record Msg Obs → Item, (∀ σ, Eligible E I (item σ)) →
      ∃ X'', Leads E D i X' X'' k δ ∧ P X'' ∧ ∀ ω, Marked (X'' ω).σ.marks (item (X' ω).σ)) :
    ∃ X', Leads E D i X X' (K * k) (K * δ) ∧ P X' ∧ NothingHeavy E D X' I θ := by
  choose F card all using fun ω => (Few.bool.bind fun p _ => valid.few modest ω p).exists_finset
  by_contra never
  -- Otherwise she would learn `θ` more items `K` times.
  have progress : ∀ j ≤ K, ∃ X', Leads E D i X X' (j * k) (j * δ) ∧ P X' ∧ j * θ ≤ learned E D F X' := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨X, Leads.refl.mono (Nat.zero_le _) (by simp), start,
        by simpa [learned] using Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _⟩
    | succ j ih =>
      have le := Nat.le_of_succ_le hj
      obtain ⟨X', leads, invariant, bound⟩ := ih le
      have within := leads.mono (Nat.mul_le_mul_right k le) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) nonneg)
      obtain ⟨item, eligible, gain⟩ := exists_progress (within.valid valid) modest (F := F)
        (fun ω p x hx => (all ω).subset ⟨p, trivial, by rwa [State.log, leads.side_eq] at hx⟩)
        fun light => never ⟨X', within, invariant, light⟩
      obtain ⟨X'', next, invariant, marked⟩ := step X' (within.valid valid) invariant item eligible
      rw [Nat.succ_mul, Nat.cast_succ, add_one_mul, add_one_mul]
      exact ⟨X'', leads.trans next, invariant, (add_le_add bound le_rfl).trans (gain X'' next.later marked)⟩
  -- But the parties have only `2 N` items.
  obtain ⟨X', -, -, bound⟩ := progress K le_rfl
  have total : learned E D F X' ≤ (2 * E.N : ℕ) :=
    Law.ex_le_const _ fun ω => Nat.cast_le.2 ((@Finset.card_filter_le _ _ _ (_)).trans (card ω))
  push_cast at total
  linarith

end EvaluationWithoutOT.Process
