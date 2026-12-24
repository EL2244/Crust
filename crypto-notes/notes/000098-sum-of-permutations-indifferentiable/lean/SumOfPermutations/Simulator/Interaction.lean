import SumOfPermutations.Simulator.Exactness
import SumOfPermutations.Simulator.Cost
import SumOfPermutations.AddingUp.Exact

/-!
# The simulator is almost the exact one, and it is cheap on average (Lemma 9.5)

We follow the simulator through a whole interaction with a random coloring `F`.
-/

noncomputable section
namespace SumOfPermutations.Sim
open Finset Function Cryptography
open scoped Classical
variable {Γ : Graph} {K : Type} {m : Memory Γ K} {B : K × Γ.X → Law Γ.Y} {q : ℕ}

def Memory.view (m : Memory Γ K) (k : K) : Table Γ := table (m.tables k)

theorem Memory.view_append (m : Memory Γ K) (k : K) (e : Entry Γ) (t c : ℕ) :
    view ⟨update m.tables k (m.tables k ++ [e]), t, c⟩ = update m.view k (insert e (m.view k)) := by
  ext k' e'
  obtain rfl | ne := eq_or_ne k' k <;> simp [view, or_comm, *]

theorem not_answers_of_isOpen {T : List (Entry Γ)} {e e' : Entry Γ} (h : isOpen T e) (he' : e' ∈ table T) {a : Ask Γ}
    (ha : e.Answers a) : ¬e'.Answers a := fun ha' => by
  obtain ⟨input, first, second⟩ := isOpen_iff.1 h
  obtain x | y := a
  · exact input (Table.mem_inputs.2 ⟨e', he', ha'.trans ha.symm⟩)
  · have := isUsed_iff.2 (Table.mem_used.2 ⟨e', he', ha'⟩)
    obtain rfl | rfl := Graph.mem_edge.1 ha <;> contradiction

/-- There is room for `q` more queries, both in the tables and among the values of `F` that nobody has read. -/
structure Ready (q : ℕ) (m : Memory Γ K) (B : K × Γ.X → Law Γ.Y) : Prop where
  large : 128 ≤ Γ.L
  nodup : ∀ k, (m.tables k).Nodup
  room : RoomFor q m.view
  touched : Touched B (3 * Γ.L / 128 - 2 * q - m.trials)

namespace Ready

theorem sparse (h : Ready q m B) (k : K) : Sparse (m.tables k) := ⟨h.nodup k, (h.room k).1, h.room.sparse k, h.large⟩

theorem same_tables (h : Ready (q + 1) m B) {t : ℕ} (c : ℕ) {B' : K × Γ.X → Law Γ.Y}
    (hB' : Touched B' (3 * Γ.L / 128 - 2 * q - t)) : Ready q ⟨m.tables, t, c⟩ B' :=
  ⟨h.large, h.nodup, fun k => ⟨(h.room k).1, le_trans (by simp [Memory.view]) (h.room k).2⟩, hB'⟩

theorem query (h : Ready (q + 1) m B) (i : K × Γ.X) (ν : Law Γ.Y) : Ready q m (update B i ν) :=
  h.same_tables _ ((h.touched.update i ν).mono (by push_cast; linarith))

theorem append (h : Ready (q + 1) m B) {k : K} {e : Entry Γ} (he : isOpen (m.tables k) e) {t : ℕ} (c : ℕ)
    {B' : K × Γ.X → Law Γ.Y} (hB' : Touched B' (3 * Γ.L / 128 - 2 * q - t)) :
    Ready q ⟨update m.tables k (m.tables k ++ [e]), t, c⟩ B' := by
  refine ⟨h.large, fun k' => ?_, ?_, hB'⟩
  · have new : ∀ e' ∈ m.tables k, e' ≠ e := fun e' he' same =>
      not_answers_of_isOpen he (mem_table.2 he') (a := .forward e.input) rfl (congrArg Entry.input same)
    obtain rfl | ne := eq_or_ne k' k
    · simpa [List.nodup_append, h.nodup] using new
    · simpa [ne] using h.nodup k'
  · rw [m.view_append]
    refine h.room.update fun e₁ h₁ e₂ h₂ a a₁ a₂ => ?_
    obtain rfl | old₁ := mem_insert.1 h₁ <;> obtain rfl | old₂ := mem_insert.1 h₂
    exacts [rfl, (not_answers_of_isOpen he old₂ a₁ a₂).elim, (not_answers_of_isOpen he old₁ a₂ a₁).elim,
      (h.room k).1 _ old₁ _ old₂ a a₁ a₂]

/-! ## One answer -/

/-- The expected cost of an answer. A failure is charged `w`, and the reserve for trials pays for it. -/
theorem bill_answer (h : Ready (q + 1) m B) (k : K) (a : Ask Γ) {x y u w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    {φ : Entry Γ × Memory Γ K → (K × Γ.X → Law Γ.Y) → ℝ}
    (le : ∀ e m' B', Ready q m' B' → φ (e, m') B' ≤ u + w * ((1 / 2) ^ m'.trials / 3 + m'.missing k a)) :
    (answer m k a).bill x y φ B ≤ u + w * (1 / 2) ^ m.trials / 3 + 3 / 2 * (13 * x + y) := by
  rw [answer]
  split <;> rename_i old
  · refine (le _ m B (h.same_tables _ (h.touched.mono (by push_cast; linarith)))).trans ?_
    rw [Memory.missing, old, Option.isSome_some, ite_eq_left rfl]
    linarith
  · rw [Proc.bill_bind]
    refine ((h.sparse k).bill_search old (j := 3 * Γ.L / 128 - 2 * q) (u := u) (by simp) hx hy hw
      (fun t c e B' hB' answers isOpen => (le _ _ B' (h.append isOpen c hB')).trans_eq ?_)
      (fun c B' hB' => (le _ _ B' (h.same_tables (t := 0) c (by simpa using hB'))).trans_eq ?_) _ _
      (h.touched.mono (by push_cast; linarith))).trans_eq (by ring)
    · rw [Memory.missing, ite_eq_left (isSome_lookup.2 ⟨e, by simp, answers⟩)]
      ring
    · rw [Memory.missing, old, ite_eq_right (by simp)]
      ring

/-- If a failure pays 1, then an answer pays as much as that of the exact simulator, up to the reserve for calls. -/
theorem answer_exact (h : Ready q m B) (F : K × Γ.X → Γ.Y) (k : K) (a : Ask Γ) {f : Entry Γ → (K → Table Γ) → ℝ}
    (hf : ∀ e T, 0 ≤ f e T ∧ f e T ≤ 1) :
    ∑ e, (m.view k).chance (fun x => Γ.color (F (k, x))) a e * f e (update m.view k (insert e (m.view k))) - (5 / 6) ^ m.calls ≤
      ((answer m k a).run F).ex fun r => f r.1 r.2.view + r.2.missing k a - (5 / 6) ^ r.2.calls := by
  have nonneg (m' : Memory Γ K) : 0 ≤ m'.missing k a := by rw [Memory.missing]; split_ifs <;> norm_num
  rw [answer]
  split <;> rename_i old
  · rename_i e
    have mem : e ∈ m.view k := mem_table.2 (List.mem_of_find?_eq_some old)
    rw [(h.room k).1.sum_chance_old mem (by simpa using List.find?_some old), insert_eq_of_mem mem, update_eq_self]
    simpa using nonneg m
  · rw [Proc.run_bind, Law.ex_bind]
    refine ((h.sparse k).search_exact F k a old (fun e => hf e _) (m.trials + 2) m.calls).trans (Law.ex_mono _ ?_)
    rintro ⟨t, c, _ | e⟩
    · simp [Memory.missing, old, hf]
    · simp [m.view_append, nonneg]

/-! ## The whole interaction -/

/-- The distinguisher and the simulator together make at most `3 q / 2` queries on average. -/
theorem bill_queries (h : Ready q m B) {D : Distinguisher Γ K} (hD : D.AtMost q) {y : ℝ} (hy : 0 ≤ y) :
    ((simulator Γ K).interact D m).bill 0 y (fun _ _ => 0) B ≤ 3 / 2 * q * y := by
  induction D generalizing q m B with
  | ret b => exact (by positivity : (0 : ℝ) ≤ 3 / 2 * q * y)
  | ask c next ih =>
    obtain _ | q := q
    · exact hD.elim
    push_cast
    obtain i | ⟨k, a⟩ := c <;> rw [Procedure.interact, Proc.bill_bind]
    · exact (add_le_add le_rfl (Law.ex_le_const _ fun _ => ih _ (h.query i _) (hD _))).trans (by linarith)
    · exact (h.bill_answer k a (u := 3 / 2 * q * y) le_rfl hy le_rfl fun e m' B' h' => by
        simpa using ih _ h' (hD _)).trans (by linarith)

/-- Each answer takes at most 20 ticks on average. -/
theorem bill_last (h : Ready (q + 1) m B) {A : QueryAlg _ (Answer Γ) (K × Ask Γ)} (hA : A.AtMost q) :
    ((simulator Γ K).interact (A.bind fun a => .ask (.inr a) fun _ => .ret true) m).bill 1 0 (fun _ _ => 0) B ≤
      ((simulator Γ K).interact (A.bind fun _ => .ret true) m).bill 1 0 (fun _ _ => 0) B + 20 := by
  induction A generalizing q m B with
  | ret a =>
    simp only [QueryAlg.bind, Procedure.interact, Proc.bill_bind, Proc.bill_pure]
    exact (h.bill_answer a.1 a.2 (u := 0) zero_le_one le_rfl le_rfl (by simp)).trans (by norm_num)
  | ask c next ih =>
    obtain _ | q := q
    · exact hA.elim
    obtain i | ⟨k, a⟩ := c <;> simp only [QueryAlg.bind, Procedure.interact, Proc.bill_bind] <;>
      refine (Proc.bill_eq_add _ _).trans_le (add_le_add le_rfl ?_)
    · rw [Proc.bill_query, zero_add]
      exact Law.ex_le_const _ fun _ => sub_le_iff_le_add'.2 (ih _ (h.query i _) (hA _))
    · exact (h.bill_answer k a (u := 20) le_rfl le_rfl le_rfl fun e m' B' h' => by
        linarith [ih (.inr e) h' (hA _)]).trans (by norm_num)

end Ready

/-- The probability of acceptance with the exact simulator, where that has a meaning: `F` is a coloring and the tables
have room. -/
def target (q : ℕ) (F : K × Γ.X → Γ.Y) (D : Distinguisher Γ K) (T : K → Table Γ) : ℝ :=
  if (∀ i, Γ.value (Γ.color (F i)) = F i) ∧ RoomFor q T then exactAccept (fun k x => Γ.color (F (k, x))) D T else 0

theorem target_ask {T : K → Table Γ} (room : RoomFor (q + 1) T) (F : K × Γ.X → Γ.Y) (k : K) (a : Ask Γ)
    (next : Answer Γ → Distinguisher Γ K) : target (q + 1) F (.ask (.inr (k, a)) next) T =
      ∑ e, (T k).chance (fun x => Γ.color (F (k, x))) a e * target q F (next (.inr e)) (update T k (insert e (T k))) := by
  by_cases coloring : ∀ i, Γ.value (Γ.color (F i)) = F i
  · rw [target, ite_eq_left ⟨coloring, room⟩, exactAccept]
    refine sum_congr rfl fun e _ => ?_
    by_cases possible : (T k).chance (fun x => Γ.color (F (k, x))) a e = 0
    · rw [possible, zero_mul, zero_mul]
    · rw [target, ite_eq_left ⟨coloring, room.update ((room k).1.insert_of_chance (room.sparse k) possible)⟩]
  · simp only [target, coloring, false_and, ite_false, mul_zero, sum_const_zero]

/-- The distinguisher accepts at least as often as with the exact simulator, up to the two reserves. -/
theorem Ready.target_le [Finite K] (h : Ready q m B) {D : Distinguisher Γ K} (hD : D.AtMost q) :
    ((Law.pi B).ex fun F => target q F D m.view - (((simulator Γ K).interact D m).run F).pr (· = true)) ≤
      (5 / 6) ^ m.calls + (1 / 2) ^ m.trials / 3 := by
  induction D generalizing q m B with
  | ret b =>
    refine (Law.ex_le_const (c := 0) _ fun F => ?_).trans (by positivity)
    simp only [target, exactAccept, Procedure.interact, Proc.run_pure, Law.pr_pure]
    split_ifs <;> norm_num
  | ask c next ih =>
    obtain _ | q := q
    · exact hD.elim
    let gap (r : Answer Γ) (m' : Memory Γ K) (F : K × Γ.X → Γ.Y) : ℝ :=
      target q F (next r) m'.view - (((simulator Γ K).interact (next r) m').run F).pr (· = true)
    obtain ⟨k, x⟩ | ⟨k, a⟩ := c
    · refine le_trans (le_of_eq ?_) ((B (k, x)).ex_le_const fun y => ih (.inl y) (h.query (k, x) (.pure y)) (hD _))
      refine .trans (Law.ex_congr _ fun F => congrArg₂ _ ?_ rfl) (Proc.ex_pi_reveal B (k, x) fun y => gap (.inl y) m).symm
      simp only [target, h.room, (h.query (k, x) (B (k, x))).room, and_true]
      exact ite_congr rfl (fun coloring => by rw [exactAccept, coloring]) fun _ => rfl
    -- For each `F` the answer is exact unless a credit runs out, and for a random `F` that is rare.
    let due (r : Entry Γ × Memory Γ K) (F) : ℝ := gap (.inr r.1) r.2 F + (r.2.missing k a - (5 / 6) ^ r.2.calls)
    have rare := h.bill_answer k a (u := 0) le_rfl le_rfl zero_le_one (φ := fun r B' => (Law.pi B').ex (due r))
      fun e m' B' h' => by
        rw [Law.ex_add, Law.ex_const]
        linarith [show (Law.pi B').ex (gap (.inr e) m') ≤ _ from ih (.inr e) h' (hD _)]
    rw [Proc.bill_eq_ex] at rare
    refine (Law.ex_mono _ (ψ := fun F => ((answer m k a).run F).ex (due · F) + (5 / 6) ^ m.calls) fun F => ?_).trans ?_
    · have exact := h.answer_exact F k a (f := fun e => target q F (next (.inr e))) fun e T => by
        rw [target]
        split_ifs with fine
        exacts [fine.2.exactAccept_mem _ (hD _), ⟨le_rfl, zero_le_one⟩]
      rw [target_ask h.room, Procedure.interact, Proc.run_bind, Law.pr_bind,
        show (simulator Γ K).answer m (k, a) = answer m k a from rfl]
      simp only [due, gap, Law.ex_add, Law.ex_sub] at exact ⊢
      linarith
    · rw [Law.ex_add, Law.ex_const]
      linarith

end SumOfPermutations.Sim
