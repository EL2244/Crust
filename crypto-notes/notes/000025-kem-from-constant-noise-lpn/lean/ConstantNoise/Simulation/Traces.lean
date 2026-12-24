import ConstantNoise.Definitions.Machine
import ConstantNoise.Background.Strings

/-!
# The queries of a run

Once all random choices of a game are fixed, the answer to a query is a function of this query and the earlier ones. A
*history* is the list of the queries, with the latest first.
-/

noncomputable section
namespace ConstantNoise
variable {Q X : Type} {O O' O₁ O₂ : List Q → Q → Tape} {P : List Q → Q → Prop} {history earlier : List Q}

open Classical in
/-- The indicator of an event. -/
def oneIf (p : Prop) : ℝ := if p then 1 else 0

theorem pr_eq_ex (μ : Law X) (E : X → Prop) : μ.pr E = μ.ex fun x => oneIf (E x) := by unfold Law.pr oneIf; rfl

theorem oneIf_pos {p : Prop} (h : p) : oneIf p = 1 := ite_eq_left h

theorem oneIf_neg {p : Prop} (h : ¬ p) : oneIf p = 0 := ite_eq_right h

theorem oneIf_nonneg (p : Prop) : 0 ≤ oneIf p := by unfold oneIf; split_ifs <;> norm_num

theorem oneIf_le_one (p : Prop) : oneIf p ≤ 1 := by unfold oneIf; split_ifs <;> norm_num

/-- A bound that holds under a condition always holds if 1 is added where the condition fails. -/
theorem le_add_oneIf_not {p : Prop} {a b : ℝ} (le_one : a ≤ 1) (nonneg : 0 ≤ b) (h : p → a ≤ b) : a ≤ b + oneIf (¬ p) := by
  by_cases holds : p
  · exact le_add_of_le_of_nonneg (h holds) (oneIf_nonneg _)
  · exact le_add_of_nonneg_of_le nonneg (le_one.trans (oneIf_pos holds).ge)

/-- At some moment, the earlier queries and the new query satisfy `P`. -/
def Happens (P : List Q → Q → Prop) (history : List Q) : Prop := ∃ earlier q, q :: earlier <:+ history ∧ P earlier q

theorem Happens.now {q : Q} (h : P earlier q) : Happens P (q :: earlier) := ⟨earlier, q, List.suffix_refl _, h⟩

theorem Happens.later (h : Happens P earlier) (suffix : earlier <:+ history) : Happens P history :=
  let ⟨e, q, s, p⟩ := h
  ⟨e, q, s.trans suffix, p⟩

/-- A property that holds in the end, but not at the start, comes to hold at some moment. -/
theorem happens_first {P : List Q → Prop} (start : ¬ P []) (h : P history) :
    Happens (fun earlier q => ¬ P earlier ∧ P (q :: earlier)) history := by
  induction history with
  | nil => exact absurd h start
  | cons q earlier ih =>
    by_cases old : P earlier
    · exact (ih old).later (List.suffix_cons _ _)
    · exact .now ⟨old, h⟩

/-- `P` happens at a moment when no query in `S` has been answered yet. -/
def Before (S : Q → Prop) (P : List Q → Q → Prop) : List Q → Prop :=
  Happens fun earlier q => (¬ ∃ q' ∈ earlier, S q') ∧ P earlier q

theorem Before.mem {S : Q → Prop} (h : Before S P history) : ∃ q ∈ history, ∃ earlier, P earlier q :=
  let ⟨earlier, q, suffix, _, holds⟩ := h
  ⟨q, suffix.subset List.mem_cons_self, earlier, holds⟩

namespace Strategy

/-- The law of the output and the history. -/
def trace (O : List Q → Q → Tape) : Strategy Q → List Q → Law (Tape × List Q)
  | output y, earlier => .pure (y, earlier)
  | draw l next, earlier => (unif (Str l)).bind fun x => (next x).trace O earlier
  | ask q next, earlier => (next (O earlier q)).trace O (q :: earlier)

/-- The law of the history of a whole run. -/
def queries (A : Strategy Q) (O : List Q → Q → Tape) : Law (List Q) := (A.trace O []).map Prod.snd

variable (A : Strategy Q)

theorem run_eq_trace : A.run (fun earlier q => .pure (O earlier q)) earlier = (A.trace O earlier).map Prod.fst := by
  induction A generalizing earlier with
  | output y => rfl
  | draw l next ih => rw [run, trace, Law.bind_map]; exact Law.bind_congr _ fun x => ih x
  | ask q next ih => rw [run, trace, Law.pure_bind, ih]

theorem suffix_of_mem_trace {r : Tape × List Q} (h : r ∈ (A.trace O earlier).support) : earlier <:+ r.2 := by
  induction A generalizing earlier with
  | output y => rw [trace, Law.support_pure, Finset.mem_singleton] at h; rw [h]
  | draw l next ih => obtain ⟨x, -, h⟩ := Law.mem_support_bind.1 h; exact ih x h
  | ask q next ih => exact (List.suffix_cons q earlier).trans (ih _ h)

/-- Two oracles give an event the same probability if they differ only when the event is already decided. -/
theorem pr_trace_congr {E : Tape × List Q → Prop}
    (h : ∀ earlier q, O earlier q = O' earlier q ∨ ∃ decided : Prop, ∀ r, q :: earlier <:+ r.2 → (E r ↔ decided)) :
    (A.trace O earlier).pr E = (A.trace O' earlier).pr E := by
  induction A generalizing earlier with
  | output y => rfl
  | draw l next ih => simp only [trace, Law.pr_bind, ih]
  | ask q next ih =>
    rw [trace, trace]
    rcases h earlier q with same | ⟨decided, iff⟩
    · rw [same, ih]
    · have fixed (A : Strategy Q) (O) : (A.trace O (q :: earlier)).pr E = (A.trace O (q :: earlier)).pr fun _ => decided :=
        Law.pr_congr_support _ fun r hr => iff r (A.suffix_of_mem_trace hr)
      rw [fixed, fixed]
      simp only [Law.pr, Law.ex_const]

/-- What happens before the first query in `S` is answered does not depend on the answers from then on. -/
theorem pr_before_congr {S : Q → Prop} (h : ∀ earlier q, (¬ ∃ q' ∈ q :: earlier, S q') → O earlier q = O' earlier q) :
    (A.queries O).pr (Before S P) = (A.queries O').pr (Before S P) := by
  refine A.pr_trace_congr (E := fun r => Before S P r.2) fun earlier q => ?_
  by_cases asked : ∃ q' ∈ q :: earlier, S q'
  · refine .inr ⟨Before S P (q :: earlier), fun r suffix => ⟨?_, fun h => Happens.later h suffix⟩⟩
    rintro ⟨e, p, s, fresh, holds⟩
    refine ⟨e, p, ?_, fresh, holds⟩
    rcases List.suffix_or_suffix_of_suffix s suffix with le | ge
    · exact le
    rcases List.suffix_cons_iff.1 ge with same | inside
    · rw [same]
    · exact absurd (asked.imp fun q' h => ⟨inside.subset h.1, h.2⟩) fresh
  · exact .inl (h earlier q asked)

/-- **Identical until bad.** If two games both agree with a third one until a bad event, then the probability of this
event in the third game bounds their difference. -/
theorem abs_sub_le_pr_bad {Bad : List Q → Prop} (stays : ∀ earlier history, earlier <:+ history → Bad earlier → Bad history)
    (h₁ : ∀ earlier q, ¬ Bad (q :: earlier) → O₁ earlier q = O earlier q)
    (h₂ : ∀ earlier q, ¬ Bad (q :: earlier) → O₂ earlier q = O earlier q) (E : Tape → Prop) :
    |(A.trace O₁ []).pr (E ·.1) - (A.trace O₂ []).pr (E ·.1)| ≤ (A.queries O).pr Bad := by
  have lower {O'} (h : ∀ earlier q, ¬ Bad (q :: earlier) → O' earlier q = O earlier q) (E : Tape → Prop) :
      ((A.trace O []).pr fun r => ¬ Bad r.2 ∧ E r.1) ≤ (A.trace O' []).pr (E ·.1) := by
    rw [← A.pr_trace_congr (O := O') fun earlier q => ?_]
    · exact Law.pr_mono _ fun _ => And.right
    · by_cases bad : Bad (q :: earlier)
      · exact .inr ⟨False, fun r suffix => iff_false_intro fun h => h.1 (stays _ _ suffix bad)⟩
      · exact .inl (h earlier q bad)
  have total := (A.trace O []).pr_and_add_pr_and_not (fun r => ¬ Bad r.2) (E ·.1)
  have no₁ := lower h₁ fun y => ¬ E y
  have no₂ := lower h₂ fun y => ¬ E y
  rw [Law.pr_not] at total no₁ no₂
  rw [queries, Law.pr_map, abs_le]
  constructor <;> linarith [lower h₁ E, lower h₂ E]

/-! ## Limits on the queries -/

/-- Every query satisfies `ok`, whatever the random bits and the answers are. -/
def AsksOnly (ok : Q → Prop) : Strategy Q → Prop
  | output _ => True
  | draw _ next => ∀ x, (next x).AsksOnly ok
  | ask q next => ok q ∧ ∀ x, (next x).AsksOnly ok

variable {A} {kind : Q → Prop} {m m' : ℕ}

theorem AsksAtMost.weaken (h : A.AsksAtMost kind m) (le : m ≤ m') : A.AsksAtMost kind m' := by
  induction A generalizing m m' with
  | output y => trivial
  | draw l next ih => exact fun x => ih x (h x) le
  | ask q next ih =>
    rw [AsksAtMost] at h ⊢
    split_ifs at h ⊢
    · exact ⟨by omega, fun x => ih x (h.2 x) (by omega)⟩
    · exact fun x => ih x (h x) le

/-- A limit on the queries of one kind holds in every run. -/
theorem AsksAtMost.few (h : A.AsksAtMost kind m) (mem : history ∈ (A.queries O).support) :
    ∃ asked : Finset Q, asked.card ≤ m ∧ ∀ q ∈ history, kind q → q ∈ asked := by
  classical
  obtain ⟨r, hr, rfl⟩ := Law.mem_support_map.1 mem
  suffices ∀ earlier, r ∈ (A.trace O earlier).support →
      ∃ asked : Finset Q, asked.card ≤ m ∧ ∀ q ∈ r.2, kind q → q ∈ earlier ∨ q ∈ asked by
    simpa using this [] hr
  clear hr mem
  induction A generalizing m with
  | output y =>
    intro earlier hr
    rw [trace, Law.support_pure, Finset.mem_singleton] at hr
    exact ⟨∅, Nat.zero_le _, fun q hq _ => .inl (by rwa [hr] at hq)⟩
  | draw l next ih =>
    intro earlier hr
    obtain ⟨x, -, hr⟩ := Law.mem_support_bind.1 hr
    exact ih x (h x) earlier hr
  | ask p next ih =>
    intro earlier hr
    rw [AsksAtMost] at h
    split_ifs at h with counts
    · obtain ⟨asked, few, all⟩ := ih _ (h.2 _) _ hr
      refine ⟨insert p asked, (Finset.card_insert_le _ _).trans (by omega), fun q hq hk => ?_⟩
      have := all q hq hk
      rw [List.mem_cons] at this
      rw [Finset.mem_insert]
      tauto
    · obtain ⟨asked, few, all⟩ := ih _ (h _) _ hr
      exact ⟨asked, few, fun q hq hk =>
        (all q hq hk).imp_left fun mem => (List.mem_cons.1 mem).resolve_left fun e : q = p => counts (e ▸ hk)⟩

/-- Counting tries: each needs a query of a limited kind, and the tries of one query have different labels. -/
theorem AsksAtMost.card_le {J K : Type} [Fintype K] (h : A.AsksAtMost kind m) (mem : history ∈ (A.queries O).support)
    {s : Finset J} (Needs : J → Q → Prop) (label : J → K) (needs : ∀ a ∈ s, ∃ q ∈ history, kind q ∧ Needs a q)
    (unique : ∀ a ∈ s, ∀ b ∈ s, ∀ q, Needs a q → Needs b q → label a = label b → a = b) :
    s.card ≤ Fintype.card K * m := by
  obtain ⟨asked, few, all⟩ := h.few mem
  have named : s.card ≤ (Finset.univ (α := K) ×ˢ asked).card := by
    refine Finset.card_le_card_of_forall_subsingleton (fun a name => label a = name.1 ∧ Needs a name.2) (fun a ha => ?_) ?_
    · obtain ⟨q, occurs, ofKind, needed⟩ := needs a ha
      exact ⟨(label a, q), by simp [all q occurs ofKind], rfl, needed⟩
    · exact fun _ _ a ⟨ha, la, na⟩ b ⟨hb, lb, nb⟩ => unique a ha b hb _ na nb (la.trans lb.symm)
  grw [named, Finset.card_product, Finset.card_univ, few]

end Strategy
end ConstantNoise
