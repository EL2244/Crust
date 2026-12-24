import SixRounds.Birthday.Fast.Jobs

/-!
# The agenda loses no job, and every step on it is paid for

The invariant is that every job that may become ready is awake or will be woken in time. The potential counts the pairs of entries
that are still to be enrolled, and gives each job two steps for every entry that its chain can still gain.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Finset

variable {r : ℕ} {K Tag W X : Type} (net : Network r K Tag W X) (E : K × Bool × X → X) (L : ℕ) (T : List (Entry r Tag W))

/-- The vertex from which the job's chain, or its other half beyond the cipher, sets out in the direction `d`. -/
def Job.half (t : Job r K X) (d : Bool) : Vertex r K X := if d = t.dir then t.origin else partner E t.dir t.origin

/-- The number of entries that the two halves can still gain. -/
def Job.toGo (t : Job r K X) : ℕ := ahead true (net.tip T true (t.half E true)) + ahead false (net.tip T false (t.half E false))

/-- The steps that a job may take if it sleeps at `z`. Two more are due if no half stops at `z` any longer. -/
def Job.credit (z : Point r Tag W) (t : Job r K X) : ℕ := 2 * t.toGo net E T +
  if ∃ d, 0 < ahead d (net.tip T d (t.half E d)) ∧ net.point d (net.tip T d (t.half E d)) = z then 0 else 2

/-- The steps that one pair of entries may cause. In each of its two orders it has 28 jobs: two kinds, two directions and seven
lengths. -/
def pairCost (r : ℕ) : ℕ := 2 * (28 * (4 * r + 1)) + 1

namespace Agenda
variable (a a' : Agenda r K Tag W X)

/-- A bound on the steps that are still to be spent on the agenda, if the table never has more than `L` places. -/
def potential : ℕ := pairCost r * ((L - a.row) * (L + 1) + (L - a.column)) +
  ∑ t ∈ a.awake, (2 * t.toGo net E T + 1) + ∑ p ∈ a.asleep, p.2.credit net E T p.1

/-- The jobs of this candidate have been created. -/
def Enrolled (c : Candidate r K X) : Prop := max c.1 c.2.1 < a.row ∨ max c.1 c.2.1 = a.row ∧ min c.1 c.2.1 < a.column

/-- The invariant of the agenda. -/
structure Complete : Prop where
  row_le : a.row ≤ (net.both T).length
  awake : ∀ t ∈ a.awake, t.candidate ∈ net.candidates T
  asleep : ∀ p ∈ a.asleep, p.2.candidate ∈ net.candidates T
  /-- If further entries `B` would make a job ready, then it is awake, or sleeps at an entry that has not been absorbed yet. -/
  ready : ∀ B (t : Job r K X), t.candidate ∈ net.candidates (T ++ B) → a.Enrolled t.candidate → net.Ready E (T ++ B) t →
    t ∈ a.awake ∨ ∃ k e, a.row ≤ k ∧ (net.both (T ++ B))[k]? = some e ∧ (e.1, t) ∈ a.asleep

/-- The step from `a` to `a'` keeps the invariant and lowers the potential. -/
def Improves : Prop := a'.Complete net E T ∧ a'.potential net E L T < a.potential net E L T

variable {net E L T a} {B : List (Entry r Tag W)} {t : Job r K X} {e e' : Entry r Tag W}

/-! ## Adding entries to the table -/

theorem complete_empty : ({} : Agenda r K Tag W X).Complete net E [] :=
  ⟨Nat.zero_le _, by simp, by simp, fun _ _ _ h => by simp [Enrolled] at h⟩

theorem Complete.append (h : a.Complete net E T) : a.Complete net E (T ++ B) :=
  ⟨h.row_le.trans (by simp), fun t ht => mem_candidates_append (h.awake t ht), fun p hp => mem_candidates_append (h.asleep p hp),
    fun B' => by simpa only [List.append_assoc] using h.ready (B ++ B')⟩

variable (net E L T a B) in
/-- A sleeping job is owed its two steps only when its chain has grown, and that pays for them. -/
theorem potential_append : a.potential net E L (T ++ B) ≤ a.potential net E L T := by
  have le (t : Job r K X) (d) := net.ahead_tip_append T B d (t.half E d)
  refine add_le_add (Nat.add_le_add_left (sum_le_sum fun t _ => ?_) _) (sum_le_sum fun (z, t) _ => ?_) <;>
    have := le t true <;> have := le t false <;> simp only [Job.credit, Job.toGo]
  · omega
  split_ifs with now before before
  all_goals try omega
  obtain ⟨d, waits⟩ := before
  have := ((net.tip_append_cases T B d (t.half E d)).resolve_left fun same => now ⟨d, same ▸ waits⟩).2
  cases d <;> omega

/-! ## Jobs that are not ready -/

theorem sum_union_le {α : Type} [DecidableEq α] (f : α → ℕ) (S S' : Finset α) :
    ∑ x ∈ S ∪ S', f x ≤ ∑ x ∈ S, f x + ∑ x ∈ S', f x := Nat.le.intro sum_union_inter

theorem sum_insert_le {α : Type} [DecidableEq α] (f : α → ℕ) (x : α) (S : Finset α) :
    ∑ y ∈ insert x S, f y ≤ f x + ∑ y ∈ S, f y := by simpa using sum_union_le f {x} S

theorem Complete.drop (h : a.Complete net E T) (mem : t ∈ a.awake) (never : ∀ B, ¬net.Ready E (T ++ B) t) :
    Improves net E L T a (a.drop t) := by
  refine ⟨⟨h.row_le, fun u hu => h.awake u (mem_of_mem_erase hu), h.asleep, fun B u hu enrolled ready =>
    (h.ready B u hu enrolled ready).imp_left fun k => mem_erase.2 ⟨fun e => never B (e ▸ ready), k⟩⟩, ?_⟩
  simp only [potential, Agenda.drop, ← add_sum_erase _ _ mem]
  omega

theorem Complete.wait (h : a.Complete net E T) (mem : t ∈ a.awake) {d : Bool} {σ : Vertex r K X} (half : t.half E d = σ)
    (short : ∀ B, net.Ready E (T ++ B) t → net.reach T d σ < net.reach (T ++ B) d σ) :
    Improves net E L T a (a.wait net T t d σ) := by
  have grows (B) (ready : net.Ready E (T ++ B) t) : net.Open (T ++ B) d (net.tip T d σ) :=
    ((net.tip_append_cases T B d σ).resolve_left fun same => (short B ready).ne (by rw [reach, reach, same])).1
  unfold Agenda.wait
  split_ifs with pos
  swap; · exact h.drop mem fun B ready => pos (grows B ready).1
  refine ⟨⟨h.row_le, fun u hu => h.awake u (mem_of_mem_erase hu), (forall_mem_insert ..).2 ⟨h.awake t mem, h.asleep⟩,
    fun B u hu enrolled ready => ?_⟩, ?_⟩
  · obtain rfl | ne := eq_or_ne u t
    swap
    · exact (h.ready B u hu enrolled ready).imp (mem_erase.2 ⟨ne, ·⟩) fun ⟨k, e, le, he, sleeps⟩ =>
        ⟨k, e, le, he, mem_insert_of_mem sleeps⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (answer_mem (grows B ready).2)
    refine .inr ⟨k, _, h.row_le.trans (not_lt.1 fun old => not_open_tip (net := net) T d σ ⟨pos, ?_⟩), hk, mem_insert_self ..⟩
    rw [both_append, List.getElem?_append_left old] at hk
    exact mem_points (List.mem_of_getElem? hk)
  · have credit : t.credit net E T (net.point d (net.tip T d σ)) = 2 * t.toGo net E T + 0 :=
      congrArg _ (ite_eq_left ⟨d, by rw [half]; exact ⟨pos, rfl⟩⟩)
    have := sum_insert_le (fun p => p.2.credit net E T p.1) (net.point d (net.tip T d σ), t) a.asleep
    simp only [potential, ← add_sum_erase _ _ mem] at this ⊢
    omega

/-! ## Absorbing an entry -/

theorem mem_enrol {i j : ℕ} {S : Finset (Job r K X)} :
    t ∈ enrol net i j e e' S ↔ t ∈ S ∨ t.candidate = (i, j, t.dir, net.origin t.dir e e') ∧ t.length < 7 := by
  refine mem_union.trans (or_congr_right (mem_image.trans ⟨?_, fun ⟨eq, lt⟩ => ?_⟩))
  · rintro ⟨p, -, rfl⟩
    exact ⟨rfl, p.2.2.2⟩
  · exact ⟨(t.check, t.dir, ⟨_, lt⟩), mem_univ _, Prod.ext rfl (Prod.ext eq.symm rfl)⟩

theorem sum_enrol_le (i j : ℕ) (e e' : Entry r Tag W) (S : Finset (Job r K X)) :
    ∑ t ∈ enrol net i j e e' S, (2 * t.toGo net E T + 1) ≤ ∑ t ∈ S, (2 * t.toGo net E T + 1) + 28 * (4 * r + 1) := by
  refine (sum_union_le ..).trans (Nat.add_le_add_left
    ((sum_le_card_nsmul _ _ (4 * r + 1) fun t _ => ?_).trans (Nat.mul_le_mul_right _ card_image_le)) _)
  have := fun d => ahead_le d (net.tip T d (Job.half E t d))
  have := add_le_add (this true) (this false)
  rw [Job.toGo]
  omega

theorem Complete.wake (h : a.Complete net E T) (he : (net.both T)[a.row]? = some e) (mem : (e.1, t) ∈ a.asleep) :
    Improves net E L T a { a with awake := insert t a.awake, asleep := a.asleep.erase (e.1, t) } := by
  refine ⟨⟨h.row_le, (forall_mem_insert ..).2 ⟨h.asleep _ mem, h.awake⟩, fun p hp => h.asleep p (mem_of_mem_erase hp),
    fun B u hu enrolled ready => ?_⟩, ?_⟩
  · obtain rfl | ne := eq_or_ne u t
    · exact .inl (mem_insert_self ..)
    exact (h.ready B u hu enrolled ready).imp mem_insert_of_mem fun ⟨k, e, le, he, sleeps⟩ =>
      ⟨k, e, le, he, mem_erase.2 ⟨ne ∘ congrArg Prod.snd, sleeps⟩⟩
  · have credit : t.credit net E T e.1 = 2 * t.toGo net E T + 2 := congrArg _ (ite_eq_right fun ⟨d, pos, eq⟩ =>
      not_open_tip T d _ ⟨pos, eq ▸ mem_points (List.mem_of_getElem? he)⟩)
    have := sum_insert_le (fun t => 2 * Job.toGo net E T t + 1) t a.awake
    simp only [potential, ← add_sum_erase _ _ mem]
    omega

theorem Complete.pair (h : a.Complete net E T) (small : (net.both T).length ≤ L) (he : (net.both T)[a.row]? = some e)
    (he' : (net.both T)[a.column]? = some e') : Improves net E L T a
      { a with awake := enrol net a.row a.column e e' (enrol net a.column a.row e' e a.awake), column := a.column + 1 } := by
  refine ⟨⟨h.row_le, fun t ht => ?_, h.asleep, fun B t ht enrolled ready => ?_⟩, ?_⟩
  · rcases (mem_enrol.1 ht).imp_left mem_enrol.1 with (old | ⟨eq, -⟩) | ⟨eq, -⟩
    · exact h.awake t old
    all_goals rw [eq]; exact mem_candidates.2 ⟨_, _, ‹_›, ‹_›, rfl⟩
  · by_cases old : a.Enrolled t.candidate
    · exact (h.ready B t ht old ready).imp_left fun k => mem_enrol.2 (.inl (mem_enrol.2 (.inl k)))
    have new {i j u u'} (hu : (net.both T)[i]? = some u) (hu' : (net.both T)[j]? = some u')
        (places : t.candidate.1 = i ∧ t.candidate.2.1 = j) (S) : t ∈ enrol net i j u u' S := by
      obtain ⟨rfl, rfl⟩ := places
      obtain ⟨v, v', hv, hv', origin⟩ := mem_candidates.1 ht
      cases hv.symm.trans (getElem?_both_append hu)
      cases hv'.symm.trans (getElem?_both_append hu')
      exact mem_enrol.2 (.inr ⟨by rw [origin], by have := ready.2; omega⟩)
    by_cases places : t.candidate.1 = a.row ∧ t.candidate.2.1 = a.column
    · exact .inl (new he he' places _)
    · exact .inl (mem_enrol.2 (.inl (new he' he (by simp only [Enrolled] at old enrolled; omega) _)))
  · have := sum_enrol_le (net := net) (E := E) (T := T) a.column a.row e' e a.awake
    have := sum_enrol_le (net := net) (E := E) (T := T) a.row a.column e e' (enrol net a.column a.row e' e a.awake)
    have column : L - a.column = L - (a.column + 1) + 1 := by have := (List.getElem?_eq_some_iff.1 he').1; omega
    have : pairCost r = 2 * (28 * (4 * r + 1)) + 1 := rfl
    simp only [potential]
    rw [column, ← add_assoc, Nat.mul_succ (pairCost r)]
    omega

theorem Complete.nextRow (h : a.Complete net E T) (small : (net.both T).length ≤ L) (he : (net.both T)[a.row]? = some e)
    (woken : ∀ t, (e.1, t) ∉ a.asleep) (paired : (net.both T).length ≤ a.column) :
    Improves net E L T a { a with row := a.row + 1, column := 0 } := by
  have lt := (List.getElem?_eq_some_iff.1 he).1
  refine ⟨⟨lt, h.awake, h.asleep, fun B t ht enrolled ready => ?_⟩, ?_⟩
  · refine (h.ready B t ht (by simp only [Enrolled] at enrolled ⊢; omega) ready).imp_right fun ⟨k, u, le, hu, sleeps⟩ =>
      ⟨k, u, le.lt_of_ne fun eq => ?_, hu, sleeps⟩
    cases (eq ▸ hu).symm.trans (getElem?_both_append he)
    exact woken t sleeps
  · refine Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ?_ (Nat.succ_pos _)) _) _
    rw [show L - a.row = L - (a.row + 1) + 1 by omega, Nat.succ_mul]
    dsimp only
    omega

/-- Each step in absorbing an entry is an improvement. -/
theorem Complete.absorb {least} (h : a.Complete net E T) (order : PicksFirst least) (small : (net.both T).length ≤ L)
    (he : (net.both T)[a.row]? = some e) : Improves net E L T a (a.absorb net least T e) := by
  unfold Agenda.absorb
  split
  · exact h.wake he (mem_filedUnder.1 (order.mem ‹_›))
  split
  · exact h.pair small he ‹_›
  · exact h.nextRow small he (fun t mem => order.succeeds (mem_filedUnder.2 mem) ‹_›) (List.getElem?_eq_none_iff.1 ‹_›)

/-- When all entries have been absorbed, every job that is ready is awake. -/
theorem Complete.awake_of_ready (h : a.Complete net E T) (absorbed : (net.both T).length ≤ a.row)
    (mem : t.candidate ∈ net.candidates T) (ready : net.Ready E T t) : t ∈ a.awake := by
  obtain ⟨_, _, hi, hj, -⟩ := mem_candidates.1 mem
  have := (List.getElem?_eq_some_iff.1 hi).1
  have := (List.getElem?_eq_some_iff.1 hj).1
  have found := h.ready [] t
  rw [List.append_nil] at found
  exact (found mem (.inl (by omega)) ready).resolve_right fun ⟨k, _, _, hk, _⟩ => by
    have := (List.getElem?_eq_some_iff.1 hk).1; omega

end Agenda
end SixRounds.Birthday
