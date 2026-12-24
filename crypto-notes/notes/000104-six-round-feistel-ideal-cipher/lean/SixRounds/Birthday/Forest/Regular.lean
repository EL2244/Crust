import SixRounds.Birthday.Forest.Arms
import SixRounds.Birthday.Forest.Chains

/-!
# A lucky move is regular

After a lucky move, a long chain is an old one that has taken at most one step at each end (`extended`), or else it is put
together from short chains (`created`). Its *fresh* endpoints are the far ends of marked arms. They were not endpoints of long
chains before (`fresh_new`), and are shared with no chain of the forest now (`exclusive`).

This is the paper's Proposition 20.2, which it proves in Section 21.
-/

noncomputable section
namespace SixRounds.Birthday.State
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s : State net} {C : Finset (Point r Tag W)}
  {B : List (Entry r Tag W)} {d e : Bool} {σ : Vertex r K X} {c c' : Chain r K X}

variable (s C B) in
/-- This end of the chain is the far end of a marked arm. -/
def Fresh (c : Chain r K X) (e : Bool) : Prop := ∃ d σ, e = (!d) ∧ s.Marked C B d σ ∧ c.last e = net.tip s.table e σ

variable [Fintype K] [Fintype X]

variable (s C B) in
/-- The chains in which the random point of a permutation's entry has hit a chain of length two or more. -/
def exceptional : Finset (Chain r K X) :=
  if net.w = 1 then (s.crossed C B).image fun p => net.chainAt (s.table ++ B) p.2 else ∅

namespace LuckyMove
variable (h : s.LuckyMove C B)
include h

/-! ## Where the long chains come from -/

/-- A big chain takes one step, to a fresh endpoint. -/
theorem step_of_big (o : net.Open B d σ) (chosen : net.point d σ ∈ C) (big : s.Big C d σ) (live : ¬(s.add C B).Closed σ)
    (last : c.last d = net.tip (s.table ++ B) d σ) : s.Fresh C B c d ∧ ahead d (c.last d) + 1 = ahead d σ := by
  have triv := h.not_open_of_big o chosen big
  rw [h.tip_of_trivial o live triv] at last
  exact ⟨⟨_, _, (Bool.not_not d).symm, h.marked_of_big o chosen big, by rw [last, tip_of_not_open triv]⟩, last ▸ o.ahead_move⟩

/-- **A long chain is extended by at most one entry at each end,** unless the move completes it. -/
theorem extended (hc : c ∈ s.long) (live : ∀ d, ¬(s.add C B).Closed (c.last d)) :
    net.Extended C (s.Fresh C B (net.grow (s.table ++ B) c)) c (net.grow (s.table ++ B) c) := by
  refine ⟨rfl, fun d => ?_⟩
  have hit : net.endpoint c d ∈ C.image .inl ↔ 0 < ahead d (c.last d) ∧ net.point d (c.last d) ∈ C := by
    unfold endpoint; split_ifs <;> simp only [Finset.mem_image] <;> grind
  rw [hit]
  by_cases o : net.Open B d (c.last d)
  · have long := h.sound.longEnd hc d
    have chosen := by_contra fun n => (h.lucky.miss _ o.2 n).1 (.inr ⟨d, _, o.1, long, rfl⟩)
    exact .inr ⟨⟨o.1, chosen⟩, h.step_of_big o chosen (long.imp_right fun _ => .inl (by omega)) (live d) rfl⟩
  · exact .inl ⟨fun c => o ⟨c.1, (h.batch.chosen _ c.2).1⟩,
      tip_of_not_open fun o' => (open_append.1 o').elim (not_open_last hc d) o⟩

theorem closed_far : (s.add C B).Closed (net.tip s.table d σ) ↔ (s.add C B).Closed σ := by
  simp only [Closed, add_table, h.valid.tip_append]

/-- A chain with two new entries has length four and a fresh endpoint. -/
theorem two_new (o : net.Open B d σ) (back : net.Open B (!d) (net.tip s.table (!d) σ)) (live : ¬(s.add C B).Closed σ) :
    (net.chainAt (s.table ++ B) σ).length ≤ 3 + sides (s.Fresh C B (net.chainAt (s.table ++ B) σ)) := by
  have old : net.Open s.table (!d) σ := by
    by_contra n
    rw [tip_of_not_open n] at back
    exact live (h.batch.closes h.valid σ (forall_dir d o back))
  obtain ⟨-, len, chosen, chosen'⟩ := h.batch.isolated h.sound h.lucky o old back
  obtain ⟨fresh, front⟩ := h.step_of_big (c := net.chainAt (s.table ++ B) σ) o chosen
    (.inr (.inr ⟨len, back.1, chosen'⟩)) live rfl
  obtain ⟨-, rear⟩ := h.step_of_big (c := net.chainAt (s.table ++ B) σ) back chosen'
    (.inr (.inr (by rw [Bool.not_not, h.tip_far o, h.reach_far o]; exact ⟨len, o.1, chosen⟩)))
    (mt h.closed_far.1 live) (h.valid.tip_append ..).symm
  have := net.reach_add s.table (!d) σ
  have := ahead_not d σ
  rw [Chain.length_eq _ d, sides_eq _ d, ite_eq_left fresh, ite_eq_right (by simp [chainAt])]
  omega

/-- What one arm of a new chain contributes, by its length and by the kind of its point. -/
theorem arm_cases (o : net.Open B d σ) (live : ¬(s.add C B).Closed σ) (stays : ¬net.Open B (!d) (net.tip s.table (!d) σ)) :
    letI c := net.chainAt (s.table ++ B) σ
    letI a := net.reach s.table (!d) σ
    letI b := net.reach s.table d (net.move B d σ)
    if net.point d σ ∈ C then (a = 3 → b = 0 ∧ s.Fresh C B c d) ∧ (a = 2 → 0 < b → s.Fresh C B c !d)
    else (a = 3 → s.Fresh C B c !d) ∧
      (2 ≤ a → 0 < b → c ∈ s.exceptional C B ∧ net.point (!d) (net.move B d σ) ∈ C) := by
  have fresh (m : s.Marked C B d σ) : s.Fresh C B (net.chainAt (s.table ++ B) σ) !d := ⟨d, σ, rfl, m, h.valid.tip_stays stays⟩
  split_ifs with chosen
  · refine ⟨fun a => ?_, fun a b => fresh ⟨o, .inr (.inl ⟨a, chosen, open_iff.2 b⟩)⟩⟩
    have big : s.Big C d σ := .inr (.inl a.ge)
    exact ⟨reach_of_not_open (h.not_open_of_big o chosen big), (h.step_of_big o chosen big live rfl).1⟩
  · refine ⟨fun a => fresh ⟨o, .inr (.inr ⟨a, chosen⟩)⟩, fun a b => ?_⟩
    have w := net.width.resolve_right fun w => h.lucky.inner w d σ o chosen a (open_iff.2 b)
    rw [exceptional, ite_eq_left w]
    exact ⟨Finset.mem_image.2 ⟨(d, σ), by simpa [crossed] using ⟨o, chosen, a⟩, rfl⟩,
      not_not.1 (mt (h.chosen_opposite w o).2 chosen)⟩

/-- **A chain that is made of short ones has a fresh endpoint for each entry beyond the third,** or one fewer if it is
exceptional. -/
theorem created (o : net.Open B d σ) (live : ¬(s.add C B).Closed σ) (short : net.reach s.table (!d) σ ≤ 3)
    (short' : net.reach s.table d (net.move B d σ) ≤ 3) :
    letI c := net.chainAt (s.table ++ B) σ
    c.length ≤ 3 + sides (s.Fresh C B c) + if c ∈ s.exceptional C B then 1 else 0 := by
  have same : net.chainAt (s.table ++ B) (net.move B d σ) = net.chainAt (s.table ++ B) σ := by
    simp only [chainAt, h.tip_opposite o]
  have live' : ¬(s.add C B).Closed (net.move B d σ) := by simpa only [Closed, add_table, h.tip_opposite o] using live
  by_cases back : net.Open B (!d) (net.tip s.table (!d) σ)
  · exact (h.two_new o back live).trans (Nat.le_add_right ..)
  by_cases back' : net.Open B (!!d) (net.tip s.table (!!d) (net.move B d σ))
  · exact (same ▸ h.two_new o.back back' live').trans (Nat.le_add_right ..)
  have near := h.arm_cases o live back
  have far := h.arm_cases o.back live' back'
  rw [Bool.not_not] at back'
  rw [same, Bool.not_not, h.valid_new.move_move o] at far
  have length : (net.chainAt (s.table ++ B) σ).length =
      net.reach s.table (!d) σ + net.reach s.table d (net.move B d σ) + 1 := by
    have := net.reach_add s.table (!d) σ
    have := net.reach_add s.table d (net.move B d σ)
    have := o.ahead_move
    have := ahead_not d σ
    simp only [Chain.length_eq _ d, chainAt, Bool.false_eq_true, ite_false]
    rw [h.valid.tip_stays back, ← h.tip_opposite o, h.valid.tip_stays back']
    omega
  rw [length, sides_eq _ d]
  clear h o live live' back back' same length
  grind

theorem grow_grow : net.grow (s.table ++ B) (net.grow s.table c) = net.grow (s.table ++ B) c := by
  simp only [grow, h.valid.tip_append]

theorem joins {l : Link r K X} (hl : l ∈ s.links) (j : net.Joins s.table l) : net.Joins (s.table ++ B) l :=
  h.sound.joins_stay hl j h.valid

/-- The chain of a cipher query, if the move does not complete it. -/
theorem extended_link {l : Link r K X} (hl : l ∈ s.links) (gap : ¬net.Joins (s.table ++ B) l) :
    net.Extended C (s.Fresh C B (net.grow (s.table ++ B) ⟨true, l⟩)) (net.grow s.table ⟨true, l⟩)
      (net.grow (s.table ++ B) ⟨true, l⟩) := by
  rw [← h.grow_grow]
  refine h.extended (mem_long.2 (.inl ⟨l, hl, mt (h.joins hl) gap, rfl⟩)) fun d closed => gap fun e => ?_
  obtain ⟨l', hl', tips⟩ := h.closed_far.1 closed
  obtain rfl := h.sound.link_unique l hl l' hl' d ((tip_start (h.sound.link_start l hl d)).symm.trans (tips d))
  rw [← tips e, ← tips !e, Bool.not_not]
  exact h.valid.tip_tip ..

/-- Every long chain after the move is an old one, extended, or is made of short ones. -/
theorem origin (hc : c' ∈ (s.add C B).long) :
    (∃ c ∈ s.long, net.grow (s.table ++ B) c = c' ∧ net.Extended C (s.Fresh C B c') c c') ∨
      c'.wrap = false ∧ c'.length ≤ 3 + sides (s.Fresh C B c') + if c' ∈ s.exceptional C B then 1 else 0 := by
  obtain ⟨l, hl, gap, rfl⟩ | ⟨σ, free, len, rfl⟩ := mem_long.1 hc
  · exact .inl ⟨_, mem_long.2 (.inl ⟨l, hl, mt (h.joins hl) gap, rfl⟩), h.grow_grow, h.extended_link hl gap⟩
  rw [add_table] at len ⊢
  have free' {τ} (same : net.chainAt (s.table ++ B) τ = net.chainAt (s.table ++ B) σ) (d) : ¬(s.add C B).Anchored d τ :=
    fun ⟨l, hl, tip⟩ => free d ⟨l, hl, (congrArg (·.last !d) same).symm.trans tip⟩
  have live {τ} (same : net.chainAt (s.table ++ B) τ = net.chainAt (s.table ++ B) σ) : ¬(s.add C B).Closed τ :=
    fun ⟨l, hl, tips⟩ => free' same true ⟨l, hl, tips true⟩
  by_cases old : ∃ τ, net.chainAt (s.table ++ B) τ = net.chainAt (s.table ++ B) σ ∧ 4 ≤ (net.chainAt s.table τ).length
  · obtain ⟨τ, same, len⟩ := old
    have old := mem_long.2 (.inr ⟨τ, fun d (a : s.Anchored d τ) => free' same d (a.add h.sound h.valid), len, rfl⟩)
    have child : net.grow (s.table ++ B) (net.chainAt s.table τ) = _ := (h.grow_grow (c := ⟨false, fun _ => τ⟩)).trans same
    exact .inl ⟨_, old, child, child ▸ h.extended old fun d => mt h.closed_far.1 (live same)⟩
  have short {τ} (same : net.chainAt (s.table ++ B) τ = net.chainAt (s.table ++ B) σ) (d) : net.reach s.table d τ ≤ 3 := by
    by_contra
    exact old ⟨τ, same, by rw [length_chainAt τ d]; omega⟩
  obtain ⟨d, o⟩ : ∃ d, net.Open B d (net.tip s.table d σ) := by
    by_contra n
    exact old ⟨σ, rfl, by simpa only [chainAt, h.valid.tip_stays (not_exists.1 n _)] using len⟩
  have same : net.chainAt (s.table ++ B) (net.tip s.table d σ) = net.chainAt (s.table ++ B) σ := by
    simp only [chainAt, h.valid.tip_append]
  exact .inr ⟨rfl, same ▸ h.created o (live same) (short same _)
    (short (Eq.trans (by simp only [chainAt, h.tip_opposite o]) same) _)⟩

/-! ## A chain has its fresh endpoints to itself -/

/-- A fresh endpoint was not an endpoint of a long chain before the move. -/
theorem fresh_new (fresh : s.Fresh C B c' d) (long : s.LongEnd e (c.last e)) : net.endpoint c e ≠ net.endpoint c' d := by
  obtain ⟨d, σ, rfl, m, last⟩ := fresh
  rw [Ne, endpoint_eq_iff, last]
  rintro (⟨pos, far, eq⟩ | ⟨rfl, eq⟩)
  exacts [h.not_occupied m far (.inr ⟨_, _, pos, long, eq⟩), h.not_longEnd m (eq ▸ long)]

/-- An end that has become long is the far end of an arm. -/
theorem trace {τ : Vertex r K X} (stop : ¬net.Open (s.table ++ B) (!d) τ) (live : ¬(s.add C B).Closed τ)
    (short : net.reach s.table d τ < 4) (long : 4 ≤ net.reach (s.table ++ B) d τ) :
    ∃ σ, net.Open B d σ ∧ τ = net.tip s.table (!d) σ ∧ (net.reach s.table (!d) σ = 2 → net.Open s.table d (net.move B d σ)) := by
  have stop' : ¬net.Open s.table (!d) τ := fun o => stop o.append
  have o : net.Open B d (net.tip s.table d τ) := by
    by_contra n
    rw [reach, h.valid.tip_stays n] at long
    exact long.not_gt short
  refine ⟨_, o, by rw [h.sound.valid.tip_tip, tip_of_not_open stop'], fun two => by_contra fun triv => ?_⟩
  rw [h.sound.valid.reach_tip] at two
  rw [reach, ← h.valid.tip_append d d, h.tip_of_trivial o (mt h.closed_far.1 live) triv] at long
  have := o.ahead_move
  have := net.reach_add s.table d τ
  omega

/-- **A fresh endpoint is shared with no other fresh endpoint and with no very long chain.** -/
theorem exclusive (hc : c ∈ (s.add C B).long) (hc' : c' ∈ (s.add C B).long) (fresh : s.Fresh C B c d)
    (other : s.Fresh C B c' e ∨ c'.VeryLong) (eq : net.endpoint c' e = net.endpoint c d) : c' = c ∧ e = d := by
  suffices e = d ∧ c'.last e = c.last d by
    obtain ⟨rfl, last⟩ := this
    exact ⟨eq_of_last_eq (s := s.add C B) h.valid h.sound.link_start h.sound.link_unique hc' hc last, rfl⟩
  have short : ¬s.LongEnd e (c'.last e) := fun long => h.fresh_new fresh long eq
  obtain ⟨e, σ', rfl, o', last', m'⟩ : ∃ d' σ', e = (!d') ∧ net.Open B d' σ' ∧ c'.last e = net.tip s.table e σ' ∧
      (s.Marked C B d' σ' ∨ net.w = 1 ∧ (net.reach s.table (!d') σ' = 2 → net.Open s.table d' (net.move B d' σ'))) := by
    by_cases fresh' : s.Fresh C B c' e
    · obtain ⟨d', σ', he, m, last⟩ := fresh'
      exact ⟨d', σ', he, m.1, last, .inl m⟩
    -- An end of a very long chain that is neither old nor fresh belongs to an exceptional chain.
    obtain ⟨c₀, old, -, -, ends⟩ | ⟨wrap, len⟩ := h.origin hc'
    · exact ((ends e).elim (fun k => short (k.2 ▸ h.sound.longEnd old e)) fun k => fresh' k.2.1).elim
    have five := (other.resolve_left fresh').resolve_left (by simp [wrap])
    have w : net.w = 1 := by
      by_contra w
      simp only [sides_eq _ e, fresh', exceptional, w, ite_false, Finset.notMem_empty] at len
      split_ifs at len <;> omega
    obtain ⟨l, -, -, rfl⟩ | ⟨σ, free, -, rfl⟩ := mem_long.1 hc'
    · cases wrap
    obtain ⟨d', rfl⟩ : ∃ d', e = !d' := ⟨!e, (Bool.not_not e).symm⟩
    rw [length_chainAt σ d', add_table] at five
    obtain ⟨σ', o', last, two⟩ := h.trace (d := d') (not_open_tip _ _ σ)
      (fun ⟨l, hl, tips⟩ => free true ⟨l, hl, (h.valid.tip_tip ..).symm.trans (tips true)⟩)
      (not_le.1 fun k => short (.inr (by rwa [Bool.not_not]))) (by rw [h.valid.reach_tip']; omega)
    exact ⟨d', σ', rfl, o', last, .inr ⟨w, two⟩⟩
  obtain ⟨d, σ, rfl, m, last⟩ := fresh
  refine (endpoint_eq_iff.1 eq).elim ?_ id
  rw [last, last']
  rintro ⟨far', far, eq⟩
  obtain ⟨rfl, rfl⟩ := h.marked_unique m o' m' far far' eq
  exact ⟨rfl, rfl⟩

/-- **A lucky move is regular.** -/
def regular : net.Regular s.long (s.add C B).long C where
  child := net.grow (s.table ++ B)
  fresh := s.Fresh C B
  exceptional := s.exceptional C B
  origin _ := h.origin
  fresh_new _ _ fresh _ hc e := h.fresh_new fresh (h.sound.longEnd hc e)
  exclusive _ hc _ hc' _ _ := h.exclusive hc hc'

/-- Exceptional chains occur only for permutations, and there are no more of them than crossings. -/
theorem card_exceptional : (2 - net.w) * s.crossings + h.regular.exceptional.card ≤ (2 - net.w) * (s.add C B).crossings := by
  rcases net.width with w | w <;> simp [regular, exceptional, w, add, Finset.card_image_le]

end LuckyMove
end SixRounds.Birthday.State
