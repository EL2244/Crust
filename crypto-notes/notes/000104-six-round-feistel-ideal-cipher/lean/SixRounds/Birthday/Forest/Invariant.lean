import SixRounds.Birthday.Forest.Regular
import SixRounds.Birthday.Forest.Cascade

/-!
# The invariant of the game

As long as all moves are lucky, the long chains stay `Orderly`, and the chain of a cipher query is complete or has length at most
six. There is one lemma for each occasion on which the game moves: a round query (`draw_query`), a step in the completion of a
ripe chain (`fill` if it passes through a cipher query, `draw_front` if not), and a cipher query (`link`).
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s : State net} {C : Finset (Point r Tag W)}
  {T B : List (Entry r Tag W)} {d : Bool} {σ : Vertex r K X} {c : Chain r K X} {l l' : Link r K X} {j j' : ℕ}
  {z : Point r Tag W} {y : W}

namespace State

/-! ## Ripe chains, and the known values of the cipher -/

/-- `σ` is an end of a chain of length six or more that passes through no cipher query. -/
structure Front (s : State net) (d : Bool) (σ : Vertex r K X) : Prop where
  stop : ¬net.Open s.table d σ
  six : 6 ≤ net.reach s.table (!d) σ
  free : ∀ e, ¬s.Anchored e σ

/-- The state fixes this value of the cipher: the distinguisher has asked for it, or its chain is complete. -/
def Known (s : State net) (l : Link r K X) : Prop := l ∈ s.links ∨ (∀ d, ahead d (l d) = r) ∧ net.Joins s.table l

theorem Sound.short (hs : s.Sound) (hl : l ∈ s.links) (gap : ¬net.Joins s.table l) (d : Bool) :
    net.reach s.table d (l d) + net.reach s.table (!d) (l !d) ≤ 6 := by
  have := (hs.link_short l hl).resolve_left gap
  cases d
  exacts [by rwa [Nat.add_comm], this]

theorem Sound.known_start (hs : s.Sound) (h : s.Known l) : ∀ d, ahead d (l d) = r := h.elim (hs.link_start l) (·.1)

theorem Sound.known_key (hs : s.Sound) (h : s.Known l) (d : Bool) : (l !d).2.1 = (l d).2.1 :=
  h.elim (hs.link_key l · d) fun h => by rw [← h.2 d, key_tip]

/-- The known values of the cipher are consistent. -/
theorem Sound.known_unique (hs : s.Sound) (h : s.Known l) (h' : s.Known l') (e : l d = l' d) : l = l' := by
  have full {l l'} (h : s.Known l) (h' : s.Known l') (e : l d = l' d) (j : net.Joins s.table l) : l = l' := by
    have j' : net.Joins s.table l' := h'.elim (fun hl => by_contra fun gap => by
      have := hs.short hl gap d
      have full := hs.link_reach hl d
      rw [← e, j d, e] at full
      have := hs.known_start h (!d) ▸ ahead_not d (l !d)
      have := net.rounds
      have := net.width
      omega) (·.2)
    exact funext (forall_dir d e (by rw [← j d, ← j' d, e]))
  exact h.elim (fun hl => h'.elim (hs.link_unique l hl l' · d e) fun k => (full h' h e.symm k.2).symm) fun k => full h h' e k.2

/-- A chain that runs through all the rounds fixes a value of the cipher. -/
theorem Sound.known_of_full (hs : s.Sound) (start : ahead d σ = r) (full : ahead d (net.tip s.table d σ) = 0) :
    ∃ l, s.Known l ∧ l d = σ ∧ l (!d) = net.tip s.table d σ := by
  have := ahead_not d (net.tip s.table d σ)
  refine ⟨fun e => net.tip s.table (!e) σ, .inr ⟨?_, fun e => by simp [hs.valid.tip_tip]⟩, tip_start start, by simp⟩
  exact forall_dir d (by simpa only [tip_start start]) (by simp only [Bool.not_not]; omega)

theorem Sound.not_anchored (hs : s.Sound) (h : 0 < ahead (!d) (net.tip s.table (!d) σ)) : ¬s.Anchored d σ :=
  fun ⟨_, hl, e⟩ => h.ne' (e ▸ hs.link_end hl d)

theorem Sound.front (hs : s.Sound) (six : 6 ≤ net.reach s.table d σ) (pos : 0 < ahead d (net.tip s.table d σ))
    (free : ¬s.Anchored d σ) : s.Front d (net.tip s.table d σ) :=
  ⟨not_open_tip _ _ _, by rw [hs.valid.reach_tip]; omega, forall_dir d (by rwa [Anchored, hs.valid.tip_tip])
    (hs.not_anchored (by rwa [Bool.not_not, hs.valid.tip_tip]))⟩

theorem forall_mem_link {p : Link r K X → Prop} (new : p l) (old : ∀ l' ∈ s.links, p l') : ∀ l' ∈ (s.link l).links, p l' :=
  (Finset.forall_mem_insert ..).2 ⟨new, old⟩

/-- A cipher query can be recorded if it conflicts with no other and its chain is short. -/
theorem Sound.insert_link (hs : s.Sound) (start : ∀ e, ahead e (l e) = r) (key : ∀ e, (l !e).2.1 = (l e).2.1)
    (apart : ∀ e, ∀ l' ∈ s.links, l' e ≠ l e) (short : (net.grow s.table ⟨true, l⟩).length ≤ 6) : (s.link l).Sound where
  valid := hs.valid
  link_start := forall_mem_link start hs.link_start
  link_key := forall_mem_link key hs.link_key
  link_unique := forall_mem_link (forall_mem_link (fun _ _ => rfl) fun l' hl e k => (apart e l' hl k.symm).elim)
    fun l' hl => forall_mem_link (fun e k => (apart e l' hl k).elim) (hs.link_unique l' hl)
  link_short := forall_mem_link (.inr ((length_grow_link start true).ge.trans short)) hs.link_short
  adapted_closed σ a := let ⟨l', hl, k⟩ := hs.adapted_closed σ a; ⟨l', Finset.mem_insert_of_mem hl, k⟩

/-! ## The invariant -/

variable [Fintype K] [Fintype X]

/-- What holds after `j` queries of the distinguisher, if all moves have been lucky. -/
structure Invariant (s : State net) (j : ℕ) : Prop where
  sound : s.Sound
  orderly : net.Orderly s.long (count s.table) (2 * j + (2 - net.w) * s.crossings)
  links : s.links.card ≤ j
  /-- On the side of the cipher's answer, the entries of a chain were added from the answer outwards. -/
  outward : ∀ l ∈ s.links, ¬net.Joins s.table l →
    ∃ d, 2 ≤ net.reach s.table d (l d) → net.Rising s.table d (net.move s.table d (l d))

/-- No chain is waiting to be completed. -/
def AtRest (s : State net) : Prop := ∀ c ∈ s.long, ¬c.Ripe

theorem four_le_length : ∀ c ∈ s.long, c.wrap = false → 4 ≤ c.length := fun c hc wrap => by
  obtain ⟨l, -, -, rfl⟩ | ⟨σ, -, len, rfl⟩ := mem_long.1 hc
  exacts [absurd wrap nofun, len]

theorem Sound.length_le (hs : s.Sound) (hc : c ∈ s.long) (wrap : c.wrap) : c.length ≤ 6 := by
  obtain ⟨l, hl, gap, rfl⟩ | ⟨σ, -, -, rfl⟩ := mem_long.1 hc
  exacts [(length_grow_link (hs.link_start l hl) true).trans_le (hs.short hl gap _), by cases wrap]

theorem Front.long (f : s.Front d σ) : net.chainAt s.table σ ∈ s.long :=
  mem_long.2 (.inr ⟨σ, f.free, by have := f.six; rw [length_chainAt σ d]; omega, rfl⟩)

omit [Fintype K] [Fintype X] in
theorem Front.ripe (f : s.Front d σ) (pos : 0 < ahead d σ) : (net.chainAt s.table σ).Ripe :=
  ⟨by have := f.six; rw [length_chainAt σ d]; omega, d, by simpa only [chainAt, tip_of_not_open f.stop]⟩

omit [Fintype K] [Fintype X] in
theorem Front.lacks (f : s.Front d σ) (pos : 0 < ahead d σ) : (net.chainAt s.table σ).lacks (net.point d σ).1 = 1 :=
  ite_eq_left (.inr ⟨d, by simpa only [chainAt, tip_of_not_open f.stop] using (net.round_point pos).ge⟩)

/-- The chain of a cipher query is ripe when its two halves have six entries together. -/
theorem Sound.ripe_link (hs : s.Sound) (hl : l ∈ s.links) (six : net.reach s.table d (l d) + net.reach s.table (!d) (l !d) = 6) :
    ¬net.Joins s.table l ∧ net.grow s.table ⟨true, l⟩ ∈ s.long ∧ (net.grow s.table ⟨true, l⟩).Ripe := by
  have add := hs.link_reach hl d
  have pos : 0 < ahead d (net.tip s.table d (l d)) := by have := net.rounds; have := net.width; omega
  have gap := hs.not_joins (d := d) hl (by omega)
  exact ⟨gap, mem_long.2 (.inl ⟨l, hl, gap, rfl⟩), ((length_grow_link (hs.link_start l hl) d).trans six).ge, d, pos⟩

/-- Between two queries, the chain of a cipher query is complete or has length at most five (Lemma 20.5). -/
theorem AtRest.short (rest : s.AtRest) (hs : s.Sound) (hl : l ∈ s.links) (gap : ¬net.Joins s.table l) (d : Bool) :
    net.reach s.table d (l d) + net.reach s.table (!d) (l !d) ≤ 5 :=
  Nat.le_of_lt_succ <| (hs.short hl gap d).lt_of_ne fun six => rest _ (hs.ripe_link hl six).2.1 (hs.ripe_link hl six).2.2

/-! ## The first state -/

theorem long_initial : ({} : State net).long = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
  simp [mem_long, length_chainAt _ true] at hc

theorem atRest_initial : ({} : State net).AtRest := by simp [AtRest, long_initial]

theorem invariant_initial : ({} : State net).Invariant 0 := by
  have enough (w) : net.Enough (∅ : Finset (Chain r K X)) w 0 ∅ := fun _ h => by simp [Finset.subset_empty.1 h]
  refine ⟨⟨valid_nil, by simp, by simp, by simp, by simp, by simp⟩, ?_, le_rfl, by simp⟩
  rw [long_initial]
  exact ⟨fun _ h _ ne => (ne.ne_empty (Finset.subset_empty.1 h)).elim, enough _, fun _ => (enough _).mono (by simp [count])⟩

/-! ## The moves -/

namespace Invariant
variable (I : s.Invariant j)
include I

/-- What has to be checked when entries are added. -/
theorem add (h : s.LuckyMove C B) (le : j ≤ j')
    (orderly : net.Orderly (s.add C B).long (count (s.table ++ B)) (2 * j' + (2 - net.w) * (s.add C B).crossings))
    (short : ∀ c ∈ (s.add C B).long, c.wrap → c.length ≤ 6 ∨ c ∈ s.long) : (s.add C B).Invariant j' := by
  refine ⟨⟨h.valid, I.sound.link_start, I.sound.link_key, I.sound.link_unique, fun l hl => or_iff_not_imp_left.2 fun gap => ?_,
    fun σ a => a.elim (fun a => (I.sound.adapted_closed σ a).add I.sound h.valid) (h.batch.closes h.valid σ)⟩,
    orderly, I.links.trans le, fun l hl gap => ?_⟩
  · exact (length_grow_link (I.sound.link_start l hl) true).ge.trans
      ((short _ (mem_long.2 (.inl ⟨l, hl, gap, rfl⟩)) rfl).elim id (I.sound.length_le · rfl))
  obtain ⟨d, rising⟩ := I.outward l hl (mt (h.joins hl) gap)
  refine ⟨d, fun two => ?_⟩
  rw [add_table] at two ⊢
  have step : net.reach (s.table ++ B) d (l d) ≤ net.reach s.table d (l d) + 1 := by
    obtain ⟨-, e⟩ | ⟨-, -, e⟩ := (h.extended_link hl gap).2 d <;> dsimp only [grow] at e <;> rw [reach, reach, ← e] <;> omega
  have o : net.Open s.table d (l d) := open_iff.2 (by omega)
  have := o.reach_move
  have := (o.append (B := B)).reach_move
  rw [o.move_append] at this ⊢
  have o' : net.Open (s.table ++ B) d (net.move s.table d (l d)) := open_iff.2 (by omega)
  by_cases old : net.Open s.table d (net.move s.table d (l d))
  · exact (rising (by have := open_iff.1 old; omega)).append
  · exact ⟨o.back.append, o', time_lt_of_new o.back.2 fun k => old ⟨o'.1, k⟩⟩

/-- The draw for a round query. -/
theorem draw_query (rest : s.AtRest) (hz : z ∉ net.points s.table) (lucky : s.Lucky {z} [(z, y)]) :
    (s.add {z} [(z, y)]).Invariant (j + 1) ∧ ∀ c ∈ (s.add {z} [(z, y)]).long, c.length ≤ 6 ∨ c ∈ s.long := by
  have h : s.LuckyMove _ _ := ⟨I.sound, batch_draw hz y, lucky⟩
  obtain ⟨orderly, short⟩ := I.orderly.query (n' := count (s.table ++ [(z, y)]))
    (b' := 2 * (j + 1) + (2 - net.w) * (s.add {z} [(z, y)]).crossings) h.regular four_le_length rest
    (fun i => by have := count_le_one h.batch.rounds i; rw [count_append]; omega) (by have := h.card_exceptional; omega)
  exact ⟨I.add h j.le_succ orderly fun c hc _ => short c hc, short⟩

/-- Filling the gap of a cipher query whose chain has reached length six. -/
theorem fill {ys : List W} (hl : l ∈ s.links) (six : net.reach s.table d (l d) + net.reach s.table (!d) (l !d) = 6)
    (len : ys.length = net.w) (lucky : s.Lucky (s.gapEnds l) (s.gapFill l d ys)) :
    letI s' := s.add (s.gapEnds l) (s.gapFill l d ys)
    s'.Invariant j ∧ ∀ c ∈ s'.long, c.length ≤ 6 ∨ c ∈ s.long := by
  have h : s.LuckyMove _ _ := ⟨I.sound, batch_fill I.sound hl six len, lucky⟩
  obtain ⟨gap, long, ripe⟩ := I.sound.ripe_link hl six
  have far (e) : 2 ≤ ahead e (net.tip s.table e (l e)) := by
    have := I.sound.link_reach hl e
    have := I.sound.short hl gap e
    have := net.rounds
    have := net.width
    omega
  -- The chain is complete afterwards, so it is not among those that have merely been extended.
  have gone {fresh} :
      ¬net.Extended (s.gapEnds l) fresh (net.grow s.table ⟨true, l⟩) (h.regular.child (net.grow s.table ⟨true, l⟩)) := by
    intro ext
    have zero : ahead d ((h.regular.child (net.grow s.table ⟨true, l⟩)).last d) = 0 := by
      simpa [LuckyMove.regular, grow, h.valid.tip_append, I.sound.joins_gapFill hl six len h.valid d] using I.sound.link_end hl !d
    have : 2 ≤ ahead d ((net.grow s.table ⟨true, l⟩).last d) := far d
    obtain ⟨-, e⟩ | ⟨-, -, e⟩ := ext.2 d <;> rw [← e] at this <;> omega
  obtain ⟨orderly, short⟩ := I.orderly.complete (n' := count (s.table ++ s.gapFill l d ys))
    (b' := 2 * j + (2 - net.w) * (s.add (s.gapEnds l) (s.gapFill l d ys)).crossings) h.regular four_le_length long ripe
    (fun p hp => let ⟨e, _, eq⟩ := Finset.mem_image.1 hp; ⟨e, eq ▸ ite_eq_left (Nat.two_pos.trans_le (far e))⟩)
    (fun i => by
      have := count_le_one h.batch.rounds i
      rw [count_append]
      exact or_iff_not_imp_left.2 fun _ => ⟨by omega, ite_eq_left (.inl rfl), fun ext => (gone ext).elim⟩)
    (by have := h.card_exceptional; omega)
  have short (c) (hc) : c.length ≤ 6 ∨ c ∈ s.long :=
    (short c hc).imp_right fun k => k.elim (·.1) fun ⟨e, ext⟩ => (gone (e ▸ ext)).elim
  exact ⟨I.add h le_rfl orderly fun c hc _ => short c hc, short⟩

/-- A draw at an end of a ripe chain. That chain takes one step, and no other chain passes length six. -/
theorem draw_front (f : s.Front d σ) (pos : 0 < ahead d σ) (lucky : s.Lucky {net.point d σ} [(net.point d σ, y)]) :
    letI s' := s.add {net.point d σ} [(net.point d σ, y)]
    s'.Invariant j ∧ s'.Front d (net.next d σ y) ∧ net.tip s'.table (!d) (net.next d σ y) = net.tip s.table (!d) σ ∧
      ¬net.Open s.table (!d) (net.next d σ y) ∧
      ∀ c ∈ s'.long, c.length ≤ 6 ∨ c ∈ s.long ∧ c ≠ net.chainAt s.table σ ∨ c = net.chainAt s'.table (net.next d σ y) := by
  have h : s.LuckyMove _ _ := ⟨I.sound, batch_draw (fun k => f.stop ⟨pos, k⟩) y, lucky⟩
  have mem : (net.point d σ, y) ∈ net.both [(net.point d σ, y)] := mem_both.2 (.inl List.mem_cons_self)
  have o : net.Open [(net.point d σ, y)] d σ := ⟨pos, mem_points mem⟩
  rw [show net.next d σ y = net.move [(net.point d σ, y)] d σ by rw [move, h.valid_new.answer_eq mem]]
  have := net.round_point pos
  have := before_not d (net.point d σ).1
  have := net.reach_add s.table (!d) σ
  have := ahead_not d σ
  have := o.ahead_move
  have six := f.six
  have hit : net.endpoint (net.chainAt s.table σ) d = .inl (net.point d σ) := by
    simp only [endpoint, chainAt, tip_of_not_open f.stop, pos, ite_true]
  have rear := (h.tip_opposite o !d).trans (h.valid.tip_stays fun k => by have := k.round_eq; omega)
  have stop : ¬net.Open (s.table ++ [(net.point d σ, y)]) d (net.move [(net.point d σ, y)] d σ) := fun k =>
    (open_append.1 k).elim (h.not_open_of_big o (Finset.mem_singleton_self _) (.inr (.inl (by omega))))
      fun k => by have := k.round_eq; omega
  obtain ⟨orderly, short⟩ := I.orderly.complete (n' := count (s.table ++ [(net.point d σ, y)]))
    (b' := 2 * j + (2 - net.w) * (s.add {net.point d σ} [(net.point d σ, y)]).crossings) h.regular four_le_length f.long
    (f.ripe pos) (fun p hp => ⟨d, Finset.mem_singleton.1 hp ▸ hit⟩)
    (fun i => by
      by_cases e : (net.point d σ).1 = i
      · subst e
        refine .inr ⟨by simp [count], f.lacks pos, fun ext => ite_eq_right ?_⟩
        have front := ((ext.2 d).resolve_left fun k => k.1 (by simp [hit])).2.2
        have back : _ ≤ ahead (!d) (net.tip s.table (!d) σ) := ext.ahead_le !d
        rw [show (net.chainAt s.table σ).last d = σ from tip_of_not_open f.stop] at front
        rw [not_or, not_exists]
        exact ⟨Bool.false_ne_true, forall_dir d (by omega) (by omega)⟩
      · exact .inl (by simp [count, e]))
    (by have := h.card_exceptional; omega)
  have child : h.regular.child (net.chainAt s.table σ) = net.chainAt (s.table ++ [(net.point d σ, y)])
      (net.move [(net.point d σ, y)] d σ) := by simp only [LuckyMove.regular, grow, chainAt, h.valid.tip_append, h.tip_opposite o]
  refine ⟨I.add h le_rfl orderly fun c hc wrap => (short c hc).imp_right fun k => k.elim (·.1) fun k => by
      rw [k.1] at wrap; exact absurd wrap nofun,
    ⟨stop, ?_, forall_dir d (fun ⟨l, hl, e⟩ => f.free d ⟨l, hl, rear ▸ e⟩) fun ⟨l, hl, e⟩ => ?_⟩, rear, h.not_open o.back,
    fun c hc => (short c hc).imp_right (·.imp_right (·.1.trans child))⟩
  · have := ahead_not d (net.move [(net.point d σ, y)] d σ)
    rw [add_table, reach, rear]
    omega
  · -- Had the chain arrived at a cipher query, the chain of that query would have met an old entry.
    rw [Bool.not_not, add_table, tip_of_not_open stop] at e
    have anchored : s.Anchored (!d) (net.move [(net.point d σ, y)] d σ) :=
      ⟨l, hl, by rw [e]; exact tip_start (I.sound.link_start l hl _)⟩
    refine h.not_open_of_big o.back (by_contra fun n => (lucky.miss _ o.back.2 n).1 (.inr ⟨_, _, o.back.1, .inl anchored, rfl⟩))
      (.inl anchored) ?_
    rw [h.valid_new.move_move o, open_iff]
    omega

/-- A cipher query at a new point, whose answer is not an occupied point. -/
theorem link (rest : s.AtRest) (start : ∀ e, ahead e (l e) = r) (key : ∀ e, (l !e).2.1 = (l e).2.1)
    (new : ∀ l', s.Known l' → l' d ≠ l d) (free : ¬s.Occupied (net.point (!d) (l !d))) :
    (s.link l).Invariant (j + 1) ∧ (s.link l).AtRest := by
  have := net.rounds
  have := net.width
  have pos : 0 < ahead (!d) (l !d) := by rw [start]; omega
  have stop : ¬net.Open s.table (!d) (l !d) := fun o => free (.inl o.2)
  have apart : ∀ e, ∀ l' ∈ s.links, l' e ≠ l e := forall_dir d (fun l' hl => new l' (.inl hl))
    fun l' hl e => free (.inr ⟨_, _, pos, .inl ⟨l', hl, (tip_start (start _)).trans e.symm⟩, rfl⟩)
  -- The chain at the query is neither complete nor ripe, and the one at the answer is trivial.
  have gap : 0 < ahead d (net.tip s.table d (l d)) := Nat.pos_of_ne_zero fun full =>
    let ⟨l', known, e, _⟩ := I.sound.known_of_full (start d) full
    new l' known e
  have five : net.reach s.table d (l d) < 6 := not_le.1 fun six =>
    have f := I.sound.front six gap fun ⟨l', hl, e⟩ => apart d l' hl (e.symm.trans (tip_start (start d)))
    rest _ f.long (f.ripe gap)
  have len : (net.grow s.table ⟨true, l⟩).length < 6 := by rwa [length_grow_link start d, reach_of_not_open stop]
  have unripe : ¬(net.grow s.table ⟨true, l⟩).Ripe := fun k => len.not_ge k.1
  have sub : (s.link l).long ⊆ insert (net.grow s.table ⟨true, l⟩) s.long := fun c hc => by
    rw [Finset.mem_insert, mem_long]
    obtain ⟨l', hl, gap, rfl⟩ | ⟨σ, free, len, rfl⟩ := mem_long.1 hc
    · exact (Finset.mem_insert.1 hl).imp (fun e : l' = l => e ▸ rfl) fun hl => .inl ⟨l', hl, gap, rfl⟩
    · exact .inr (.inr ⟨σ, fun e ⟨l', hl, k⟩ => free e ⟨l', Finset.mem_insert_of_mem hl, k⟩, len, rfl⟩)
  have last : (net.grow s.table ⟨true, l⟩).last (!d) = l !d := tip_of_not_open stop
  refine ⟨⟨I.sound.insert_link start key apart len.le, ?_, (Finset.card_insert_le ..).trans (Nat.succ_le_succ I.links),
    forall_mem_link (fun _ => ⟨!d, fun two => (stop (open_iff.2 (Nat.two_pos.trans_le two))).elim⟩) I.outward⟩,
    fun c hc => (Finset.mem_insert.1 (sub hc)).elim (· ▸ unripe) (rest c)⟩
  rw [show 2 * (j + 1) + (2 - net.w) * (s.link l).crossings = 2 * j + (2 - net.w) * s.crossings + 2 by rw [State.link]; ring]
  -- The endpoint at the answer belongs to no other chain, and differs from the chain's other endpoint.
  refine I.orderly.link (d := !d) sub unripe (fun c hc e => ?_) ?_ <;> rw [Ne, endpoint_eq_iff, last]
  · rintro (⟨pos, -, eq⟩ | ⟨rfl, eq⟩)
    exacts [free (.inr ⟨_, _, pos, I.sound.longEnd hc e, eq⟩), free (.inr ⟨_, _, pos, eq ▸ I.sound.longEnd hc _, rfl⟩)]
  · rw [Bool.not_not]
    rintro (⟨-, -, eq⟩ | ⟨eq, -⟩)
    · have : before d (net.point (!d) (l !d)).1 + ahead d (net.tip s.table d (l d)) = r := eq ▸ net.round_point gap
      have := start (!d) ▸ net.round_point pos
      have := before_not d (net.point (!d) (l !d)).1
      have := start d ▸ net.reach_add s.table d (l d)
      omega
    · simp at eq

/-! ## The size of the table -/

variable {q t : ℕ} (good : s.Good q t)
include good

omit I in
theorem budget_le (le : j ≤ q) : 2 * j + (2 - net.w) * s.crossings ≤ net.size q := by
  have := good.accidents
  rcases net.width with w | w <;> simp only [size, w] <;> omega

/-- **The table has at most `2 q` entries of each round,** or `3 q` for permutations (Lemma 20.6). -/
theorem count_le (le : j ≤ q) (i : Fin r) : count s.table i ≤ net.size q := (I.orderly.count_le i).trans (budget_le good le)

/-- There is room for an entry that a ripe chain lacks. -/
theorem count_lt_of_ripe (le : j ≤ q) {i : Fin r} (hc : c ∈ s.long) (ripe : c.Ripe) (lacks : c.lacks i = 1) :
    count s.table i < net.size q := (I.orderly.count_lt hc ripe lacks).trans_le (budget_le good le)

/-- There is room for the answer to another query. -/
theorem count_lt (lt : j < q) (i : Fin r) : count s.table i < net.size q := by
  have := I.orderly.count_le i
  have := budget_le good (j := j + 1) lt
  omega

end Invariant
end State
end SixRounds.Birthday
