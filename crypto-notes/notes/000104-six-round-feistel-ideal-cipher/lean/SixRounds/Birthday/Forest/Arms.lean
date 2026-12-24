import SixRounds.Birthday.Moves

/-!
# The fresh endpoints of a lucky move

A new entry joins two chains of the old table, its *arms*. An arm is given by its front `(d, σ)`, at which the new entries are
open; the opposite arm is `(!d, move B d σ)`. Some arms are `Marked`. The far endpoint of a marked arm was not occupied before
the move, and is the far endpoint of no other marked arm.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s : State net} {C : Finset (Point r Tag W)}
  {T B : List (Entry r Tag W)} {d d' : Bool} {σ σ' : Vertex r K X} {l : ℕ}

namespace State

/-- The last pair of a chain leads to its endpoint. -/
theorem Lead.leadsTo_tip (h : s.Lead (!d) ((net.move s.table !d)^[l] σ)) (hT : net.Valid s.table)
    (len : net.reach s.table (!d) σ = l + 1) (far : 0 < ahead (!d) (net.tip s.table (!d) σ)) :
    s.LeadsTo (!d) ((net.move s.table !d)^[l] σ) (net.point (!d) (net.tip s.table (!d) σ)) := by
  obtain ⟨-, -, -, _, tip⟩ := hT.back (l := l) (d := d) (σ := σ) (by omega)
  have o := h.1.2.1
  have := o.reach_move
  have := o.ahead_move
  rw [← o.tip_move, tip_of_not_open (by rw [open_iff]; omega)] at tip
  rw [← tip] at far ⊢
  exact ⟨h, by omega, rfl⟩

variable (s C B) in
/-- The arms whose far endpoints are fresh: a trivial arm opposite a big one, an arm of length two at a chosen
point opposite a nontrivial one, and an arm of length three at a random point. -/
def Marked (d : Bool) (σ : Vertex r K X) : Prop :=
  net.Open B d σ ∧
    (net.reach s.table (!d) σ = 0 ∧ net.point (!d) (net.move B d σ) ∈ C ∧ s.Big C (!d) (net.move B d σ) ∨
      net.reach s.table (!d) σ = 2 ∧ net.point d σ ∈ C ∧ net.Open s.table d (net.move B d σ) ∨
      net.reach s.table (!d) σ = 3 ∧ net.point d σ ∉ C)

variable [Fintype K] [Fintype X]

variable (s C B) in
/-- A lucky move from a sound state. -/
structure LuckyMove : Prop where
  sound : s.Sound
  batch : s.Batch C B
  lucky : s.Lucky C B

namespace LuckyMove
variable (h : s.LuckyMove C B)
include h

/-! ## The two arms of a new entry -/

theorem valid : net.Valid (s.table ++ B) := h.batch.valid h.sound h.lucky
theorem valid_new : net.Valid B := valid_of_nodup h.batch.rounds
theorem not_open (o : net.Open B d σ) : ¬net.Open s.table d σ := fun old => h.batch.new h.lucky _ o.2 old.2

/-- An arm is determined by its far end. -/
theorem tip_far (o : net.Open B d σ) : net.tip s.table d (net.tip s.table (!d) σ) = σ := by
  rw [h.sound.valid.tip_tip, tip_of_not_open (h.not_open o)]

theorem reach_far (o : net.Open B d σ) : net.reach s.table d (net.tip s.table (!d) σ) = net.reach s.table (!d) σ := by
  rw [h.sound.valid.reach_tip', reach_of_not_open (h.not_open o), Nat.zero_add]

/-- The two arms lie on one chain of the new table. -/
theorem tip_opposite (o : net.Open B d σ) (e : Bool) :
    net.tip (s.table ++ B) e (net.move B d σ) = net.tip (s.table ++ B) e σ := by
  rw [← h.valid.move_right o, h.valid.tip_move (open_append.2 (.inr o))]

/-- If the opposite arm is trivial, the new chain ends there. -/
theorem tip_of_trivial (o : net.Open B d σ) (live : ¬(s.add C B).Closed σ) (triv : ¬net.Open s.table d (net.move B d σ)) :
    net.tip (s.table ++ B) d σ = net.move B d σ := by
  rw [← h.tip_opposite o]
  refine tip_of_not_open fun o' => (open_append.1 o').elim triv fun o' => live ?_
  simpa only [Closed, add_table, h.tip_opposite o] using h.batch.closes h.valid _ (forall_dir d o' o.back)

/-- The arm opposite a big one is trivial. -/
theorem not_open_of_big (o : net.Open B d σ) (chosen : net.point d σ ∈ C) (big : s.Big C d σ) :
    ¬net.Open s.table d (net.move B d σ) := fun o' =>
  h.lucky.extend d σ (by have := o.ahead_move; have := o'.1; omega) chosen big (.inl o'.2)

/-! ## Marked arms -/

/-- A big chain gets a fresh endpoint. -/
theorem marked_of_big (o : net.Open B d σ) (chosen : net.point d σ ∈ C) (big : s.Big C d σ) :
    s.Marked C B (!d) (net.move B d σ) := by
  refine ⟨o.back, .inl ?_⟩
  rw [Bool.not_not, h.valid_new.move_move o]
  exact ⟨reach_of_not_open (h.not_open_of_big o chosen big), chosen, big⟩

/-- The far end of a marked arm was not the end of a long chain. -/
theorem not_longEnd (m : s.Marked C B d σ) : ¬s.LongEnd (!d) (net.tip s.table (!d) σ) := by
  rw [LongEnd, Anchored, Bool.not_not, h.tip_far m.1, h.reach_far m.1]
  rintro (⟨c, hc, rfl⟩ | long)
  · exact m.1.1.ne' (by simpa using h.sound.link_end hc !d)
  · have := m.2; omega

/-- **The far endpoint of a marked arm was not occupied.** -/
theorem not_occupied (m : s.Marked C B d σ) (far : 0 < ahead (!d) (net.tip s.table (!d) σ)) :
    ¬s.Occupied (net.point (!d) (net.tip s.table (!d) σ)) := by
  obtain ⟨o, ⟨len, chosen, big⟩ | ⟨len, chosen, join⟩ | ⟨len, random⟩⟩ := m
  · rw [tip_of_not_open (by rw [open_iff]; omega)] at far ⊢
    have := o.back.ahead_move
    have fresh := h.lucky.extend (!d) (net.move B d σ)
    rw [h.valid_new.move_move o] at this fresh
    exact fresh (by omega) chosen big
  · have clear := h.lucky.join d σ o.1 chosen len.ge join
    exact (clear.2 _ (Lead.leadsTo_tip (l := 1) clear.1 h.sound.valid len far)).1
  · have clear := (h.lucky.triple d σ o random len.ge).1
    exact (clear.2 _ (Lead.leadsTo_tip (l := 2) clear.1 h.sound.valid len far)).1

/-- An arm of length three at a random point shares its far endpoint with no nontrivial arm at a chosen point. -/
theorem triple_apart (o : net.Open B d σ) (o' : net.Open B d' σ') (far : 0 < ahead (!d) (net.tip s.table (!d) σ))
    (far' : 0 < ahead (!d') (net.tip s.table (!d') σ'))
    (eq : net.point (!d') (net.tip s.table (!d') σ') = net.point (!d) (net.tip s.table (!d) σ))
    (len : net.reach s.table (!d) σ = 3) (random : net.point d σ ∉ C) (chosen : net.point d' σ' ∈ C) :
    net.reach s.table (!d') σ' = 0 := by
  obtain ⟨clear, apart⟩ := h.lucky.triple d σ o random len.ge
  exact reach_of_not_open fun old =>
    apart _ (Lead.leadsTo_tip (l := 2) clear.1 h.sound.valid len far) ⟨d', σ', o'.1, chosen, old, far', eq⟩

/-- For permutations, exactly one of the two arms is at a chosen point. -/
theorem chosen_opposite (w : net.w = 1) (o : net.Open B d σ) : net.point d σ ∈ C ↔ net.point (!d) (net.move B d σ) ∉ C := by
  rw [move, net.point_next o.1]; exact h.batch.one_chosen w _ (answer_mem o.2)

/-- Of two new entries of permutations, a chain meets the one with the chosen point first. -/
theorem chosen_first (w : net.w = 1) (o : net.Open B d σ) {z : Point r Tag W} (hz : z ∈ net.points B) :
    (net.point d σ ∈ C → before d (net.point d σ).1 ≤ before d z.1) ∧
      (net.point d σ ∉ C → before d z.1 ≤ before d (net.point d σ).1) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have := h.batch.outermost w _ c z hz
    rw [net.sign_point w] at this
    omega
  · have := h.batch.outermost w _ (not_not.1 (mt (h.chosen_opposite w o).2 c)) z hz
    rw [net.sign_point w, move, net.point_next o.1, net.round_flip] at this
    have := before_not d z.1
    have := before_not d (net.point d σ).1
    dsimp only at *
    omega

/-- Arms that share the far endpoint of a marked arm have its direction and its length. This is arithmetic on the rounds. -/
theorem same_shape (m : s.Marked C B d σ) (o' : net.Open B d' σ') (m' : s.Marked C B d' σ' ∨ net.w = 1)
    (far : 0 < ahead (!d) (net.tip s.table (!d) σ)) (far' : 0 < ahead (!d') (net.tip s.table (!d') σ'))
    (eq : net.point (!d') (net.tip s.table (!d') σ') = net.point (!d) (net.tip s.table (!d) σ)) :
    d' = d ∧ net.reach s.table (!d') σ' = net.reach s.table (!d) σ := by
  have round := before_far m.1.1 far
  have round' := eq ▸ before_far o'.1 far'
  have apart := h.triple_apart m.1 o' far far' eq
  have apart' := h.triple_apart o' m.1 far' far eq.symm
  have kind := m.2
  rcases net.width with w | w
  · obtain rfl : d' = d := by simpa [net.sign_point w] using congrArg (fun z => net.sign z.2.1) eq
    have := h.chosen_first w m.1 o'.2
    have := h.chosen_first w o' m.1.2
    have := h.batch.near w m.1.2 o'.2 d'
    have := h.batch.near w o'.2 m.1.2 d'
    have := h.chosen_opposite w m.1
    refine ⟨rfl, ?_⟩
    clear h m m' o' far far' eq
    by_cases c : net.point d' σ ∈ C <;> by_cases c' : net.point d' σ' ∈ C <;> rcases kind with k | k | k <;> grind -etaStruct
  · have m' := m'.resolve_right (by omega)
    have kind' := m'.2
    obtain ⟨j, rounds⟩ := h.batch.functions' w d
    have := rounds _ m.1.2
    have := rounds _ o'.2
    have opposite {d σ} (o : net.Open B d σ) : net.point (!d) (net.move B d σ) = net.point d σ := by
      rw [move, net.point_next o.1, net.flip_eq w]
    rw [opposite m.1] at kind
    rw [opposite o'] at kind'
    have := before_not d (net.point d' σ').1
    have := before_not d (net.point (!d) (net.tip s.table (!d) σ)).1
    generalize net.reach s.table (!d') σ' = a' at *
    by_cases c : net.point d σ ∈ C <;> by_cases c' : net.point d' σ' ∈ C <;>
      simp only [c, c', not_true, not_false_iff, true_and, and_true, false_and, and_false, or_false, false_or,
        forall_true_left, false_imp_iff, imp_true_iff] at * <;>
      rcases Bool.eq_or_eq_not d' d with rfl | rfl <;> first | exact ⟨rfl, by omega⟩ | (exfalso; omega)

/-- **The far endpoint of a marked arm is its own.** For permutations, it is not even shared with an unmarked arm of a long
chain. -/
theorem marked_unique (m : s.Marked C B d σ) (o' : net.Open B d' σ')
    (m' : s.Marked C B d' σ' ∨ net.w = 1 ∧ (net.reach s.table (!d') σ' = 2 → net.Open s.table d' (net.move B d' σ')))
    (far : 0 < ahead (!d) (net.tip s.table (!d) σ)) (far' : 0 < ahead (!d') (net.tip s.table (!d') σ'))
    (eq : net.point (!d') (net.tip s.table (!d') σ') = net.point (!d) (net.tip s.table (!d) σ)) : d' = d ∧ σ' = σ := by
  obtain ⟨rfl, same⟩ := h.same_shape m o' (m'.imp_right (·.1)) far far' eq
  have round := before_far m.1.1 far
  have round' := eq ▸ before_far o'.1 far'
  have port : net.point d' σ' = net.point d' σ :=
    point_unique (d := d') h.batch.rounds o'.2 m.1.2 (by omega) fun w => by simp only [net.sign_point w]
  have hT := h.sound.valid
  -- Two different arms with the same endpoints would make the far one a doubled point.
  have parallel {l} (hl : l = 1 ∨ l = 2) (len : net.reach s.table (!d') σ = l + 1)
      (clear : s.LeadsClear (!d') ((net.move s.table !d')^[l] σ)) (lead : s.Lead (!d') ((net.move s.table !d')^[l] σ')) :
      σ' = σ := by
    obtain ⟨back, le, level, -⟩ := hT.back (l := l) (d := d') (σ := σ) (by omega)
    obtain ⟨back', le', level', -⟩ := hT.back (l := l) (d := d') (σ := σ') (by omega)
    have leads := clear.1.leadsTo_tip hT len far
    have := m.1.1
    have := o'.1
    by_contra ne
    refine (clear.2 _ leads).2 ⟨_, _, _, fun e => ne (by rw [← back', ← e, back]), leads,
      eq ▸ lead.leadsTo_tip hT (same.trans len) far', l, net.point d' σ, hl, ?_, ?_⟩ <;> rw [ComesFrom, Bool.not_not]
    exacts [⟨le, by omega, by rw [back]⟩, ⟨le', by omega, by rw [back', port]⟩]
  refine ⟨rfl, ?_⟩
  obtain ⟨o, ⟨len, -⟩ | ⟨len, chosen, join⟩ | ⟨len, random⟩⟩ := m
  · have tip := tip_of_not_open (net := net) (T := s.table) (d := !d') (σ := σ) (by rw [open_iff]; omega)
    have tip' := tip_of_not_open (net := net) (T := s.table) (d := !d') (σ := σ') (by rw [open_iff]; omega)
    rw [tip'] at far' eq
    rw [tip] at eq
    exact net.eq_of_points o'.1 far' o.1 port eq
  · refine parallel (.inl rfl) len (h.lucky.join _ _ o.1 chosen len.ge join)
      (h.lucky.join _ _ o'.1 (port ▸ chosen) (by omega) ?_).1
    rcases m' with ⟨-, k | k | k⟩ | k
    exacts [by omega, k.2.2, by omega, k.2 (by omega)]
  · exact parallel (.inr rfl) len (h.lucky.triple _ _ o random len.ge).1
      (h.lucky.triple _ _ o' (port ▸ random) (by omega)).1.1

end LuckyMove
end State
end SixRounds.Birthday
