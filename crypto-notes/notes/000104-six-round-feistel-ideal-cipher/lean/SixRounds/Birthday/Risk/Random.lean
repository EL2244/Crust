import SixRounds.Birthday.Moves
import SixRounds.Birthday.Risk.Counting

/-!
# The randomness in a move

Each entry that a move adds is, taken by itself, a *trial* (compare Lemma 22.1): it is distributed like an entry drawn at
a chosen point, or (for the two adapted Feistel entries) its input and its output are independent and uniform. The entries of one
move are not independent of each other, and no bound needs them to be.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {d : Bool} {j : ℕ} {σ σ' : Vertex r K X}
  {z : Point r Tag W} {y y' : W} {s : State net} {C : Finset (Point r Tag W)}

/-- The probability of guessing a word. -/
def chance (W : Type) : ℝ := 1 / Nat.card W

theorem chance_nonneg : 0 ≤ chance W := by unfold chance; positivity

namespace Network
variable {B : List (Entry r Tag W)}

/-- A vertex is determined by the point behind it and the word of the point ahead. -/
theorem next_eq_next (h : 2 ≤ ahead d σ) (level : ahead (!d) σ' = ahead (!d) σ)
    (back : net.point (!d) (net.next d σ y) = net.point (!d) (net.next d σ' y'))
    (word : (net.point d (net.next d σ y)).2.2 = (net.point d (net.next d σ' y')).2.2) : net.next d σ y = net.next d σ' y' := by
  have := ahead_not d σ
  have := ahead_not d σ'
  have := net.levels_next (d := d) (σ := σ) (by omega) y
  have := net.levels_next (d := d) (σ := σ') (by omega) y'
  have slot : net.Slot d (ahead (!d) σ + 1) (net.point d (net.next d σ y)) := slot_point (by omega) (by omega)
  have slot' : net.Slot d (ahead (!d) σ + 1) (net.point d (net.next d σ' y')) := slot_point (by omega) (by omega)
  refine net.eq_of_points (d := d) (by omega) (by omega) (by omega) (Prod.ext (slot.round_eq slot') (Prod.ext ?_ word)) back
  rcases net.width with w | w
  · exact net.sign_injective w (slot.sign_eq slot')
  · rw [← net.tag_point w d, back, net.tag_point w]

theorem Open.same_point (o : net.Open B d σ) (o' : net.Open B d σ') (h : (B.map (·.1.1)).Nodup)
    (level : ahead (!d) σ' = ahead (!d) σ) : net.point d σ = net.point d σ' :=
  have slot := slot_point (net := net) o.1 rfl
  have slot' := slot_point (net := net) o'.1 level
  point_unique h o.2 o'.2 (slot.1.trans slot'.1.symm) fun _ => slot.sign_eq slot'

theorem Open.same_back (o : net.Open B d σ) (o' : net.Open B d σ') (h : (B.map (·.1.1)).Nodup)
    (level : ahead (!d) σ' = ahead (!d) σ) : net.point (!d) (net.move B d σ) = net.point (!d) (net.move B d σ') := by
  rw [move, move, net.point_next o.1, net.point_next o'.1, o.same_point o' h level]

/-- One entry sends different chains to different words. -/
theorem Open.eq_of_word (o : net.Open B d σ) (o' : net.Open B d σ') (h : (B.map (·.1.1)).Nodup) (two : 2 ≤ ahead d σ)
    (level : ahead (!d) σ' = ahead (!d) σ)
    (word : (net.point d (net.move B d σ)).2.2 = (net.point d (net.move B d σ')).2.2) : σ = σ' := by
  have : net.move B d σ = net.move B d σ' := next_eq_next two level (o.same_back o' h level) word
  rw [← (valid_of_nodup h).move_move o, this, (valid_of_nodup h).move_move o']

/-- In this slot the answer of a new entry is uniform given its point. Otherwise the entry was drawn from the other side. -/
def Forward (net : Network r K Tag W X) (C : Finset (Point r Tag W)) (d : Bool) (j : ℕ) : Prop :=
  net.w = 2 ∨ ∃ z ∈ C, net.Slot d j z

end Network

variable [Finite W] [Nonempty W] {Ω : Type} [Finite Ω] [Nonempty Ω]

/-- The distribution of one new entry. -/
inductive Network.Trial (net : Network r K Tag W X) (C : Finset (Point r Tag W)) : (Ω → Entry r Tag W) → Prop
  | drawn {z : Point r Tag W} {y : Ω → W} (chosen : z ∈ C) (uniform : law y = unif W) : Trial net C fun ω => (z, y ω)
  | blind {f : W → Point r Tag W} {p : Ω → W × W} (w : net.w = 2) (inj : Function.Injective f) (uniform : law p = unif (W × W)) :
    Trial net C fun ω => (f (p ω).1, (p ω).2)

/-- The entry of `B` in the round `i` is a trial. -/
def Network.HasTrial (net : Network r K Tag W X) (C : Finset (Point r Tag W)) (B : Ω → List (Entry r Tag W)) (i : Fin r) : Prop :=
  ∃ v : Ω → Entry r Tag W, net.Trial C v ∧ ∀ ω, v ω ∈ net.both (B ω) ∧ (v ω).1.1 = i

theorem pr_le_chance {y : Ω → W} (uniform : law y = unif W) {E : Ω → Prop} (a : W) (h : ∀ ω, E ω → y ω = a) :
    (unif Ω).pr E ≤ chance W :=
  ((unif Ω).pr_mono h).trans ((pr_unif_comp uniform (· = a)).trans (mass_unif' a)).le

namespace State
variable [Fintype K] [Fintype X]

/-- A random move, which adds a trial in each round of `J`. -/
structure Random (s : State net) (C : Finset (Point r Tag W)) (J : Finset (Fin r)) (B : Ω → List (Entry r Tag W)) : Prop where
  batch : ∀ ω, s.Batch C (B ω)
  rounds : ∀ ω, ∀ e ∈ B ω, e.1.1 ∈ J
  trial : ∀ i ∈ J, net.HasTrial C B i

namespace Random
variable {J : Finset (Fin r)} {B : Ω → List (Entry r Tag W)} (hB : s.Random C J B) {ω : Ω}
include hB

theorem round_mem (h : z ∈ net.points (B ω)) : z.1 ∈ J :=
  (mem_both.1 (answer_mem h)).elim (hB.rounds ω _) fun h => by simpa only [net.round_flip] using hB.rounds ω _ h

theorem mem_rounds (ω : Ω) (i : Fin r) : i ∈ (B ω).map (·.1.1) ↔ i ∈ J := by
  refine ⟨fun h => let ⟨e, he, eq⟩ := List.mem_map.1 h; eq ▸ hB.rounds ω e he, fun h => ?_⟩
  obtain ⟨v, -, hv⟩ := hB.trial i h
  exact List.mem_map.2 ((mem_both.1 (hv ω).1).elim (⟨_, ·, (hv ω).2⟩) (⟨_, ·, (net.round_flip _).trans (hv ω).2⟩))

theorem length_eq (ω : Ω) : (B ω).length = J.card := by
  rw [← List.length_map (·.1.1), ← List.toFinset_card_of_nodup (hB.batch ω).rounds]
  exact congrArg _ (Finset.ext fun i => by rw [List.mem_toFinset, hB.mem_rounds])

theorem count_eq (ω : Ω) (i : Fin r) : count (s.table ++ B ω) i = count s.table i + if i ∈ J then 1 else 0 := by
  have := (hB.batch ω).rounds.count (a := i)
  simp only [hB.mem_rounds, List.count, List.countP_map] at this
  rw [count, List.countP_append, ← this]
  rfl

/-- **An event that determines a new entry is unlikely.** It is enough that it determines the answer given the point, or, for
an entry that is drawn from the other side, the whole step given the point on that side. -/
theorem pr_step_le (G : Vertex r K X → W → Prop) (level : ∀ σ y, G σ y → ahead (!d) σ = j)
    (forward : net.Forward C d j → ∀ σ y σ' y', G σ y → G σ' y' → net.point d σ = net.point d σ' → y = y')
    (backward : ¬net.Forward C d j → ∀ σ y σ' y', G σ y → G σ' y' →
      net.point (!d) (net.next d σ y) = net.point (!d) (net.next d σ' y') → σ = σ' ∧ y = y') :
    ((unif Ω).pr fun ω => ∃ σ, net.Open (B ω) d σ ∧ G σ (net.answer (B ω) (net.point d σ))) ≤ chance W := by
  refine pr_le_of_witness chance_nonneg fun ω₀ _ ⟨σ₀, o₀, g₀⟩ => ?_
  have slot {ω σ y} (o : net.Open (B ω) d σ) (g : G σ y) : net.Slot d j (net.point d σ) := slot_point o.1 (level _ _ g)
  obtain ⟨v, trial, hv⟩ := hB.trial _ (hB.round_mem o₀.2)
  have same {ω σ y} (o : net.Open (B ω) d σ) (g : G σ y) (sign : net.sign (net.point d σ₀).2.1 = net.sign (v ω).1.2.1) :
      (net.point d σ, net.answer (B ω) (net.point d σ)) = v ω :=
    entry_unique (hB.batch ω).rounds (answer_mem o.2) (hv ω).1 (((slot o g).round_eq (slot o₀ g₀)).trans (hv ω).2.symm)
      (((slot o g).sign_eq (slot o₀ g₀)).trans sign)
  cases trial with
  | @blind f p w _ uniform =>
    refine le_trans (b := (unif Ω).pr fun ω => ∃ σ, net.point d σ = f (p ω).1 ∧ G σ (p ω).2) ?_ ?_
    · refine Law.pr_mono _ fun ω ⟨σ, o, g⟩ => ?_
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (same o g (by simp only [net.sign_eq w]))
      exact ⟨σ, e₁, e₂ ▸ g⟩
    rw [pr_unif_comp uniform fun p => ∃ σ, net.point d σ = f p.1 ∧ G σ p.2, pr_unif_prod]
    exact Law.ex_le_const _ fun a => pr_le_of_witness chance_nonneg fun y _ ⟨σ, e, g⟩ =>
      pr_le_chance law_id y fun y' ⟨σ', e', g'⟩ => forward (.inl w) _ _ _ _ g' g (e'.trans e.symm)
  | @drawn z y chosen uniform =>
    refine pr_le_chance uniform (y ω₀) fun ω ⟨σ, o, g⟩ => ?_
    by_cases sign : net.sign (net.point d σ₀).2.1 = net.sign z.2.1
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (same o g sign)
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj (same o₀ g₀ sign)
      exact e₂.symm.trans ((forward (.inr ⟨z, chosen, e₁ ▸ slot o g⟩) _ _ _ _ g g₀ (e₁.trans e₃.symm)).trans e₄)
    have w : net.w = 1 := net.width.resolve_right fun w => sign (by simp only [net.sign_eq w])
    have flipped {ω σ a} (o : net.Open (B ω) d σ) (g : G σ a) :
        net.flip (net.point d σ, net.answer (B ω) (net.point d σ)) = (z, y ω) :=
      entry_unique (hB.batch ω).rounds (flip_mem_both (answer_mem o.2)) (hv ω).1
        ((net.round_flip _).trans (((slot o g).round_eq (slot o₀ g₀)).trans (hv ω).2.symm))
        (by rw [net.sign_flip w, net.sign_point w]; rw [net.sign_point w] at sign; exact Bool.not_eq.2 sign)
    have behind : ¬net.Forward C d j := by
      rintro (w' | ⟨z', mem, slot'⟩)
      · omega
      obtain rfl := point_unique (hB.batch ω).rounds ((hB.batch ω).chosen z' mem).1 o.2 (slot'.1.trans (slot o g).1.symm)
        fun _ => slot'.sign_eq (slot o g)
      exact ((hB.batch ω).one_chosen w _ (answer_mem o.2)).1 mem (by rwa [flipped o g])
    obtain ⟨rfl, e⟩ := backward behind _ _ _ _ g g₀ (by rw [net.point_next o.1, net.point_next o₀.1, flipped o g, flipped o₀ g₀])
    exact congrArg Prod.snd ((flipped o g).symm.trans (e ▸ flipped o₀ g₀))

/-- A point that is not chosen is rarely hit. -/
theorem pr_point_le (hz : z ∉ C) : ((unif Ω).pr fun ω => z ∈ net.points (B ω)) ≤ chance W := by
  refine pr_le_of_witness chance_nonneg fun ω₀ _ h₀ => ?_
  obtain ⟨v, trial, hv⟩ := hB.trial _ (hB.round_mem h₀)
  have same {ω} (h : z ∈ net.points (B ω)) := entry_unique (hB.batch ω).rounds (answer_mem h) (hv ω).1 (hv ω).2.symm
  cases trial with
  | @blind f p w inj uniform =>
    have eq {ω} (h : z ∈ net.points (B ω)) : z = f (p ω).1 := congrArg Prod.fst (same h (by simp only [net.sign_eq w]))
    exact pr_le_chance (y := fun ω => (p ω).1) ((law_comp uniform Prod.fst).trans ((law_fst id).trans law_id)) (p ω₀).1
      fun ω h => inj ((eq h).symm.trans (eq h₀))
  | @drawn z₀ y chosen uniform =>
    have sign : net.sign z.2.1 ≠ net.sign z₀.2.1 := fun e => hz ((Prod.mk.inj (same h₀ e)).1 ▸ chosen)
    have w : net.w = 1 := net.width.resolve_right fun w => sign (by simp only [net.sign_eq w])
    have eq {ω} (h : z ∈ net.points (B ω)) : z = (net.flip (z₀, y ω)).1 :=
      congrArg Prod.fst (entry_unique (hB.batch ω).rounds (answer_mem h) (flip_mem_both (hv ω).1)
        ((net.round_flip _).trans (hv ω).2).symm (by rw [net.sign_flip w]; exact Bool.eq_not.2 sign))
    exact pr_le_chance uniform (y ω₀) fun ω h => net.flip_injective w z₀ ((eq h).symm.trans (eq h₀))

/-- A chain at a chosen point is sent to a uniform point. -/
theorem pr_move_le (two : 2 ≤ ahead d σ) (chosen : net.point d σ ∈ C) (z : Point r Tag W) :
    ((unif Ω).pr fun ω => net.point d (net.move (B ω) d σ) = z) ≤ chance W := by
  refine le_trans (Law.pr_mono _ fun ω h => ⟨σ, ⟨by omega, ((hB.batch ω).chosen _ chosen).1⟩, rfl, h⟩)
    (hB.pr_step_le (d := d) (j := ahead (!d) σ) (fun τ y => τ = σ ∧ net.point d (net.next d σ y) = z) (fun _ _ h => by rw [h.1])
      (fun _ _ _ _ _ h h' _ => net.word_next_injective two (by simp only [h.2, h'.2]))
      fun h => (h (.inr ⟨_, chosen, slot_point (by omega) rfl⟩)).elim)

/-- An adapted Feistel entry rarely joins a given chain to a given point. -/
theorem pr_blind_le (w : net.w = 2) (two : 2 ≤ ahead d σ) (random : net.point d σ ∉ C) (z : Point r Tag W) :
    ((unif Ω).pr fun ω => net.Open (B ω) d σ ∧ net.point d (net.move (B ω) d σ) = z) ≤ chance W * chance W := by
  refine pr_le_of_witness (mul_nonneg chance_nonneg chance_nonneg) fun ω₀ _ ⟨o₀, h₀⟩ => ?_
  obtain ⟨v, trial, hv⟩ := hB.trial _ (hB.round_mem o₀.2)
  have same {ω} (o : net.Open (B ω) d σ) :=
    entry_unique (hB.batch ω).rounds (answer_mem o.2) (hv ω).1 (hv ω).2.symm (by simp only [net.sign_eq w])
  cases trial with
  | drawn chosen _ => exact (random ((Prod.mk.inj (same o₀)).1 ▸ chosen)).elim
  | @blind f p _ inj uniform =>
    refine (pr_le_chance uniform (p ω₀) fun ω ⟨o, h⟩ => ?_).trans (by simp [chance])
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (same o)
    obtain ⟨e₃, e₄⟩ := Prod.mk.inj (same o₀)
    exact Prod.ext (inj (e₁.symm.trans e₃))
      (e₂.symm.trans ((net.word_next_injective two (congrArg (·.2.2) (h.trans h₀.symm))).trans e₄))

end Random
end State
end SixRounds.Birthday
