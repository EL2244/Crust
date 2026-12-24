import SixRounds.Birthday.Risk.Random

/-!
# Few pairs lead to any one point

The pairs fall on the words of the next round like balls into bins. A new entry puts at most one ball into a given bin, with
probability at most `m / |W|`. If the probabilities that are still to come add up to `p`, then `k` more balls arrive with
probability at most `p ^ k / k!`. The sum of these bounds over all bins does not grow in expectation. This is
the paper's Lemma 18.4, applied as in its Lemma 22.2.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network

/-- The bound on `k` successes in trials whose probabilities add up to `p`. -/
def tail (k : ℕ) (p : ℝ) : ℝ := p ^ k / k.factorial

theorem tail_nonneg {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : 0 ≤ tail k p := by unfold tail; positivity

theorem tail_antitone {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {k l : ℕ} (h : k ≤ l) : tail l p ≤ tail k p :=
  div_le_div₀ (by positivity) (pow_le_pow_of_le_one hp hp' h) (Nat.cast_pos.2 k.factorial_pos)
    (Nat.cast_le.2 (Nat.factorial_le h))

theorem tail_add_le {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 ≤ ε) (k : ℕ) : tail (k + 1) p + ε * tail k p ≤ tail (k + 1) (p + ε) := by
  unfold tail
  grw [← pow_add_mul_le_add_pow (b := ε) hp (by positivity), Nat.factorial_succ]
  exact le_of_eq (by push_cast; field_simp)

/-- One trial, which succeeds with probability at most `ε`. -/
theorem ex_tail_le {Ω : Type} {μ : Law Ω} {E : Ω → Prop} [DecidablePred E] {p ε : ℝ} (hp : 0 ≤ p) (h : μ.pr E ≤ ε) (k : ℕ) :
    (μ.ex fun ω => if E ω then tail (k - 1) p else tail k p) ≤ tail k (p + ε) := by
  rcases k with _ | k
  · simp [tail]
  rw [μ.ex_ite, Nat.add_sub_cancel]
  have := tail_add_le hp ((μ.pr_nonneg E).trans h) k
  have := mul_le_mul_of_nonneg_right h (tail_nonneg hp k)
  have := mul_nonneg (μ.pr_nonneg E) (tail_nonneg hp (k + 1))
  linarith

/-- The directions and rounds in which a new entry can complete a pair that leads to a further round. -/
def innerSlots (r : ℕ) : Finset (Bool × Fin r) := Finset.univ.filter fun p => 1 ≤ before p.1 p.2 ∧ before p.1 p.2 + 2 ≤ r

namespace State
variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {d : Bool} {q t : ℕ} {s : State net}
  {C : Finset (Point r Tag W)} {μ : Vertex r K X} {z : Point r Tag W} [Fintype K] [Fintype X]

/-- A new pair consists of an old entry and a new one. -/
theorem LeadsTo.of_add {B : List (Entry r Tag W)} (h : (s.add C B).LeadsTo d μ z) (hT : net.Valid (s.table ++ B)) :
    net.Open s.table (!d) μ ∧ (s.LeadsTo d μ z ∨ net.Open B d μ ∧ net.point d (net.move B d μ) = z) := by
  obtain ⟨⟨rising, free⟩, two, eq⟩ := h
  rw [add_table] at rising eq
  rcases open_append.1 rising.2.1 with o | o
  · exact ⟨(rising.of_append o).1, .inl ⟨⟨rising.of_append o, fun h => free (.inl h)⟩, two, by rwa [o.move_append] at eq⟩⟩
  · exact ⟨(open_append.1 rising.1).resolve_right fun o' => free (.inr (forall_dir d o o')),
      .inr ⟨o, by rwa [hT.move_right o] at eq⟩⟩

/-- The number of pairs whose later entry is of round `i` and which lead to the word `x`. -/
def balls (s : State net) (d : Bool) (i : Fin r) (x : W) : ℕ :=
  {μ | ahead (!d) μ = before d i ∧ ∃ z, s.LeadsTo d μ z ∧ z.2.2 = x}.ncard

/-- An entry of `B` makes the pair around `μ` one of these. -/
def Lands (s : State net) (B : List (Entry r Tag W)) (d : Bool) (i : Fin r) (x : W) (μ : Vertex r K X) : Prop :=
  net.Open B d μ ∧ ahead (!d) μ = before d i ∧ net.Open s.table (!d) μ ∧ 2 ≤ ahead d μ ∧ (net.point d (net.move B d μ)).2.2 = x

/-- A move puts at most one ball into a bin. -/
theorem Batch.balls_add {B : List (Entry r Tag W)} (hB : s.Batch C B) (hs : s.Sound) (lucky : s.Lucky C B) (d : Bool) (i : Fin r)
    (x : W) : (s.add C B).balls d i x ≤ s.balls d i x + if ∃ μ, s.Lands B d i x μ then 1 else 0 := by
  refine ncard_le_add (B := {μ | s.Lands B d i x μ}) le_rfl ?_ fun μ ⟨level, z, leads, word⟩ => ?_
  · split_ifs with h
    · exact Set.ncard_le_one_iff_subsingleton.2 fun μ ⟨o, level, _, two, word⟩ ν ⟨o', level', _, _, word'⟩ =>
        o.eq_of_word o' hB.rounds two (level'.trans level.symm) (word.trans word'.symm)
    · simp [not_exists.1 h]
  · obtain ⟨back, old | ⟨o, rfl⟩⟩ := leads.of_add (hB.valid hs lucky)
    exacts [.inl ⟨level, z, old, word⟩, .inr ⟨o, level, back, leads.2.1, word⟩]

variable [Fintype W]

/-- A bound on the probability that more than `t` pairs will lead to one word. -/
def collisionRisk (s : State net) (q t : ℕ) : ℝ :=
  ∑ p ∈ innerSlots r, ∑ x, tail (t + 1 - s.balls p.1 p.2 x) ((net.size q - count s.table p.2 : ℕ) * (net.size q * chance W))

omit [Fintype K] [Fintype X] in
theorem collisionRisk_nonneg (s : State net) (q t : ℕ) : 0 ≤ s.collisionRisk q t :=
  have := chance_nonneg (W := W)
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => tail_nonneg (by positivity) _

/-- As long as this bound is below 1, at most `t` pairs lead to any word. -/
theorem ncard_le_of_collisionRisk (h : s.collisionRisk q t < 1) (d : Bool) (i : Fin r) (x : W) :
    {μ | ∃ g, s.LeadsTo d μ (i, g, x)}.ncard ≤ t := by
  have level {μ g} (h : s.LeadsTo d μ (i, g, x)) : before d i = ahead (!d) μ + 1 := h.slot.1
  by_contra! many
  obtain ⟨μ, g, leads⟩ := Set.nonempty_of_ncard_ne_zero many.ne_bot
  have slot := (slot_point (net := net) leads.1.1.2.1.1 rfl).1
  have : {μ | ∃ g, s.LeadsTo d μ (i, g, x)}.ncard ≤ s.balls d (net.point d μ).1 x :=
    Set.ncard_mono fun ν ⟨g', h⟩ => ⟨by have := level h; have := level leads; omega, _, h, rfl⟩
  have u := chance_nonneg (W := W)
  refine h.not_ge (le_trans ?_ (Finset.single_le_sum (a := (d, (net.point d μ).1))
    (fun _ _ => Finset.sum_nonneg fun _ _ => tail_nonneg (by positivity) _) ?_))
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => tail_nonneg (by positivity) _) (Finset.mem_univ x))
    rw [show t + 1 - s.balls d (net.point d μ).1 x = 0 by omega]
    simp [tail]
  · have := leads.1.1.1.1
    have := leads.2.1
    have := ahead_not d μ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩

variable [Finite Tag] [Nonempty W] {Ω : Type} [Finite Ω] [Nonempty Ω] {J : Finset (Fin r)} {B : Ω → List (Entry r Tag W)}

/-- A ball lands in a given bin with probability at most `m / |W|`, since the earlier entry of its pair determines the later. -/
theorem Random.pr_lands (hB : s.Random C J B) (hs : s.Sparse q t) (d : Bool) (i : Fin r) (x : W) :
    ((unif Ω).pr fun ω => ∃ μ, s.Lands (B ω) d i x μ) ≤ net.size q * chance W := by
  refine pr_le_mul _ (thin_points (net := net) hs.bounded (!d) (r - before d i)) chance_nonneg ?_ fun p _ =>
    hB.pr_step_le (d := d) (j := before d i) (fun μ y => ahead (!d) μ = before d i ∧ 0 < ahead (!d) μ ∧ 2 ≤ ahead d μ ∧
      net.point (!d) μ = p ∧ (net.point d (net.next d μ y)).2.2 = x) (fun _ _ => And.left) ?_ ?_
  · exact fun ω _ ⟨μ, o, level, o', two, word⟩ => ⟨_, ⟨slot_point o'.1 (by have := ahead_not (!d) μ; omega), o'.2⟩,
      μ, o, level, o'.1, two, rfl, word⟩
  · rintro - μ y ν y' ⟨-, pos, two, back, word⟩ ⟨-, -, two', back', word'⟩ front
    obtain rfl := net.eq_of_points (by omega) pos (by omega) front (back.trans back'.symm)
    exact net.word_next_injective two (word.trans word'.symm)
  · rintro behind μ y ν y' ⟨level, pos, two, back, word⟩ ⟨level', pos', -, back', word'⟩ same
    have key := congrArg (·.2.1) (next_eq_next two (level'.trans level.symm) same (word.trans word'.symm))
    simp only [net.key_next] at key
    obtain rfl := net.eq_of_key (net.width.resolve_right (behind ∘ .inl)) pos pos' key (back.trans back'.symm)
    exact ⟨rfl, net.word_next_injective two (word.trans word'.symm)⟩

/-- **Few pairs lead to one word:** the bound does not grow in expectation. -/
theorem Random.ex_collisionRisk (hB : s.Random C J B) (hs : s.Sparse q t) (hN : 1000 * net.size q ^ 2 ≤ Nat.card W)
    (room : ∀ i ∈ J, count s.table i < net.size q) :
    ((unif Ω).ex fun ω => if s.Lucky C (B ω) then (s.add C (B ω)).collisionRisk q t else 0) ≤ s.collisionRisk q t := by
  have u := chance_nonneg (W := W)
  let hit d (i : Fin r) x ω := ∃ μ, s.Lands (B ω) d i x μ
  -- The probabilities that are still to come in the round `i` after this move.
  let left (i : Fin r) : ℝ := (net.size q - (count s.table i + if i ∈ J then 1 else 0) : ℕ) * (net.size q * chance W)
  have left_nonneg (i) : 0 ≤ left i := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have left_le (i) : left i ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le ..)) (by positivity)).trans ?_
    rw [← mul_assoc, chance, mul_one_div, ← sq]
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : net.size q ^ 2 ≤ Nat.card W)) (Nat.cast_nonneg _)
  calc _ ≤ (unif Ω).ex fun ω => ∑ p ∈ innerSlots r, ∑ x, if hit p.1 p.2 x ω then tail (t + 1 - s.balls p.1 p.2 x - 1) (left p.2)
        else tail (t + 1 - s.balls p.1 p.2 x) (left p.2) := Law.ex_mono _ fun ω => ?_
    _ ≤ _ := ?_
  · split_ifs with lucky
    · refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun x _ => ?_
      have := (hB.batch ω).balls_add hs.toSound lucky p.1 p.2 x
      rw [add_table, hB.count_eq]
      by_cases h : hit p.1 p.2 x ω
      · rw [ite_eq_left h] at this ⊢; exact tail_antitone (left_nonneg _) (left_le _) (by omega)
      · rw [ite_eq_right h] at this ⊢; exact tail_antitone (left_nonneg _) (left_le _) (by omega)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> exact tail_nonneg (left_nonneg _) _
  simp only [Law.ex_sum]
  refine Finset.sum_le_sum fun (d, i) _ => Finset.sum_le_sum fun x _ => ?_
  by_cases mem : i ∈ J
  · refine (ex_tail_le (E := hit d i x) (left_nonneg i) (hB.pr_lands hs d i x) _).trans_eq (congrArg (tail _) ?_)
    simp only [left, ite_eq_left mem]
    rw [show net.size q - count s.table i = net.size q - (count s.table i + 1) + 1 by have := room i mem; omega, Nat.cast_succ]
    ring
  · have never : (unif Ω).pr (hit d i x) = 0 := Law.pr_eq_zero _ fun ω ⟨μ, o, level, _⟩ =>
      mem (before_injective (slot_point o.1 level).1 ▸ hB.round_mem o.2)
    refine (ex_tail_le (left_nonneg i) never.le _).trans_eq (congrArg (tail _) ?_)
    simp only [left, ite_eq_right mem, add_zero]

end State
end SixRounds.Birthday
