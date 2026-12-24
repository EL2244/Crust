import SixRounds.Birthday.Network

/-!
# Following a chain through a table

A table is a list of entries, oldest first. From a vertex one can `move` in a direction as long as the table is defined at
the next point. The `tip` is the vertex at which this stops, and the `reach` is the number of steps to it. The chain of a
vertex runs from one of its two tips to the other.
-/

noncomputable section
namespace SixRounds.Birthday.Network
open Classical

variable {r : ℕ} {K Tag W X : Type}

section Definitions
variable (net : Network r K Tag W X) (T : List (Entry r Tag W))

/-- The points at which the table is defined, oldest first. -/
def points : List (Point r Tag W) := (net.both T).map (·.1)

/-- The table's answer at a point. -/
def answer (z : Point r Tag W) : W := (((net.both T).find? fun e => e.1 = z).getD (z, z.2.2)).2

/-- When the answer at a point was fixed. -/
def time (z : Point r Tag W) : ℕ := (net.points T).idxOf z

/-- The chain of `σ` goes on in the direction `d`. -/
def Open (d : Bool) (σ : Vertex r K X) : Prop := 0 < ahead d σ ∧ net.point d σ ∈ net.points T

/-- The next vertex on the chain. -/
def move (d : Bool) (σ : Vertex r K X) : Vertex r K X := net.next d σ (net.answer T (net.point d σ))

/-- The last vertex on the chain. -/
def tip (d : Bool) : Vertex r K X → Vertex r K X := (fun σ => if net.Open T d σ then net.move T d σ else σ)^[r]

/-- The number of entries between a vertex and its tip. -/
def reach (d : Bool) (σ : Vertex r K X) : ℕ := ahead d σ - ahead d (net.tip T d σ)

/-- The vertex lies between two entries, of which the one in the direction `d` is the later: an ascent if `d` is `true`, and
a descent otherwise. -/
def Rising (d : Bool) (σ : Vertex r K X) : Prop :=
  net.Open T (!d) σ ∧ net.Open T d σ ∧ net.time T (net.point (!d) σ) < net.time T (net.point d σ)

end Definitions

variable {net : Network r K Tag W X} {T B : List (Entry r Tag W)} {d : Bool} {σ τ : Vertex r K X} {z z' : Point r Tag W}
  {y : W} {e : Entry r Tag W}

/-! ## Entries and answers -/

theorem mem_both : e ∈ net.both T ↔ e ∈ T ∨ net.flip e ∈ T := by
  simp only [both, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, rfl | rfl⟩
    exacts [.inl ha, .inr (by rwa [net.flip_flip])]
  · rintro (h | h)
    exacts [⟨_, h, .inl rfl⟩, ⟨_, h, .inr (net.flip_flip _).symm⟩]

theorem flip_mem_both (h : e ∈ net.both T) : net.flip e ∈ net.both T := by
  rw [mem_both, net.flip_flip]; exact (mem_both.1 h).symm

@[simp] theorem both_append : net.both (T ++ B) = net.both T ++ net.both B := List.flatMap_append
@[simp] theorem points_append : net.points (T ++ B) = net.points T ++ net.points B := by simp [points]
@[simp] theorem points_nil : net.points [] = [] := rfl
theorem points_singleton : net.points [e] = [e.1, (net.flip e).1] := rfl

theorem mem_points (h : e ∈ net.both T) : e.1 ∈ net.points T := List.mem_map_of_mem h

theorem answer_mem (h : z ∈ net.points T) : (z, net.answer T z) ∈ net.both T := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  unfold answer
  cases hf : (net.both T).find? fun e' => e'.1 = e.1 with
  | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
  | some a =>
    have : a.1 = e.1 := by simpa using List.find?_some hf
    exact this ▸ List.mem_of_find?_eq_some hf

theorem answer_append (h : z ∈ net.points T) : net.answer (T ++ B) z = net.answer T z := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  simp only [answer, both_append, List.find?_append]
  cases hf : (net.both T).find? fun e' => e'.1 = e.1 with
  | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
  | some a => rfl

theorem Valid.answer_eq (hT : net.Valid T) (h : (z, y) ∈ net.both T) : net.answer T z = y :=
  hT (answer_mem (mem_points h)) h

theorem Valid.left (hT : net.Valid (T ++ B)) : net.Valid T := fun _ _ _ h h' => hT (by simp; exact .inl h) (by simp [h'])

theorem Valid.answer_right (hT : net.Valid (T ++ B)) (h : z ∈ net.points B) : net.answer (T ++ B) z = net.answer B z :=
  hT.answer_eq (by simp [answer_mem h])

theorem Valid.append (hT : net.Valid T) (hB : net.Valid B) (h : ∀ z ∈ net.points B, z ∉ net.points T) :
    net.Valid (T ++ B) := by
  intro z y y' h₁ h₂
  rw [both_append, List.mem_append] at h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  exacts [hT h₁ h₂, (h z (mem_points h₂) (mem_points h₁)).elim, (h z (mem_points h₁) (mem_points h₂)).elim, hB h₁ h₂]

/-- The two readings of an entry are equal if they have the same sign. -/
theorem flip_eq_of_sign (h : net.sign (net.flip e).1.2.1 = net.sign e.1.2.1) : net.flip e = e :=
  net.width.elim (fun w => by simp [net.sign_flip w] at h) (net.flip_eq · e)

theorem valid_nil : net.Valid [] := by simp [Valid, both]

theorem valid_singleton (e : Entry r Tag W) : net.Valid [e] := by
  intro z y y' h₁ h₂
  have := flip_eq_of_sign (net := net) (e := e)
  simp only [both, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  grind

theorem time_append (h : z ∈ net.points T) : net.time (T ++ B) z = net.time T z := by
  simp [time, List.idxOf_append, h]

theorem time_lt_of_new (h : z ∈ net.points T) (h' : z' ∉ net.points T) : net.time (T ++ B) z < net.time (T ++ B) z' := by
  have := List.idxOf_lt_length_of_mem h
  simp only [time, points_append, List.idxOf_append, h, h', ite_true, ite_false]
  omega

/-! ## The size of a table -/

/-- The number of entries of a round. -/
def count (T : List (Entry r Tag W)) (i : Fin r) : ℕ := T.countP (·.1.1 = i)

theorem count_append (i : Fin r) : count (T ++ B) i = count T i + count B i := List.countP_append

theorem count_le_one (h : (B.map (·.1.1)).Nodup) (i : Fin r) : count B i ≤ 1 := by
  simpa [count, List.count, List.countP_map, Function.comp_def, beq_eq_decide] using List.nodup_iff_count.1 h i

theorem length_eq_sum_count (T : List (Entry r Tag W)) : T.length = ∑ i, count T i := by
  induction T with
  | nil => simp [count]
  | cons e T ih => simp [count, List.countP_cons, Finset.sum_add_distrib, ih]

theorem length_le_of_count_le {m : ℕ} (h : ∀ i, count T i ≤ m) : T.length ≤ r * m :=
  (length_eq_sum_count T).trans_le ((Finset.sum_le_sum fun i _ => h i).trans (by simp))

/-- A table is defined at few points of any one round and sign. -/
theorem exists_cover (net : Network r K Tag W X) (T : List (Entry r Tag W)) (z₀ : Point r Tag W) :
    ∃ S : Finset (Point r Tag W), S.card ≤ count T z₀.1 ∧
      ∀ z ∈ net.points T, z.1 = z₀.1 → (net.w = 1 → net.sign z.2.1 = net.sign z₀.2.1) → z ∈ S := by
  refine ⟨((T.filter (·.1.1 = z₀.1)).map fun e => if net.sign e.1.2.1 = net.sign z₀.2.1 then e.1 else (net.flip e).1).toFinset,
    (List.toFinset_card_le _).trans (by simp [count, List.countP_eq_length_filter]), fun z hz round sign => ?_⟩
  replace sign := net.width.elim sign fun w => by simp only [net.sign_eq w]
  rw [List.mem_toFinset, List.mem_map]
  rcases mem_both.1 (answer_mem hz) with h | h <;> refine ⟨_, List.mem_filter.2 ⟨h, by simpa [net.round_flip]⟩, ?_⟩
  · exact ite_eq_left sign
  · split_ifs with k
    exacts [by rw [flip_eq_of_sign (k.trans sign.symm)], by rw [net.flip_flip]]

/-! ## Moving -/

theorem Open.ahead_move (h : net.Open T d σ) : ahead d (net.move T d σ) + 1 = ahead d σ := net.ahead_next h.1 _

/-- The levels of a vertex and of the next one. -/
theorem levels_next (net : Network r K Tag W X) (h : 0 < ahead d σ) (y : W) :
    ahead d (net.next d σ y) + 1 = ahead d σ ∧ ahead (!d) (net.next d σ y) = ahead (!d) σ + 1 := by
  have := net.ahead_next h y
  have := ahead_not d σ
  have := ahead_not d (net.next d σ y)
  omega

theorem Open.levels (h : net.Open T d σ) :
    ahead d (net.move T d σ) + 1 = ahead d σ ∧ ahead (!d) (net.move T d σ) = ahead (!d) σ + 1 := net.levels_next h.1 _

theorem Open.levels' (h : net.Open T (!d) σ) :
    ahead (!d) (net.move T (!d) σ) + 1 = ahead (!d) σ ∧ ahead d (net.move T (!d) σ) = ahead d σ + 1 := by
  simpa using h.levels

theorem Open.round_eq (o : net.Open [(z, y)] d σ) : before d z.1 + ahead d σ = r := by
  have := net.round_point o.1
  obtain e | e : _ ∨ _ := by simpa [points_singleton] using o.2
  exacts [e ▸ this, by rwa [e, net.round_flip] at this]

theorem Open.back (h : net.Open T d σ) : net.Open T (!d) (net.move T d σ) := by
  refine ⟨by have := h.ahead_move; have := ahead_not d (net.move T d σ); have := ahead_le d σ; omega, ?_⟩
  rw [move, net.point_next h.1]
  exact mem_points (flip_mem_both (answer_mem h.2))

theorem Open.back' (h : net.Open T (!d) σ) : net.Open T d (net.move T (!d) σ) := by simpa using h.back

theorem Valid.move_move (hT : net.Valid T) (h : net.Open T d σ) : net.move T (!d) (net.move T d σ) = σ := by
  rw [move, move, net.point_next h.1, hT.answer_eq (flip_mem_both (answer_mem h.2)), net.next_next h.1]

theorem Valid.move_move' (hT : net.Valid T) (h : net.Open T (!d) σ) : net.move T d (net.move T (!d) σ) = σ := by
  simpa using hT.move_move h

theorem open_append : net.Open (T ++ B) d σ ↔ net.Open T d σ ∨ net.Open B d σ := by
  simp only [Open, points_append, List.mem_append, and_or_left]

theorem Open.append (h : net.Open T d σ) : net.Open (T ++ B) d σ := open_append.2 (.inl h)

theorem Open.move_append (h : net.Open T d σ) : net.move (T ++ B) d σ = net.move T d σ := by
  rw [move, answer_append h.2, move]

theorem Valid.move_right (hT : net.Valid (T ++ B)) (h : net.Open B d σ) : net.move (T ++ B) d σ = net.move B d σ := by
  rw [move, hT.answer_right h.2, move]

/-! ## Ascents and descents -/

theorem rising_or (h : net.Open T d σ) (h' : net.Open T (!d) σ) : net.Rising T d σ ∨ net.Rising T (!d) σ := by
  have : net.time T (net.point d σ) ≠ net.time T (net.point (!d) σ) := fun e => by
    have := (List.idxOf_inj h.2).1 e ▸ net.round_point h.1
    have := net.round_point h'.1
    have := before_not d (net.point (!d) σ).1
    have := ahead_not d σ
    omega
  simp only [Rising, Bool.not_not, h, h', true_and]
  omega

theorem Rising.append (h : net.Rising T d σ) : net.Rising (T ++ B) d σ :=
  ⟨h.1.append, h.2.1.append, by rw [time_append h.1.2, time_append h.2.1.2]; exact h.2.2⟩

/-- If the later entry is old, then so is the earlier one. -/
theorem Rising.of_append (h : net.Rising (T ++ B) d σ) (old : net.Open T d σ) : net.Rising T d σ := by
  have back : net.point (!d) σ ∈ net.points T := by
    by_contra new
    exact absurd h.2.2 (time_lt_of_new old.2 new).not_gt
  exact ⟨⟨h.1.1, back⟩, old, by simpa only [time_append back, time_append old.2] using h.2.2⟩

end SixRounds.Birthday.Network
