import SmallMemory.Protocol

/-!
# Orders of the vertices

The conversation is a sequence of *jobs* of `2 N` rounds each, enough for one table. A vertex has two jobs. In the first Alice gets
ready for it: she chooses her row of a leaf, or sends the offsets of a higher vertex. In the second Bob sends its table. A last
round, after all the jobs, is for the root.

What a party remembers about a vertex goes into one of a few *slots* for its level. The order must not reuse a slot while it is
needed, and `Order.stored` shows that the parties then read what they wrote.
-/

noncomputable section
namespace SmallMemory.Parties
variable {n h : ℕ}

/-- The two jobs of a vertex. -/
inductive Task
  | ready
  | table
  deriving DecidableEq

/-- The tasks of all levels, numbered from the bottom up. -/
def Task.phase : Task → (level : ℕ) → ℕ
  | .ready, t => 2 * t
  | .table, t => 2 * t + 1

def Task.ofPhase (y : ℕ) : Task := if y % 2 = 0 then .ready else .table

@[simp] theorem Task.ofPhase_phase (κ : Task) (t : ℕ) : ofPhase (κ.phase t) = κ := by cases κ <;> simp [phase, ofPhase]

@[simp] theorem Task.phase_div (κ : Task) (t : ℕ) : κ.phase t / 2 = t := by cases κ <;> simp only [phase] <;> omega

@[simp] theorem Task.phase_ofPhase (y : ℕ) : (ofPhase y).phase (y / 2) = y := by
  unfold ofPhase
  split_ifs <;> simp only [phase] <;> omega

theorem Task.phase_lt (κ : Task) {t : ℕ} (le : t ≤ h) : κ.phase t < 2 * h + 2 := by have := κ.phase_div t; omega

def IsVertex (n h t v : ℕ) : Prop := t ≤ h ∧ v < width n h t

theorem IsVertex.child {t v : ℕ} (hv : IsVertex n h (t + 1) v) (ℓ : Fin 4) : IsVertex n h t (4 * v + ℓ) :=
  ⟨Nat.le_of_succ_le hv.1, child_lt_width hv.1 hv.2 ℓ⟩

theorem IsVertex.parent {t v : ℕ} (hv : IsVertex n h t v) (lt : t < h) : IsVertex n h (t + 1) (v / 4) :=
  ⟨lt, by have := width_eq (n := n) lt ▸ hv.2; omega⟩

/-- What the parties have to know about the order. -/
structure Timetable where
  /-- The number of jobs. -/
  length : ℕ
  /-- The task of each job, if it has one, and the vertex that it is for. -/
  task : ℕ → Option Task
  level : ℕ → ℕ
  vertex : ℕ → ℕ
  aliceSpeaks : ℕ → Bool
  /-- The slots of a level are `0, …, lastSlot`, and its vertices use them in rotation. -/
  lastSlot : ℕ

/-- A timetable that processes each vertex after its children. -/
structure Order (n h : ℕ) extends Timetable where
  /-- The job in which a task is done for a vertex. -/
  time : Task → (t v : ℕ) → ℕ
  time_lt {κ t v} : IsVertex n h t v → time κ t v < length
  at_time {κ t v} : IsVertex n h t v → task (time κ t v) = some κ ∧ level (time κ t v) = t ∧ vertex (time κ t v) = v
  eq_time {p κ} : p < length → task p = some κ → ∃ t v, IsVertex n h t v ∧ p = time κ t v
  ready_first {t v} : IsVertex n h t v → time .ready t v < time .table t v
  child_first {t v} : IsVertex n h t v → t < h → time .table t v < time .ready (t + 1) (v / 4)
  /-- A slot is used again only when the table of the parent has been sent. -/
  reuse {t u v} : IsVertex n h t v → u + lastSlot < v → t < h ∧ time .table (t + 1) (u / 4) < time .ready t v
  bob_speaks {t v} : IsVertex n h t v → aliceSpeaks (time .table t v) = false
  alice_speaks {t v} : IsVertex n h (t + 1) v → aliceSpeaks (time .ready (t + 1) v) = true
  alice_last : aliceSpeaks length = true

/-! ## Rounds -/

theorem block_div {K p i : ℕ} (hi : i < K) : (K * p + i) / K = p := by
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, add_zero]

theorem block_lt {K p q i j : ℕ} (lt : p < q) (hi : i < K) : K * p + i < K * q + j := by
  have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at this
  omega

/-- The job to which a round belongs. -/
def job (n r : ℕ) : ℕ := r / 2 ^ (n + 1)

/-- The position of a round within its job. -/
def position (n r : ℕ) : ℕ := r % 2 ^ (n + 1)

/-- The round at position `i` of job `p`. -/
def round (n p i : ℕ) : ℕ := 2 ^ (n + 1) * p + i

theorem job_round {p i : ℕ} (hi : i < 2 ^ (n + 1)) : job n (round n p i) = p := block_div hi

theorem position_round {p i : ℕ} (hi : i < 2 ^ (n + 1)) : position n (round n p i) = i := by
  rw [position, round, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem round_job (r : ℕ) : round n (job n r) (position n r) = r := Nat.div_add_mod _ _

theorem job_mono {r r' : ℕ} (le : r ≤ r') : job n r ≤ job n r' := Nat.div_le_div_right le

/-- `p` is one of the jobs, and its task is `κ`. -/
def Timetable.Does (O : Timetable) (κ : Task) (p : ℕ) : Prop := p < O.length ∧ O.task p = some κ

instance (O : Timetable) (κ : Task) (p : ℕ) : Decidable (O.Does κ p) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## Slots -/

/-- One value for each slot of each level. -/
abbrev Slots (h lastSlot : ℕ) (β : Type) := Fin (h + 1) × Fin (lastSlot + 1) → β

/-- The slot of a vertex. -/
def slot {h lastSlot : ℕ} (t v : ℕ) : Fin (h + 1) × Fin (lastSlot + 1) := (Fin.ofNat _ t, Fin.ofNat _ v)

namespace Order
variable (O : Order n h) {κ : Task} {t v : ℕ}

theorem does_time (hv : IsVertex n h t v) : O.Does κ (O.time κ t v) := ⟨O.time_lt hv, (O.at_time hv).1⟩

theorem ready_le_time (κ : Task) (hv : IsVertex n h t v) : O.time .ready t v ≤ O.time κ t v := by
  cases κ
  exacts [le_rfl, (O.ready_first hv).le]

theorem time_le_table (κ : Task) (hv : IsVertex n h t v) : O.time κ t v ≤ O.time .table t v := by
  cases κ
  exacts [(O.ready_first hv).le, le_rfl]

/-- In job `p`, the vertex is still needed: it is a top vertex, or its parent is not finished. -/
def Needed (t v p : ℕ) : Prop := t < h → p ≤ O.time .table (t + 1) (v / 4)

theorem needed_time (κ : Task) (hv : IsVertex n h t v) : O.Needed t v (O.time κ t v) := fun lt =>
  (O.time_le_table κ hv).trans ((O.child_first hv lt).trans (O.ready_first (hv.parent lt))).le

/-- While a vertex is needed, no other vertex writes to its slot. -/
theorem eq_time_of_slot_eq {p : ℕ} (hv : IsVertex n h t v) (does : O.Does κ p) (later : O.time κ t v ≤ p) (needed : O.Needed t v p)
    (same : (slot t v : Fin (h + 1) × Fin (O.lastSlot + 1)) = slot (O.level p) (O.vertex p)) : p = O.time κ t v := by
  obtain ⟨t', u, hu, rfl⟩ := O.eq_time does.1 does.2
  simp only [O.at_time hu, slot, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv.1),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hu.1)] at same
  obtain ⟨rfl, same⟩ := same
  have apart {a b : ℕ} (same : b % (O.lastSlot + 1) = a % (O.lastSlot + 1)) (lt : a < b) : a + O.lastSlot < b := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same))
    omega
  rcases lt_trichotomy u v with lt | rfl | lt
  · obtain ⟨below, done⟩ := O.reuse hv (apart same lt)
    linarith [O.needed_time κ hu below, O.ready_le_time κ hv]
  · rfl
  · obtain ⟨below, done⟩ := O.reuse hu (apart same.symm lt)
    linarith [needed below, O.ready_le_time κ hu]

/-- **A party reads what it wrote.** Suppose that in each job with the task `κ` it writes a value to the slot of the job's
vertex, at a position of its choice. Then the value stays there as long as the vertex is needed. -/
theorem stored {β : Type} (s : ℕ → Slots h O.lastSlot β) (chosen : ℕ → ℕ) (value : ℕ → β)
    (step : ∀ r, s (r + 1) = if O.Does κ (job n r) ∧ position n r = chosen r
      then Function.update (s r) (slot (O.level (job n r)) (O.vertex (job n r))) (value r) else s r)
    (hv : IsVertex n h t v) {i : ℕ} (hi : i < 2 ^ (n + 1)) (chooses : ∀ r, job n r = O.time κ t v → chosen r = i)
    {r : ℕ} (later : O.time κ t v < job n r) (needed : O.Needed t v (job n r)) :
    s r (slot t v) = value (round n (O.time κ t v) i) := by
  have after : round n (O.time κ t v) i < r := lt_of_not_ge fun le => ((job_mono le).trans_eq (job_round hi)).not_gt later
  clear later
  induction r, after using Nat.le_induction with
  | base => simp [step, job_round hi, position_round hi, chooses _ (job_round hi), O.does_time hv, O.at_time hv]
  | succ r after ih =>
    have needed : O.Needed t v (job n r) := fun lt => (job_mono r.le_succ).trans (needed lt)
    rw [step, ← ih needed]
    split_ifs with writes
    · refine Function.update_of_ne (fun same => ?_) _ _
      have now := O.eq_time_of_slot_eq hv writes.1 ((job_round hi).ge.trans (job_mono (by omega))) needed same
      have := round_job (n := n) r
      rw [writes.2, chooses r now, now] at this
      omega
    · rfl

end Order
end SmallMemory.Parties
