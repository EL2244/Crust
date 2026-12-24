import SmallMemory.Parties.Players

/-!
# Alice and Bob follow the construction

By induction on the level: if Alice holds the right names and tokens of the children (`Holds`), then she sends the right
offsets and waits for the right row (`Prepared`), so Bob sends the right table (`table_sent`), and she holds the right name and
token of the parent.
-/

noncomputable section
namespace SmallMemory.Parties
open Complexity Cryptography
variable {n h : ℕ}

@[simp] theorem bin_zero (k : ℕ) : bin k 0 = 0 := by ext; simp [bin, binDigit]

theorem val_lt_two_pow {t : ℕ} (ht : t ≤ h + 1) (a : ZMod (size n h t)) : a.val < 2 ^ (n + 1) := a.val_lt.trans_le (size_le ht)

/-- A name survives being written in `n + 1` bits. -/
theorem cast_num_bin {t : ℕ} (ht : t ≤ h + 1) (a : ZMod (size n h t)) : (num (bin (n + 1) a.val) : ZMod (size n h t)) = a := by
  simp [num_bin (val_lt_two_pow ht a)]

/-- The round in which Alice chooses her row of a leaf. -/
def Order.choosing (O : Order n h) (v : Fin (width n h 0)) : Fin (round n O.length 1) :=
  ⟨round n (O.time .ready 0 v) 0, Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (O.time_lt ⟨h.zero_le, v.2⟩).le)⟩

/-- One run of the dialogue. -/
structure Run (O : Order n h) where
  hash : Hash n
  coins : (dialogue n h O.toTimetable).Coins

namespace Run
variable {O : Order n h} (R : Run O) {t v r : ℕ}

def seed : Word n := (R.coins ⟨0, Nat.succ_pos _⟩).2

def choices : Choices n h := fun v => num (R.coins (O.choosing v)).1

def secrets : Secrets n h := .ofSeed R.hash R.seed

def hers (r : ℕ) : AliceMemory n h O.lastSlot := ((dialogue n h O.toTimetable).state R.hash R.coins r).1

def his (r : ℕ) : BobMemory n h O.lastSlot := ((dialogue n h O.toTimetable).state R.hash R.coins r).2

def word (r : ℕ) : Message n := (dialogue n h O.toTimetable).speak R.hash r (R.hers r, R.his r)

theorem his_seed (pos : 0 < r) : (R.his r).1 = R.seed := by
  induction r, pos using Nat.le_induction with
  | base => rfl
  | succ r pos ih => exact (ite_eq_right (by omega)).trans ih

/-- The content of Alice's row of a vertex. -/
def content (t v : ℕ) : Output n := R.secrets.content t v (aliceRow R.secrets R.choices t v)

/-- From the end of its table until it is no longer needed, Alice holds the content of her row of the vertex. -/
def Holds (t v : ℕ) : Prop :=
  ∀ r, O.time .table t v < job n r → O.Needed t v (job n r) → (R.hers r).2 (slot t v) = R.content t v

/-- Alice sends the right offsets for the vertex, and waits for her row with the tokens that it needs. -/
structure Prepared (t v : ℕ) : Prop where
  sends (r : ℕ) : job n r = O.time .ready t v → (R.word r).2.1 = fun ℓ => bin _ (offsets R.hash R.secrets R.choices t v ℓ).val
  waits (r : ℕ) : job n r = O.time .table t v → (R.hers r).row t v = (aliceRow R.secrets R.choices t v).val
  tokens (r : ℕ) : job n r = O.time .table t v →
    rowInput t v (aliceRow R.secrets R.choices t v).val ((R.hers r).tokens t v) =
      R.secrets.validInput t v (offsets R.hash R.secrets R.choices t v) (aliceRow R.secrets R.choices t v)

theorem prepared_leaf (hv : IsVertex n h 0 v) : R.Prepared 0 v where
  sends r now := by
    by_cases speaker : O.aliceSpeaks (O.time .ready 0 v) <;>
      simp [word, Dialogue.speak, now, speaker, O.at_time hv, offsets, Pi.zero_def]
  waits r now := by
    have chosen := O.stored (κ := .ready) (fun r => (R.hers r).1) (fun _ => 0) _ (fun _ => rfl) hv (Nat.two_pow_pos _)
      (fun _ _ => rfl) (now ▸ O.ready_first hv) (now ▸ O.needed_time .table hv)
    rw [dite_eq_left (show round n (O.time .ready 0 v) 0 < _ from (O.choosing ⟨v, hv.2⟩).2)] at chosen
    rw [AliceMemory.row, ite_eq_left rfl, chosen, aliceRow, dite_eq_left hv.2, choices, ZMod.val_natCast, size_zero,
      Nat.mod_eq_of_lt (num_lt _)]
    rfl
  tokens _ _ := rfl

theorem prepared_parent (hv : IsVertex n h (t + 1) v) (children : ∀ ℓ : Fin 4, R.Holds t (4 * v + ℓ)) : R.Prepared (t + 1) v := by
  have ht : t ≤ h := Nat.le_of_succ_le hv.1
  have child {κ r} (now : job n r = O.time κ (t + 1) v) (ℓ : Fin 4) : (R.hers r).child (t + 1) v ℓ = R.content t (4 * v + ℓ) := by
    have parent : (4 * v + ℓ) / 4 = v := by omega
    have first := O.child_first (hv.child ℓ) hv.1
    rw [parent] at first
    exact children ℓ r (now ▸ first.trans_le (O.ready_le_time κ hv)) fun _ => by rw [parent, now]; exact O.time_le_table κ hv
  have first {κ r} (now : job n r = O.time κ (t + 1) v) : (R.hers r).child (t + 1) v 0 = R.content t (4 * v) := child now 0
  refine ⟨fun r now => funext fun ℓ => ?_, fun r now => ?_, fun r now => ?_⟩
  · simp [word, Dialogue.speak, now, O.alice_speaks hv, O.does_time hv, O.at_time hv, AliceMemory.offsets, child now, first now,
      content, Secrets.content, cast_num_bin (Nat.succ_le_succ ht), offsets_succ _ _ _ ht, aliceName]
  · rw [AliceMemory.row, ite_eq_right t.succ_ne_zero, first now]
    exact num_bin (val_lt_two_pow (Nat.succ_le_succ ht) _)
  · simp only [AliceMemory.tokens, ite_eq_right t.succ_ne_zero, child now, Secrets.validInput, offsets_succ _ _ _ ht, aliceRow,
      aliceName, add_sub_cancel, content, Secrets.content]

variable {R} in
theorem Prepared.table_sent (prepared : R.Prepared t v) (hv : IsVertex n h t v) (now : job n r = O.time .table t v) :
    (R.word r).1 = if position n r < size n h t
      then R.secrets.table R.hash t v (offsets R.hash R.secrets R.choices t v) (position n r) else 0 := by
  have later : O.time .ready t v < job n r := now ▸ O.ready_first hv
  have received := O.stored (κ := .ready) (fun r => (R.his r).2.1) (fun _ => 0) (fun r => (R.word r).2.1) (fun _ => rfl) hv
    (Nat.two_pow_pos _) (fun _ _ => rfl) later (now ▸ O.needed_time .table hv)
  rw [prepared.sends _ (job_round (Nat.two_pow_pos _))] at received
  have seed := R.his_seed (r := r) (Nat.pos_of_ne_zero fun zero => by simp [zero, job] at later)
  have does := O.does_time (κ := .table) hv
  have speaker := O.bob_speaks hv
  obtain ⟨-, level, vertex⟩ := O.at_time (κ := .table) hv
  rw [← now] at does speaker level vertex
  subst level vertex
  simp [word, Dialogue.speak, speaker, does, does.1, seed, received, cast_num_bin (Nat.le_succ_of_le hv.1), secrets]

variable {R} in
theorem Prepared.holds (prepared : R.Prepared t v) (hv : IsVertex n h t v) : R.Holds t v := fun r later needed => by
  have fits := val_lt_two_pow (Nat.le_succ_of_le hv.1) (aliceRow R.secrets R.choices t v)
  have now := job_round (p := O.time .table t v) fits
  rw [O.stored (κ := .table) (fun r => (R.hers r).2) (fun r => (R.hers r).row (O.level (job n r)) (O.vertex (job n r)))
    (fun r => (R.word r).1 - (alice n h O.toTimetable).think R.hash r (R.hers r)) (fun _ => rfl) hv fits
    (fun r now => by simp only [now, O.at_time hv, prepared.waits r now]) later needed]
  simp [prepared.table_sent hv now, now, position_round fits, ZMod.val_lt, O.time_lt hv, O.at_time hv, prepared.tokens _ now,
    Secrets.table, content]

theorem prepared (hv : IsVertex n h t v) : R.Prepared t v := by
  induction t generalizing v with
  | zero => exact R.prepared_leaf hv
  | succ t ih => exact R.prepared_parent hv fun ℓ => (ih (hv.child ℓ)).holds (hv.child ℓ)

/-- When the jobs are over, Alice holds a name and a token from the top of each tree. -/
theorem holds_top (done : job n r = O.length) (v : Fin n) : (R.hers r).2 (slot h v) = R.content h v :=
  have hv : IsVertex n h h v := ⟨le_rfl, by simp⟩
  (R.prepared hv).holds hv r (done ▸ O.time_lt hv) fun lt => (lt_irrefl h lt).elim

end Run
end SmallMemory.Parties
