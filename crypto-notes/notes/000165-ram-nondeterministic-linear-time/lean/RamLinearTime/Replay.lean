import RamLinearTime.Background.Growth
import RamLinearTime.Certificate
import RamLinearTime.Replay.Correctness
import RamLinearTime.Replay.Format
import Shared.Complexity.WordRAM.Fast.Machine

/-!
# Recovering any step from a short certificate

This is the half of the speedup that concerns honest certificates (Sections 5.4, 6.1 and 6.2). A good plan (`exists_plan`) is filled
with the records of the computation and written out as a string of words (`exists_certificate`). One program, which depends only on
the machine, reads from that string how to replay the block of any step, and does so (`Reader.exists_program`).
-/

namespace RamLinearTime

open Complexity.WordRAM Replay

/-- A plan whose whole certificate, and each of whose replays, is within a given `m = Ω(t / log* t)`. We pack `ℓ ≈ log* t` tags to a
word. Planning for a constant multiple of `t` steps takes care of small `t`. -/
theorem Replay.exists_short_plan : ∃ C : ℕ, ∀ {M : Automaton} {N t m : ℕ}, M.Below N → 2 ≤ t → C * t ≤ m * logStar t →
    ∃ (P : Computation M) (ℓ : ℕ), P.base = N ∧ 0 < ℓ ∧ t < P.steps ∧ P.steps + P.names ^ ℓ ≤ C * t ∧
      P.certificateLength ℓ ≤ m ∧ ∀ q < P.blocks, P.work q ≤ m := by
  obtain ⟨C, t₀, plan⟩ := exists_plan
  obtain ⟨t₁, six⟩ := Filter.eventually_atTop.1 (eventually_le_logStar 6)
  refine ⟨(C + 36) * (t₀ + t₁ + 1), fun {M N t m} below two large => ?_⟩
  have longer : t ≤ (t₀ + t₁ + 1) * t := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have long : t₀ + t₁ + 1 ≤ (t₀ + t₁ + 1) * t := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at large ⊢
  generalize (t₀ + t₁ + 1) * t = u at *
  have fits {X : ℕ} (h : X * logStar u ≤ (C + 36) * u) : X ≤ m :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X (logStar_mono longer)).trans (h.trans large)) (logStar_pos two)
  obtain ⟨P, ⟨covers, steps⟩, names, size, work⟩ := plan M.cell u (by omega)
  refine ⟨⟨P, N, below⟩, logStar u, rfl, logStar_pos (by omega), longer.trans_lt covers, (Nat.add_le_add steps names).trans (by grind),
    fits ?_, fun q lt => fits ((work q lt).trans (by grind))⟩
  have header : 2 * P.names ^ 3 * logStar u ≤ 5 * u :=
    have pos : 0 < P.names := (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt covers)).trans_le P.blocks_le
    (two_mul_le_add_sq ..).trans (by linarith [Nat.pow_le_pow_right pos (six u (by omega)), logStar_sq_le (t := u) (by omega)])
  have tags := Nat.div_mul_le_self (P.blocks * P.blockLength) (logStar u)
  dsimp only [Computation.certificateLength, Computation.steps]
  linarith [logStar_le_self u, logStar_sq_le (t := u) (by omega)]

/-- The input of the replayer is the number of a step, a certificate `y`, and the list `z` that defines the machine. -/
def Replay.reader {A : List ℕ → Automaton} (uniform : Uniform A) : Reader where
  script x := .read (A (dropPart (x.drop 1))) (part 0 (x.drop 1)) (x.getD 0 0)
  atHand :=
    have := input_atHand
    Script.read_atHand (uniform (by unfold dropPart; const_time)) (part_atHand 0 (by const_time)) (by const_time)

/-- **A computation can be compressed so that any one step is quickly recovered.** For a computation of `t` steps there is a string `y`
of `m = O(t / log* t)` words from which one fixed program finds, in `O(m)` steps, the state before step `i` and the value that this
step finds in its cell. The number `N` bounds everything, and words have `O(log N)` bits. -/
theorem exists_replayer {A : List ℕ → Automaton} (uniform : Uniform A) : ∃ (replayer : Program) (C : ℕ),
    ∀ (z : List ℕ) (t m N : ℕ), 2 ≤ t → C * t ≤ m * logStar t → scale z + t + m ≤ N → (A z).Below N →
      ∃ y ∈ strings (N ^ C) m, ∀ w, N ^ C ≤ 2 ^ w → ∀ i ≤ t,
        replayer.Outputs w (i :: join y z) [] [(A z).state i + N * (A z).found i] (C * m) := by
  obtain ⟨C, plan⟩ := exists_short_plan
  obtain ⟨replayer, K, replays⟩ := (reader uniform).exists_program
  refine ⟨replayer, (C + 6) * (K + 1), fun z t m N two large bound below => ?_⟩
  obtain ⟨P, ℓ, base, pos, covers, small, short, fast⟩ := plan below two ((Nat.mul_le_mul_right t (by grind)).trans large)
  -- All numbers are less than `V`.
  obtain ⟨V, roomy, poly⟩ : ∃ V, 2 * (N * N) + C * t + m < V ∧ 2 * V ≤ N ^ (C + 6) := by
    have := Nat.le_mul_self N
    refine ⟨(C + 3) * (N * N), by linarith [Nat.mul_le_mul_left C (show t ≤ N * N by omega), (scale z).zero_le], ?_⟩
    have : C + 3 ≤ N ^ (C + 3) := (Nat.lt_pow_self (by omega)).le
    exact (Nat.mul_le_mul (show 2 ≤ N by omega) (Nat.mul_le_mul_right _ this)).trans_eq (by ring)
  have power {k : ℕ} (le : k ≤ K + 1) : (2 * V) ^ k ≤ N ^ ((C + 6) * (K + 1)) :=
    (Nat.pow_le_pow_right (by omega) le).trans ((Nat.pow_le_pow_left poly _).trans_eq (pow_mul ..).symm)
  obtain ⟨y, ⟨length, entries⟩, honest⟩ := P.exists_certificate (V := V) pos (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt covers)) short
    (by rw [base]; omega)
  refine ⟨y, ⟨length, fun a mem => (entries a mem).trans_le (by have := power K.succ_pos; grind)⟩, fun w words i le => ?_⟩
  have within : i < P.steps := le.trans_lt covers
  have := Nat.le_mul_self N
  rw [← base]
  refine (replays P (i := i) (V := V) (by simpa [reader] using honest i within) rfl within ?length ?entries ?numbers
    ((power K.le_succ).trans words)).mono ?time
  case length => have := length_le_scale z; simp [join]; omega
  case entries => have := @le_scale z; grind only [join, List.mem_cons, List.mem_append]
  case numbers => have := Nat.le_self_pow pos.ne' P.names; rw [base]; omega
  case time =>
    have : P.work (i / P.blockLength) ≤ m := fast _ ((P.lt_block_iff within).2 within)
    have : P.names ^ 2 ≤ P.names ^ 3 := Nat.pow_le_pow_right (Nat.zero_lt_of_lt (P.tag_lt 0)) (by omega)
    have : P.names ^ 3 < m := by grind only [Computation.certificateLength, Nat.zero_le (P.steps / ℓ)]
    exact (Nat.mul_le_mul_left K (show _ ≤ 4 * m by omega)).trans (mul_assoc K 4 m ▸ Nat.mul_le_mul_right m (by clear * -; grind))

end RamLinearTime
