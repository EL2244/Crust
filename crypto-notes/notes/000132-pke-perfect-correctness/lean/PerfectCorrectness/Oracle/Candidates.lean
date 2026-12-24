import PerfectCorrectness.Oracle.Stages
import PerfectCorrectness.Oracle.Time
import Shared.Complexity.Machines.Universal

/-!
# Every machine is a candidate infinitely often

There are countably many oracle machines. We list them so that each appears, with each polynomial clock, at infinitely many
stages. An oracle that spoils them all hides no bit that a message determines.
-/

noncomputable section
namespace PerfectCorrectness.Separation
open Complexity Cryptography Filter

instance {α β : Type} [Coded α] [Coded β] : Countable {f : α → β // PolyTime f} := by
  have : Countable TuringMachine := Function.Surjective.countable (f := TuringMachine.ofString)
    fun M => let ⟨_, h⟩ := M.exists_description; ⟨_, h []⟩
  choose M _ computes using fun f : {f : α → β // PolyTime f} => f.2
  exact Function.Injective.countable (f := M) fun f g same =>
    Subtype.ext (funext fun a => encode_injective ((computes f a).unique (same ▸ computes g a)))

instance {α β : Type} [Coded α] [Coded β] : Countable {M : OracleAlgorithm α (List Bool) Bool β // M.IsPolyTime} := by
  refine Function.Injective.countable (f := fun M => ((⟨_, M.2.rounds⟩, ⟨_, M.2.query⟩, ⟨_, M.2.output⟩) :
    {f : α → ℕ // PolyTime f} × {f : α × List Bool → List Bool // PolyTime f} × {f : α × List Bool → β // PolyTime f})) ?_
  rintro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ same
  simpa [funext_iff] using same

/-- The coins of a candidate: a bit, and a string for each of two parties. -/
abbrev Tape (N : ℕ) : Type := F2 × Str N × Str N

/-- A machine that turns `n` and a tape of length `n ^ a` into a message and a bit. -/
abbrev Machine (a : ℕ) : Type := OracleAlgorithm (Σ n, Tape (n ^ a)) (List Bool) Bool (List Bool × F2)

/-- Whenever a machine computes a message and a bit, there are infinitely many `n` at which either the first `n ^ a` bits of
the message do not determine the bit, or a circuit of polynomial size always finds it. -/
def HidesNothing (O : Oracle) : Prop :=
  ∀ (a : ℕ) (f : (Σ n, Tape (n ^ a)) → List Bool × F2), PolyTimeWith O f → ∃ c, ∃ᶠ n in atTop,
    Function.FactorsThrough (fun r => (f ⟨n, r⟩).2) (fun r => firstBits (n ^ a) (f ⟨n, r⟩).1) →
      ∃ D, HasCircWith O.gates D (n ^ c) ∧ ∀ r, D (firstBits (n ^ a) (f ⟨n, r⟩).1) = (f ⟨n, r⟩).2

namespace Machine
variable {a : ℕ} (M : Machine a)

theorem hasQueries_answers (x) (k : ℕ) : HasQueries (M.answers · x k) k := by
  induction k with
  | zero => exact .const []
  | succ k ih => exact ih.bind fun l => (HasQueries.query (M.query x l)).map fun b => l ++ [b]

theorem answers_cut {x} {T k : ℕ} (short : ∀ l, l.length < k → (M.query x l).length ≤ T) (O : Oracle) :
    M.answers (cut T O) x k = M.answers O x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [OracleAlgorithm.answers, ih fun l h => short l (by omega), cut, ite_eq_left (short _ (by simp))]; rfl

theorem pow_le_clock {i k : ℕ} (m : ℕ) (le : i ≤ k) : (2 ^ (m / k)) ^ i ≤ 2 ^ m := by
  rw [← pow_mul]
  exact Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ le).trans (Nat.div_mul_le_self m k))

/-- The machine is stopped after `T = 2 ^ m` queries. It runs at a security parameter `n` for which `n ^ (a + c)` is about
`T`. -/
def candidate (c m : ℕ) : Candidate (2 ^ m) where
  Coins := Tape ((2 ^ (m / (a + c))) ^ a)
  length := (2 ^ (m / (a + c))) ^ a
  run r O := (M.output ⟨_, r⟩ (M.answers O ⟨_, r⟩ (min (M.rounds ⟨_, r⟩) (2 ^ m)))).map (firstBits _) id
  length_le := pow_le_clock m (Nat.le_add_right a c)
  few r := ((M.hasQueries_answers ⟨_, r⟩ _).map fun l => (M.output ⟨_, r⟩ l).map (firstBits _) id).mono (min_le_right ..)

/-- A polynomial-time machine does not notice a long enough clock. -/
theorem exists_clock (h : M.IsPolyTime) : ∃ c > 0, ∀ᶠ n in atTop, ∀ T ≥ n ^ c, ∀ O r,
    M.output ⟨n, r⟩ (M.answers (cut T O) ⟨n, r⟩ (min (M.rounds ⟨n, r⟩) T)) = M.run O ⟨n, r⟩ := by
  obtain ⟨d, short⟩ := h.short
  have tapes : Bounded enc fun n => Tape (n ^ a) := by ptime
  obtain ⟨c, pos, few, brief⟩ := ((eventually_gt_atTop 0).and ((eventually_forall_le_pow h.rounds.ptime.pbound tapes).and
    (eventually_forall_le_pow (k := fun x => ((enc x).size + 1) ^ d) ⟨d, fun _ => le_rfl⟩ tapes))).exists
  refine ⟨c, pos, ?_⟩
  filter_upwards [few, brief] with n few brief T long O r
  rw [min_eq_left ((few r).trans long), M.answers_cut fun l hl => ?_]
  · rfl
  have coded := short _ l hl
  simp only [codeLength_eq] at coded
  exact (length_lt_size_enc _).le.trans (coded.trans ((brief r).trans long))

end Machine

/-- The attack on a candidate has polynomial size in its security parameter. The exponent is just what the crude bounds on
queries and hints multiply out to. -/
theorem attack_size_le {m k : ℕ} (pos : 0 < k) (le : k ≤ m) : (96 * hintLevel m) ^ 3 ≤ (2 ^ (m / k)) ^ (k * 4662) := by
  have : k ≤ m / k * k := Nat.le_mul_of_pos_left _ (Nat.div_pos le pos)
  have := Nat.lt_div_mul_add (a := m) pos
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 96 ≤ 2 ^ 7)) 3).trans ?_
  rw [hintLevel, budget, ← pow_mul, ← pow_add, ← pow_mul, ← pow_mul, ← mul_assoc (m / k)]
  exact Nat.pow_le_pow_right two_pos (by omega)

/-- For any gaps, a few changes to a good base oracle give one that hides nothing. -/
theorem Gaps.exists_hidesNothing (G : Gaps) : ∃ B O, IsBase G B ∧ G.Reprogrammed B O ∧ HidesNothing O := by
  obtain ⟨list, complete⟩ := exists_surjective_nat (Option (Σ a, {M : Machine a // M.IsPolyTime} × ℕ))
  let idle (T : ℕ) : Candidate T := ⟨Empty, 0, Empty.elim, T.zero_le, Empty.rec⟩
  obtain ⟨B, O, base, reprogrammed, spoiled⟩ := G.exists_spoiling_oracle fun j =>
    (list j.unpair.1).elim (idle _) fun p => p.2.1.1.candidate p.2.2 (G.start j)
  refine ⟨B, O, base, reprogrammed, ?_⟩
  rintro a _ ⟨M, poly, rfl, -⟩
  obtain ⟨c, pos, unnoticed⟩ := Machine.exists_clock M poly
  obtain ⟨n₁, unnoticed⟩ := eventually_atTop.1 unnoticed
  obtain ⟨i, listed⟩ := complete (some ⟨a, ⟨M, poly⟩, c⟩)
  refine ⟨(a + c) * 4662, frequently_atTop.2 fun n₀ => ?_⟩
  -- Take a late stage that belongs to this machine.
  have late := (i.right_le_pair ((n₀ + n₁ + 1) * (a + c))).trans (G.le_start _)
  have spoiled := spoiled (i.pair ((n₀ + n₁ + 1) * (a + c)))
  simp only [Nat.unpair_pair, listed, Option.elim_some] at spoiled
  generalize G.start _ = m at late spoiled
  have large : n₀ + n₁ + 1 ≤ 2 ^ (m / (a + c)) := ((Nat.le_div_iff_mul_le (by omega)).2 late).trans Nat.lt_two_pow_self.le
  have runs := unnoticed (2 ^ (m / (a + c))) (by omega) _ (Machine.pow_le_clock m (Nat.le_add_left c a)) O
  simp only [Candidate.IsSpoiled, Candidate.Binds, Machine.candidate, runs] at spoiled
  refine ⟨2 ^ (m / (a + c)), by omega, fun binds => (spoiled binds).imp fun D h => ⟨h.1.mono ?_, h.2⟩⟩
  exact attack_size_le (by omega) ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans late)

end PerfectCorrectness.Separation
