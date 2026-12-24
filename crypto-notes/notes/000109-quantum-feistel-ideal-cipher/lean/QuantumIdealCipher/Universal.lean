import QuantumIdealCipher.Universal.Close
import QuantumIdealCipher.Universal.Worlds
import QuantumIdealCipher.Universal.Sizes

/-! # One simulator for any number of queries

This is Section 14 of the paper. A simulator that is not told `q` cannot count the queries to the cipher, but it need
not: they add nothing to its table. So its table can grow with its own calls. The three steps from the real world to the
ideal world are those of the main theorem.

| File | What it shows |
|-|-|
| `Growing` | The circuits, one for each call. |
| `Sharing` | For the analysis, the first `q` of them can share one memory. |
| `Sizes` | How large that memory has to be. |
| `RankGuard` | A guard recognizes the states in which the table has been large enough so far. |
| `Close` | So the worlds with compressed oracles are close: `growing_close`. |
| `Measuring`, `Worlds` | These are close to the true worlds: `measuredReal_close`, `measuredIdeal_close`. | -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Compressed Growing
set_option synthInstance.maxSize 2048

/-! ## The three steps -/

namespace Growing
variable {net : Network} {q n : ℕ} {S : ℕ → Type} (c : Constants net.r) (blank : ∀ j, S j) (T : Circuits net c.p S)

/-- The memory that the first `q` circuits share. -/
abbrev memory (q : ℕ) := Storage.shared (storages net c.p blank q) (net.cells q) (c.size q)

/-- The circuits, placed in that memory. -/
abbrev answers (q : ℕ) := placed blank T (cells_le net q) (c.pool_le q)

theorem first_step (hq : 1 ≤ q) (R : net.Realization n) (D : R.Distinguisher) (few : D.queries ≤ q) :
    |R.measuredReal D - R.measuredCompressedReal (net.cells q) D| ≤ (8 : ℕ) * error (net.cells q) n ^ 2 := by
  have small : net.cells q ≤ 1 * net.cells q ^ 3 := by simpa using Nat.le_self_pow three_ne_zero _
  exact (R.measuredReal_close D (net.rounds_le_cells few)).trans
    (tableError_le_sq n le_rfl (hq.trans (net.le_cells q)) small)

variable {blank T} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {implemented : ∀ j, (Sim.simulator net (cells net j)).Implemented (blank j) (T j)}
  (within : ∀ j, (Sim.Compiled.mk (blank j) (T j) (implemented j)).Within c.a)
include within

theorem middle_step (feistel : net.d = 2) (hq : 1 ≤ q) {work : Workspace}
    (Ψ : (Setting.mk (memory c blank q) (c.size q) work).Map c.a) (R : net.Realization n) (D : R.Distinguisher)
    (few : D.queries ≤ q) :
    |R.measuredCompressedReal (net.cells q) D -
      R.measuredCompressedIdeal (c.size q) (answers c blank T q) ((memory c blank q).start n) D| ≤
      c.middle * error (net.cells q) n := by
  have sizes : (Setting.mk (memory c blank q) (c.size q) work).Sizes q c.a (6 * c.A + c.a + 2) :=
    { cells := net.capacity_le_cells hq
      cipherCells := c.cells_lt hq
      pool := Nat.le_of_add_left_le (c.height_le hq le_rfl)
      words := c.words_le hq (card_words (cells_le net q) (c.pool_le q) within) }
  exact Ψ.growing_close (H := fun j => c.p * j ^ 3) sizes feistel
    (fun j _ z => placed_cheap (cells_le net q) (c.pool_le q) within j (R.request z))
    (fun j hj z => placed_simulates _ _ within c.draws hj (R.request z)) (fun _ => c.height_le hq)
    (renamed D (R.rounds.registers.sumCongr R.cipher.registers)) few

theorem last_step (hq : 1 ≤ q) (R : net.Realization n) (D : R.Distinguisher) (few : D.queries ≤ q) :
    |R.measuredCompressedIdeal (c.size q) (answers c blank T q) ((memory c blank q).start n) D -
      R.measuredIdeal (answers c blank T q) ((memory c blank q).start n) D| ≤
      (8 * c.A ^ 3 : ℕ) * error (net.cells q) n ^ 2 := by
  have hs : 1 ≤ net.cells q := hq.trans (net.le_cells q)
  refine le_trans ?_ (tableError_le_sq (σ := net.cipherShape) n net.bounds.1 hs le_rfl)
  exact R.measuredIdeal_close D (memory c blank q).isState_start (fun j z => (placed_cheap _ _ within j z).queries)
    (Nat.mul_pos c.pos (Nat.pow_pos hs)) (c.queries_le few)

end Growing

/-! ## The theorem -/

/-- **Theorem 7.9**, for any circuits that implement the growing simulator of a Feistel network. -/
theorem growing_simulator_close (r : ℕ) : ∃ p C : ℕ, ∀ {net : Network} {S : ℕ → Type} [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] {blank : ∀ j, S j} {T : Circuits net p S}, net.r = r → net.d = 2 →
    (∀ j, (Sim.simulator net (cells net j)).Implemented (blank j) (T j)) →
    ∀ q, ∃ (s L : ℕ) (hs : ∀ j < q, cells net j ≤ s) (hL : ∀ j < q, pool p j ≤ L),
    ∀ {n} (R : net.Realization n) (D : R.Distinguisher), D.queries ≤ q →
      |R.measuredReal D -
        R.measuredIdeal (placed blank T hs hL) ((Storage.shared (storages net p blank q) s L).start n) D| ≤
        C * q ^ 4 / 2 ^ (n / 4 : ℝ) := by
  obtain ⟨a₁, map⟩ := exists_map r
  obtain ⟨a₂, within⟩ := Sim.Compiled.exists_within r
  obtain ⟨k, linear⟩ := Network.cells_le r
  obtain ⟨c, large⟩ : ∃ c : Constants r, a₁ + a₂ < c.a :=
    ⟨⟨a₁ + a₂ + 1, _, _, Nat.succ_pos _, le_rfl, le_rfl⟩, Nat.lt_succ_self _⟩
  refine ⟨c.p, (8 + c.middle + 8 * c.A ^ 3 + 1) * k ^ 4, ?_⟩
  rintro net S _ _ blank T rfl feistel implemented q
  refine ⟨_, _, cells_le net q, c.pool_le q, fun {n} R D few => ?_⟩
  have state := (memory c blank q).isState_start (n := n)
  rcases q.eq_zero_or_pos with rfl | hq
  · rw [R.measuredReal_of_no_queries (answer := answers c blank T 0) D state (by omega), sub_self]
    simp
  have within (j : ℕ) := within c.a (by omega) ⟨blank j, T j, implemented j⟩ rfl (Nat.mul_pos net.r.succ_pos j.succ_pos)
  obtain ⟨work, ⟨Ψ⟩⟩ := map c.a (by omega) (memory c blank q) rfl (hq.trans_le (net.le_cells q))
    (Nat.le_of_add_right_le (c.cells_lt hq).le)
  have first := Growing.first_step hq R D few
  have middle := Growing.middle_step c within feistel hq Ψ R D few
  have last := Growing.last_step c within hq R D few
  refine le_trans ?_ (mul_error_le (s := net.cells q) _ n (by simpa [Network.degree, feistel] using linear net q rfl))
  refine le_mul_of_le_one (R.abs_measuredReal_sub_le_one D state) (error_nonneg ..) ?_
  exact (abs_sub_le ..).trans (add_le_add ((abs_sub_le ..).trans (add_le_add first middle)) last)

end QuantumIdealCipher
