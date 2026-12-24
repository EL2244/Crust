import QuantumIdealCipher.Square.AllQueries
import QuantumIdealCipher.Square.Counting
import QuantumIdealCipher.Square.Growth
import QuantumIdealCipher.Square.SimulatorCircuit
import QuantumIdealCipher.Worlds.Realizations
import QuantumIdealCipher.Worlds.Sizes

/-! # The two worlds with compressed oracles are close

This is the middle step of Section 13 of the paper. The real world, the ideal world and the map `Ψ` between them are
test circuits on one memory. On formal variables, converting and then answering is the same as answering and then
converting. By the theorem on symbolic execution, this square commutes on quantum states up to an error of the order
`√(s³ s²) / N^(1/4)`, and the errors add up over the queries.

A *universe* is a choice of generic round functions on formal sums. A *guard* is a test circuit that checks the memory,
and a *sketch* is a symbolic state in which the fresh words have no names.

| Files | What they show |
|-|-|
| `Memory`, `Storage`, `Setting` | The registers, and what the proof asks of a simulator. |
| `Map`, `Draining`, `SimulatorCircuit` | The circuits for `Ψ` and for our simulator. |
| `Around`, `Answering`, `Growth` | In every universe the square closes: `Converts.around`. |
| `Check`, `Recognizing`, `Accepted` | A guard recognizes the memories of the real world. |
| `Entering`, `Transfer` | Every accepted symbolic state lies in a universe: `Recognizes.commutes`. |
| `OneCall`, `Requests`, `OneQuery` | So one query has a small error: `connects_round`, `connects_cipher`. |
| `Starting`, `Embedding`, `Symmetric` | The worlds start alike, and the real one has the right symmetries. |
| `AllQueries`, `Counting` | The errors add up: `experiments_close`. |
| `Tables`, `Pools`, `Views`, `Describing` | Small facts about registers and sketches. | -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Joint Setting
set_option synthInstance.maxSize 2048
variable {net : Network} {n q a b : ℕ}

/-- The leaks have one more factor `√q` than the errors, but one less factor `√s`. -/
theorem errors_add_le {c q' s : ℕ} (few : q' ≤ q) (hq : 1 ≤ q) (hs : q < s) :
    (q' + 1) * (184 * c * √((s : ℝ) ^ 5) / 2 ^ (n / 4 : ℝ) +
      2 * √(q' + 1) * (184 * c * √((s : ℝ) ^ 4) / 2 ^ (n / 4 : ℝ))) ≤ (1104 * c : ℕ) * squareError q s n := by
  have queries : (q' + 1 : ℝ) ≤ 2 * q := by exact_mod_cast (by omega : q' + 1 ≤ 2 * q)
  have cells : (q' + 1 : ℝ) ≤ s := by exact_mod_cast (by omega : q' + 1 ≤ s)
  have leaks : √(q' + 1) * √((s : ℝ) ^ 4) ≤ √((s : ℝ) ^ 5) := by
    rw [← Real.sqrt_mul (by positivity), pow_succ' _ 4]
    gcongr
  calc _ = (q' + 1) * (184 * c * (√((s : ℝ) ^ 5) + 2 * (√(q' + 1) * √((s : ℝ) ^ 4)))) / 2 ^ (n / 4 : ℝ) := by ring
    _ ≤ 2 * q * (184 * c * (√((s : ℝ) ^ 5) + 2 * √((s : ℝ) ^ 5))) / 2 ^ (n / 4 : ℝ) := by gcongr
    _ = _ := by
        rw [squareError]
        push_cast
        ring

/-- **The middle step**, for any simulator that follows the rule at the stated costs. -/
theorem Setting.Map.worlds_close {S : Setting net} (Ψ : S.Map a) (sizes : S.Sizes q a b) (hq : 1 ≤ q)
    {answer : net.roundShape.Request → S.Answer} (cheap : ∀ request, Cheap (answer request) a S.cells)
    (simulates : ∀ request,
      S.storage.Simulates (answer request) request S.cells (a * S.cells ^ 2) (2 * (a * S.cells ^ 2)))
    (pool : 3 * (a * S.cells ^ 2) ≤ S.pool) (R : net.Realization n) (D : R.Distinguisher) (few : D.queries ≤ q) :
    |R.compressedReal S.cells D - R.compressedIdeal S.cipherCells answer (S.storage.start n) D| ≤
      (1104 * costConstant net.r a b : ℕ) * squareError q S.cells n := by
  let B := Ψ.bridge sizes (fun _ => 2) (fun _ => le_rfl) TestKind.two_le_degree
  have draws : B.draws = a * S.cells ^ 2 := rfl
  -- After `i` queries, the guard asks for a proper real database with at most `r i` entries.
  let guard (i : ℕ) := S.joint.check (net.r * i)
  have rounds (i : ℕ) (hi : i < q) : B.Connects (guard i) (guard (i + 1)) n (S.real R.request).round
      (S.ideal fun z => answer (R.request z)).round := by
    refine Bridge.connects_round (B.watches_check _) (B.watches_check _) (fun _ => simulates _)
      (fun _ => Ψ.affords sizes (cheap _)) (by omega) fun generic changes proper => ?_
    obtain ⟨roomy, next⟩ := Proper.round proper generic hi sizes.cells changes
    exact ⟨⟨roomy.fits.ideal, roomy.fits.ideal_cycles⟩, B.advances roomy next⟩
  have ciphers (i : ℕ) (hi : i < q) : B.Connects (guard i) (guard (i + 1)) n (S.real R.request).cipher
      (S.ideal fun z => answer (R.request z)).cipher := by
    refine Bridge.connects_cipher (H := B.draws) (B.watches_check _) (B.watches_check _) (by omega)
      fun generic changes proper => ?_
    obtain ⟨roomy, next⟩ := Proper.cipher proper generic hi sizes.cells changes
    exact B.advances roomy next
  have close := B.experiments_close (sim := fun _ z => answer (R.request z))
    (renamed D (R.rounds.registers.sumCongr R.cipher.registers)) () () (guard ·.length) rfl
    (fun l short => rounds l.length (short.trans_le few)) fun l short => ciphers l.length (short.trans_le few)
  rw [Experiment.acceptance_ofWorld, Experiment.acceptance_ofWorld, Ψ.error_eq, Ψ.leak_eq] at close
  exact close.trans (errors_add_le few hq (Network.queries_lt_cells sizes.cells))

/-- **The middle step for our simulator.** With tables of `s` cells, a pool of `A s²` words and `A s³` cells for the
cipher, the advantage is `O(q s^(5/2) / N^(1/4))`. -/
theorem compressed_worlds_close (r : ℕ) : ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ c : ℕ,
    ∀ {net : Network} {q} (sim : Sim.Compiled net (net.cells q) (A * net.cells q ^ 2)), net.r = r → 1 ≤ q →
    ∀ {n} (R : net.Realization n) (D : R.Distinguisher), D.queries ≤ q →
      |R.compressedReal (net.cells q) D - R.compressedIdeal (A * net.cells q ^ 3) sim.answer (sim.start n) D| ≤
        c * squareError q (net.cells q) n := by
  obtain ⟨a₁, map⟩ := exists_map r
  obtain ⟨a₂, within⟩ := Sim.Compiled.exists_within r
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a, a₁ ≤ a ∧ a₂ ≤ a := ⟨a₁ + a₂, by omega⟩
  refine ⟨3 * a + 2, fun A large => ⟨1104 * costConstant r a (4 * A + a), ?_⟩⟩
  rintro net q sim rfl hq n R D few
  have cells := net.capacity_le_cells hq
  have hs : 1 ≤ net.cells q := hq.trans (net.le_cells q)
  generalize net.cells q = s at sim cells hs ⊢
  have within := within a ha₂ sim rfl hs
  have pool : (3 * a + 2) * s ^ 2 ≤ A * s ^ 2 := monomial_le hs large le_rfl
  have cipherCells : s + a * s ^ 2 < A * s ^ 3 := cells_lt_cubic hs (by omega)
  have words : A * s ^ 3 + A * s ^ 2 + Fintype.card (Sim.OwnWords net s (A * s ^ 2)) ≤ (4 * A + a) * s ^ 4 := by
    linarith [within.words, monomial_le (a := A) (i := 3) (j := 4) hs le_rfl (by omega),
      monomial_le (a := 3 * A + a) (i := 2) (j := 4) hs le_rfl (by omega)]
  have room : 3 * (a * s ^ 2) ≤ A * s ^ 2 := by linarith [Nat.zero_le (s ^ 2)]
  obtain ⟨work, ⟨Ψ⟩⟩ := map a ha₁ (s' := A * s ^ 3) (Sim.storage net s (A * s ^ 2) sim.blank) rfl hs (by omega)
  have simulates (request) := sim.simulates request (H := a * s ^ 2) (H' := 2 * (a * s ^ 2))
    (by linarith [within.draws]) (by omega)
  exact Ψ.worlds_close ⟨cells, cipherCells, show a * s ^ 2 ≤ A * s ^ 2 by omega, words⟩ hq within.cheap simulates room
    R D few

end QuantumIdealCipher
