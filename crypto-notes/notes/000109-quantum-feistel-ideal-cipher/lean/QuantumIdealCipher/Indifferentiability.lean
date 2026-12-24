import QuantumIdealCipher.Statements
import QuantumIdealCipher.Square
import QuantumIdealCipher.Compiler
import QuantumIdealCipher.Worlds

/-! # Thirteen Feistel rounds, and nine Even–Mansour rounds

This is Section 13 of the paper. Three steps lead from the real world to the ideal world.

1. Let a compressed oracle keep the round functions (`first_step`).
2. Go round the square, query by query (`compressed_worlds_close`).
3. Replace the compressed oracle that keeps the cipher by a true ideal cipher (`last_step`).

The middle step has the largest error. Both constructions are treated at once, as networks. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Compressed
set_option synthInstance.maxSize 2048

/-! ## The simulator -/

/-- A circuit for the simulator, made for `q` queries. Its pool has `a s²` words, where `s` is the size of a table. -/
abbrev Network.Simulator (net : Network) (a q : ℕ) : Type 1 := Sim.Compiled net (net.cells q) (a * net.cells q ^ 2)

theorem Sim.Compiled.isState_start {net s L} (sim : Sim.Compiled net s L) (n : ℕ) : IsState (sim.start n) :=
  Storage.isState_start _

theorem Sim.Compiled.queries_answer {net s L} (sim : Sim.Compiled net s L) (request : net.roundShape.Request) :
    (sim.answer request).queries = sim.circuit.queries := by
  rw [OracleCircuit.queries_place, CircuitFamily.queries_given]

/-- With `s` cells, the simulator makes `O(s²)` queries in a call. -/
theorem Sim.Compiled.queries_le (r : ℕ) : ∃ b : ℕ, 1 ≤ b ∧
    ∀ {net s L} (sim : Sim.Compiled net s L), net.r = r → 1 ≤ s → sim.circuit.queries ≤ b * s ^ 2 := by
  obtain ⟨c, cost⟩ := Sim.simulator_cost r
  refine ⟨2 * c + 1, by omega, fun {net s _} sim hr hs => ?_⟩
  have queries := (cost net s hr hs).1
  rw [sim.implemented.queries, add_mul, mul_assoc]
  omega

/-! ## The three steps

The middle one is proved in `Square`. The other two only need the sizes of the tables to be put in. -/

/-- The error in compressing the rounds is of the order of the square of the main error. -/
theorem first_step {net : Network} {q n : ℕ} (hq : 1 ≤ q) (R : net.Realization n) (D : R.Distinguisher)
    (few : D.queries ≤ q) :
    |R.real D - R.compressedReal (net.cells q) D| ≤ (8 : ℕ) * squareError q (net.cells q) n ^ 2 := by
  have small : net.cells q ≤ 1 * net.cells q ^ 3 := by simpa using Nat.le_self_pow (n := 3) (by omega) _
  exact (R.real_close D (net.rounds_le_cells few)).trans (tableError_le n le_rfl hq (hq.trans (net.le_cells q)) small)

/-- The simulator makes `O(q s²)` queries in all, so `O(s³)` cells are enough for the cipher. -/
theorem last_step (r : ℕ) : ∃ a₀ : ℕ, ∀ a ≥ a₀,
    ∀ {net : Network} {q} (sim : net.Simulator a q), net.r = r → 1 ≤ q →
    ∀ {n} (R : net.Realization n) (D : R.Distinguisher), D.queries ≤ q →
      |R.compressedIdeal (a * net.cells q ^ 3) sim.answer (sim.start n) D - R.ideal sim.answer (sim.start n) D| ≤
        (8 * a ^ 3 : ℕ) * squareError q (net.cells q) n ^ 2 := by
  obtain ⟨b, one_le, queries⟩ := Sim.Compiled.queries_le r
  refine ⟨2 * b, fun a large net q sim hr hq n R D few => ?_⟩
  let s := net.cells q
  have hs : 1 ≤ s := hq.trans (net.le_cells q)
  have perCall (request) : (sim.answer request).queries ≤ b * s ^ 2 :=
    (sim.queries_answer request).trans_le (queries sim hr hs)
  have room : 2 * (D.queries * (b * s ^ 2)) ≤ a * s ^ 3 :=
    calc 2 * (D.queries * (b * s ^ 2)) = 2 * b * (s ^ 2 * D.queries) := by ring
      _ ≤ a * s ^ 3 := Nat.mul_le_mul large (Nat.mul_le_mul_left _ (few.trans (net.le_cells q)))
  exact (R.ideal_close D (sim.isState_start n) perCall (Nat.mul_pos one_le (Nat.pow_pos hs)) room).trans
    (tableError_le n net.bounds.1 hq hs le_rfl)

/-- **From the real world to the ideal world.** With tables of `s` cells the advantage is `O(q s^(5/2) / N^(1/4))`. -/
theorem real_close_to_ideal (r : ℕ) : ∃ a c : ℕ, ∀ (net : Network) q (sim : net.Simulator a q), net.r = r → 1 ≤ q →
    ∀ n (R : net.Realization n) (D : R.Distinguisher), D.queries ≤ q →
      |R.real D - R.ideal sim.answer (sim.start n) D| ≤ c * squareError q (net.cells q) n := by
  obtain ⟨a₁, middle⟩ := compressed_worlds_close r
  obtain ⟨a₂, last⟩ := last_step r
  let a := max a₁ a₂
  obtain ⟨c, middle⟩ := middle a (le_max_left ..)
  refine ⟨a, 8 + c + 8 * a ^ 3 + 1, fun net q sim hr hq n R D few => ?_⟩
  refine le_mul_of_le_one (R.abs_real_sub_ideal_le_one D (sim.isState_start n)) (squareError_nonneg ..) ?_
  exact abs_sub_le_of_steps (first_step hq R D few) (middle sim hr hq R D few)
    (last a (le_max_right ..) sim hr hq R D few)

/-! ## The theorems -/

/-- The bound in terms of `q` alone, together with the number of the simulator's queries. -/
theorem network_advantage (r : ℕ) : ∃ a C : ℕ, ∀ (net : Network) q (sim : net.Simulator a q), net.r = r → 1 ≤ q →
    sim.circuit.queries ≤ C * q ^ (2 * net.degree) ∧
    ∀ n (R : net.Realization n) (D : R.Distinguisher), D.queries ≤ q →
      |R.real D - R.ideal sim.answer (sim.start n) D| ≤ C * net.error q n := by
  obtain ⟨a, c, close⟩ := real_close_to_ideal r
  obtain ⟨b, -, queries⟩ := Sim.Compiled.queries_le r
  obtain ⟨k, cells⟩ := Network.cells_le r
  refine ⟨a, b * k ^ 2 + c * k ^ 5, fun net q sim hr hq => ⟨?_, fun n R D few => ?_⟩⟩
  · calc sim.circuit.queries ≤ b * net.cells q ^ 2 := queries sim hr (hq.trans (net.le_cells q))
      _ ≤ b * (k * q ^ net.degree) ^ 2 := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (cells net q hr) 2)
      _ = b * k ^ 2 * q ^ (2 * net.degree) := by rw [mul_pow, ← pow_mul, mul_comm 2, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · calc _ ≤ c * squareError q (net.cells q) n := close net q sim hr hq n R D few
      _ ≤ c * (k ^ 5 * net.error q n) :=
          mul_le_mul_of_nonneg_left (net.squareError_le n hq (cells net q hr)) c.cast_nonneg
      _ = (c * k ^ 5 : ℕ) * net.error q n := by rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left ..)) (net.error_nonneg q n)

/-- **Theorems 7.6 and 7.7**, for any network. -/
theorem network_indifferentiable (r : ℕ) : ∃ C : ℕ, ∀ {net : Network} {n} (R : net.Realization n), net.r = r →
    ∀ q, R.con.Indifferentiable q (C * q ^ (2 * net.degree)) (C * net.error q n) := by
  obtain ⟨a, C, bound⟩ := network_advantage r
  refine ⟨C, fun {net n} R hr q => ?_⟩
  rcases q.eq_zero_or_pos with rfl | hq
  · exact R.con.indifferentiable_zero (R.cipher.registers.symm default) _
      (mul_nonneg C.cast_nonneg (net.error_nonneg 0 n))
  obtain ⟨sim⟩ : Nonempty (net.Simulator a q) :=
    have ⟨_, circuit, implemented⟩ := (Sim.simulator net (net.cells q)).exists_implemented (a * net.cells q ^ 2)
    ⟨⟨0, circuit, implemented⟩⟩
  obtain ⟨queries, close⟩ := bound net q sim hr hq
  obtain ⟨S, count, same⟩ := R.exists_simulator (sim.circuit.place (Sim.callerApart ..)) (sim.isState_start n)
  refine ⟨S, ?_, fun D few => ?_⟩
  · rwa [count, CircuitFamily.queries_place]
  · rw [same, funext (CircuitFamily.given_place _ _)]
    exact close n R D few

theorem feistel_indifferentiable : FeistelIndifferentiable := by
  intro r enough
  obtain ⟨C, network⟩ := network_indifferentiable r
  refine ⟨C, fun n κ q => ?_⟩
  have exponent : (7 / 2 : ℝ) = 1 + (Network.feistel r κ enough).degree * 5 / 2 := by norm_num [Network.degree]
  rw [exponent, mul_div_assoc]
  exact network (Feistel.realization n κ enough) rfl q

theorem even_mansour_indifferentiable : EvenMansourIndifferentiable := by
  intro r enough
  obtain ⟨C, network⟩ := network_indifferentiable r
  refine ⟨C, fun n q => indifferentiable_evenMansour ?_⟩
  have exponent : (17 / 2 : ℝ) = 1 + (Network.evenMansour r enough).degree * 5 / 2 := by norm_num [Network.degree]
  rw [exponent, mul_div_assoc]
  exact network (EvenMansour.realization n enough) rfl q

end QuantumIdealCipher
