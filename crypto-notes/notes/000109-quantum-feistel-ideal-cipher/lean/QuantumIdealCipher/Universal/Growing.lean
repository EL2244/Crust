import QuantumIdealCipher.Universal.Sharing
import QuantumIdealCipher.Square.SimulatorCircuit

/-! # The circuits of the universal simulator

Call number `j` runs the simulator's program with a table of `(r + 1) (j + 1)` cells. It draws `O(j²)` words, so its
pool has `O(j³)`. The circuits do not depend on the number `q` of queries. For the analysis, the first `q` of them are
placed in one memory. -/

noncomputable section
namespace QuantumIdealCipher.Growing
set_option synthInstance.maxSize 2048

/-- The size of the table in call number `j`. -/
abbrev cells (net : Network) (j : ℕ) : ℕ := (net.r + 1) * (j + 1)

/-- The size of the pool in call number `j`. -/
abbrev pool (p j : ℕ) : ℕ := p * (j + 1) ^ 3

/-- A circuit for each call, with the scratch registers `S j`. -/
abbrev Circuits (net : Network) (p : ℕ) (S : ℕ → Type) : Type :=
  ∀ j, CircuitFamily net.cipherShape (Sim.OwnControl net (cells net j) (pool p j) (S j))
    (Machine.Words (Sim.Reg net (cells net j)) (pool p j)) net.roundShape.Request

variable {net : Network} {a p q s L : ℕ} {S : ℕ → Type} (blank : ∀ j, S j)

variable (net p) in
/-- The memories of the first `q` circuits. -/
abbrev storages (q : ℕ) (j : Fin q) := Sim.storage net (cells net j) (pool p j) (blank j)

variable (T : Circuits net p S) (hs : ∀ j < q, cells net j ≤ s) (hL : ∀ j < q, pool p j ≤ L)

/-- The first `q` circuits, on one table of `s` cells and one pool of size `L`. -/
def placed (j : ℕ) (request : net.roundShape.Request) :=
  if h : j < q then
    (((T j).given request).place (Sim.callerApart ..)).place
      ((Storage.share (storages net p blank q) ⟨j, h⟩ (hs j h) (hL j h)).placement.withQuery net.roundShape.Port)
  else []

variable {blank T} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
  {implemented : ∀ j, (Sim.simulator net (cells net j)).Implemented (blank j) (T j)}
  (within : ∀ j, (Sim.Compiled.mk (blank j) (T j) (implemented j)).Within a)
include within

theorem placed_cheap (j : ℕ) (request : net.roundShape.Request) : Cheap (placed blank T hs hL j request) a s := by
  unfold placed
  split_ifs with h
  · have larger (k : ℕ) : a * cells net j ^ k ≤ a * s ^ k := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (hs j h) k)
    obtain ⟨queries, cost⟩ := (within j).cheap request
    refine ⟨(OracleCircuit.queries_place ..).trans_le (queries.trans (larger 2)), fun kind => ?_⟩
    rw [OracleCircuit.steps_place]
    exact (TestCircuit.cost_placeIf ..).trans ((cost kind).trans (Nat.cast_le.2 (larger _)))
  · exact ⟨Nat.zero_le _, fun _ => Nat.cast_nonneg _⟩

theorem placed_simulates (large : a * (net.r + 1) ^ 2 ≤ p) {j : ℕ} (h : j < q) (request : net.roundShape.Request) :
    (Storage.shared (storages net p blank q) s L).Simulates (placed blank T hs hL j request) request (cells net j)
      (p * j ^ 3) (p * (j + 1) ^ 3) := by
  have draws : p * j ^ 3 + (Sim.simulator net (cells net j)).draws ≤ p * (j + 1) ^ 3 :=
    calc _ ≤ p * j ^ 3 + a * (net.r + 1) ^ 2 * (j + 1) ^ 2 := by
          rw [mul_assoc, ← mul_pow]
          exact Nat.add_le_add_left (within j).draws _
      _ ≤ p * (j ^ 3 + (j + 1) ^ 2) := by
          rw [mul_add]
          gcongr
      _ ≤ p * (j + 1) ^ 3 := Nat.mul_le_mul_left p (by linarith [Nat.zero_le (j ^ 2), j.zero_le])
  rw [placed, dite_eq_left h]
  exact Storage.Simulates.shared (st := storages net p blank q) (j := ⟨j, h⟩) (hs j h) (hL j h)
    ((Sim.Compiled.mk (blank j) (T j) (implemented j)).simulates request draws le_rfl) (Nat.le_of_add_right_le draws)
    le_rfl

include hs hL in
theorem card_words : Fintype.card (Storage.SharedWords (storages net p blank q) s L) ≤
    s * 2 + 2 * L + q * (a * s ^ 2 + 2 * L) := by
  have each (j : Fin q) : Fintype.card (Sim.OwnWords net (cells net j) (pool p j)) ≤ a * s ^ 2 + 2 * L :=
    (within j).words.trans <|
      add_le_add (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (hs j j.2) 2)) (Nat.mul_le_mul_left 2 (hL j j.2))
  simpa only [Fintype.card_fin] using Storage.card_sharedWords (storages net p blank q) s L each

end QuantumIdealCipher.Growing
