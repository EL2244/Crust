import OneWayActions.Machines.Circuits

/-!
# A circuit that calls efficient black boxes is a slightly larger circuit

Replace each call by a circuit for the machine that answers it. The size grows by a fixed power, so whatever is exponentially
hard relative to `O` is still exponentially hard relative to any oracle that `O` computes.
-/

noncomputable section
namespace OneWayActions.Oracle
open Complexity Cryptography Filter

variable {O B : Oracle} {S T : ℝ}

/-- A gate that asks `B` about at most `s` bits is a circuit of size polynomial in `s`. -/
theorem Computes.exists_gate (box : O.Computes B) :
    ∃ d : ℕ, ∀ s ≥ 2, ∀ g, GateSet.oracle B s g → InSize (.oracle O (s ^ d)) g.fn (s ^ d) := by
  have answer := (computes_iff.1 box).pull (e' := ext enc fun _ : ℕ => List Bool) (fun p => p.2) PTime.var
  obtain ⟨size, ⟨c, small⟩, circuits⟩ := (unrolls_of_oTime (k := fun k : ℕ => k) (fun _ x => [B x]) PTime.self
    (answer.apply (γ := fun _ => List Bool) fun _ b => [b])).hasCircuit
  refine ⟨3 * c, fun s two g gate => ?_⟩
  obtain binary | ⟨short, asks⟩ := gate
  · exact (InSizeDepth.gate (B := .oracle O _) (.inl binary)).size.mono (Nat.one_le_pow _ _ (by omega))
  have cube : (enc g.arity).size + 1 ≤ s ^ 3 := by
    have := Nat.mul_le_mul_right s (Nat.mul_le_mul two two)
    rw [size_enc_nat, pow_succ, sq]
    omega
  obtain ⟨A, circuit, computes⟩ := circuits g.arity (s ^ (3 * c) : ℕ)
    (Nat.cast_le.2 ((small _).trans (pow_mul s 3 c ▸ Nat.pow_le_pow_left cube c)))
  rw [HasCircuit, Nat.floor_natCast] at circuit
  exact (circuit.reindex fun _ : Unit => 0).congr fun x _ => (asks x).trans (computes x 0 Nat.one_pos).symm

/-- Circuits of size `S` with the oracle `O` can do all that circuits of the smaller size `T` do with the oracle `B`. -/
structure Simulates (O : Oracle) (S : ℝ) (B : Oracle) (T : ℝ) : Prop where
  smaller : 1 / S ≤ 1 / T
  circuit {ι κ : Type} {A : (ι → Bool) → κ → Bool} : B.HasCircuit T A → O.HasCircuit S A

theorem Computes.simulates_pow (box : O.Computes B) : ∃ d : ℕ, ∀ T : ℝ, 2 ≤ T → O.Simulates (T ^ (d + 1)) B T := by
  obtain ⟨d, gates⟩ := box.exists_gate
  refine ⟨d, fun T two => ⟨one_div_le_one_div_of_le (by linarith) (le_self_pow₀ (by linarith) d.succ_ne_zero), fun h => ?_⟩⟩
  have floor : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast two)
  have size : ⌊T⌋₊ * ⌊T⌋₊ ^ d ≤ ⌊T ^ (d + 1)⌋₊ := Nat.le_floor <| by
    rw [← pow_succ', Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
  have fanIn : ⌊T⌋₊ ^ d ≤ ⌊T ^ (d + 1)⌋₊ := (Nat.le_mul_of_pos_left _ (by omega)).trans size
  exact ((MapInSize.change_gates h (gates _ floor)).mono size).mono_gates
    fun _ gate => Or.imp_right (And.imp_left fanIn.trans') gate

/-- So the exponent loses a constant factor. -/
theorem Computes.simulates_exp (box : O.Computes B) {c : ℝ} (pos : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop, O.Simulates (2 ^ (c * n)) B (2 ^ (c' * n)) := by
  obtain ⟨d, simulates⟩ := box.simulates_pow
  obtain ⟨c', pos', rfl⟩ : ∃ c' > 0, c = c' * (d + 1 : ℕ) := ⟨c / (d + 1 : ℕ), by positivity, by field_simp⟩
  refine ⟨c', pos', (eventually_ge_atTop ⌈1 / c'⌉₊).mono fun n large => ?_⟩
  rw [Nat.ceil_le, div_le_iff₀' pos'] at large
  rw [mul_right_comm, Real.rpow_mul_natCast two_pos.le (c' * n)]
  exact simulates _ ((Real.rpow_one 2).ge.trans (Real.rpow_le_rpow_of_exponent_le one_le_two large))

variable {X Y : Type} [Bits X] [Bits Y] {μ ν : Law X}

theorem Simulates.hardToSolve (h : O.Simulates S B T) {solves : X → Y → Prop} (hard : O.HardToSolve S μ solves) :
    B.HardToSolve T μ solves := fun A circuit => (hard A (h.circuit circuit)).trans h.smaller

theorem Simulates.hardToDistinguish (h : O.Simulates S B T) (hard : O.HardToDistinguish S μ ν) :
    B.HardToDistinguish T μ ν := fun D circuit => (hard D (h.circuit circuit)).trans h.smaller

end OneWayActions.Oracle
