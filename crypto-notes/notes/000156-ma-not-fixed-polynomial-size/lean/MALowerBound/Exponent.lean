import MALowerBound.Induction
import MALowerBound.Background.Growth

/-!
# The exponent (Corollary 10.1)

For a computation in space `m ^ a`, the polynomials have `O(m ^ a)` variables. So the input of the NP machine fits in
`n` bits if `n` is a little above `m ^ (2 a)`, and the circuits that come out have about `n ^ k` gates.
-/

namespace MALowerBound

open Complexity Filter
open Shared (ExponentAtMost)

variable {W : World} {𝓕 : Family W} {H : Lang} {s s' : ℕ → ℕ}

theorem Family.HasCircuits.mono (h : 𝓕.HasCircuits s) (le : ∀ m, 1 ≤ m → s m ≤ s' m) : 𝓕.HasCircuits s' :=
  h.imp fun _ h => (h.and (eventually_ge_atTop 1)).mono fun m ⟨⟨κ, large, small, circuits⟩, pos⟩ =>
    ⟨κ, large, small, fun i hi => (circuits i hi).mono (le m pos)⟩

/-- A circuit for the last polynomial gives one for the language, by fixing inputs and keeping one output. -/
theorem Family.Decides.inSize (h : 𝓕.Decides H) {m κ t : ℕ} (circuit : HasCircuit W.A (𝓕.f m κ (𝓕.I m)) t) :
    InSize (gatesWith W.A t) (atLength H m) t := by
  obtain ⟨input, -, decides⟩ := h
  obtain ⟨j, one⟩ : ∃ j, W.𝔽.bits (1 : W.𝔽 κ) j = true := by
    by_contra! zero
    exact one_ne_zero (W.𝔽.bits.injective (funext fun j => by simpa using zero j))
  let wire (b : Fin (𝓕.M m) × Fin (κ + 1)) := if W.𝔽.bits 1 b.2 then input m b.1 else .inr false
  refine ((MapInSize.apply circuit j).subst wire).congr fun x => ?_
  have point : (fun i => W.𝔽.bits.symm fun b => (wire (i, b)).elim x id) = (input m).apply (cubePoint x) := by
    refine funext fun i => W.𝔽.bits.symm_apply_eq.2 (funext fun b => ?_)
    simp only [wire, Projection.apply]
    cases input m i <;> simp only [Sum.elim_inl, Sum.elim_inr, cubePoint] <;> split_ifs <;> simp [*]
  rw [onBits, point, decides]
  cases atLength H m x <;> simp [one]

theorem Family.Decides.mem_SIZEWith (h : 𝓕.Decides H) (small : 𝓕.HasCircuits s) : H ∈ SIZEWith W.A s :=
  small.choose_spec.mono fun _ ⟨_, _, _, circuits⟩ => h.inSize (circuits _ le_rfl)

/-- With `O(m ^ a)` variables, the input of the NP machine has `m ^ (2 a + o(1))` bits. -/
theorem Family.exponent_inputLength {a c : ℕ} (ha : (1 : ℝ) ≤ a)
    (sizes : ∀ m, 𝓕.M m ≤ c * (m ^ a + 1) ∧ 𝓕.I m ≤ 𝓕.M m ^ 2) (log : ExponentAtMost (fun m => (s m).log2 + 1) 0) :
    ExponentAtMost (fun m => 𝓕.inputLength m (s m)) (2 * a) := by
  have space : ExponentAtMost (· ^ a) a := by simpa using exponent_power a
  have dimension : ExponentAtMost 𝓕.M a := ((space.add_const a.cast_nonneg 1).const_mul c).of_le fun m => (sizes m).1
  have square : ExponentAtMost (𝓕.M · ^ 2) (2 * a) := dimension.pow 2
  have stages : ExponentAtMost 𝓕.I (2 * a) := square.of_le fun m => (sizes m).2
  have length : ExponentAtMost (fun m => m) (2 * a) := ExponentAtMost.id.mono (by linarith)
  exact (((length.add square).add stages).add_const (by linarith) 1).mul_small (log.pow_small 2)

/-- Proposition 9.3 for all large `m`. We use it at a length `n = m ^ b` with `b` just above `2 a`, and with
`s = n ^ (2 ⌈k⌉)` as the bound on the size of the circuits that are to be learned. -/
theorem Family.circuits_at_each_length {a c : ℕ} (ha : 1 ≤ a)
    (sizes : ∀ m, 𝓕.M m ≤ c * (m ^ a + 1) ∧ 𝓕.I m ≤ 𝓕.M m ^ 2) :
    ∃ U ∈ NPWith W.O, ∀ k : ℝ, 1 ≤ k → ∀ b e : ℝ, 2 * a < b → b * k < e → ∃ d, ∀ᶠ m in atTop,
      InSize (gatesWith W.A (power k (power b m))) (atLength (padded U (2 * ⌈k⌉₊)) (power b m)) (power k (power b m)) →
      ∃ κ, 3 * 𝓕.I m * 𝓕.D m ≤ 2 ^ (κ + 1) ∧ 2 ^ κ ≤ m ^ d ∧ ∀ i ≤ 𝓕.I m, HasCircuit W.A (𝓕.f m κ i) (power e m) := by
  obtain ⟨U, hU, C, small_circuits⟩ := 𝓕.small_circuits
  refine ⟨U, hU, fun k hk b e above below => ?_⟩
  have hK : k < (2 * ⌈k⌉₊ : ℕ) := by push_cast; linarith [Nat.le_ceil k]
  generalize 2 * ⌈k⌉₊ = K at hK
  replace ha : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have k_pos : 0 < k := by linarith
  have K_pos : (0 : ℝ) < K := by linarith
  have b_pos : 0 < b := by linarith
  have log := exponent_digits ((exponent_power b).pow K)
  -- The input of the machine fits in `n` bits.
  have fits := eventually_le_power ((𝓕.exponent_inputLength ha sizes log).const_mul C) above
  -- The circuits that come out are smaller than `s`,
  have room : ∀ᶠ n in atTop, C * ((n ^ K).log2 + 1) * power k n ≤ n ^ K := by
    simpa using eventually_le_power (b := K)
      (((exponent_digits (ExponentAtMost.id.pow K)).const_mul C).mul (exponent_power k)) (by linarith)
  -- and smaller than `m ^ e`.
  have size := eventually_le_power (b := e)
    ((log.const_mul C).mul ((exponent_power k).comp (exponent_power b) k_pos.le b_pos)) (by linarith)
  refine ⟨⌈b⌉₊ * K * C, ?_⟩
  filter_upwards [fits, size, (tendsto_power b_pos).eventually room, eventually_ge_atTop 1]
    with m fits size room pos circuit
  obtain ⟨κ, large, small, circuits⟩ := small_circuits m (power b m) _ _ ((mul_assoc ..).trans_le fits)
    (Nat.le_self_pow (by rintro rfl; simp at K_pos) _) room (atLength_padded U K _ ▸ circuit)
  refine ⟨κ, large, small.trans ?_, fun i hi => (circuits i hi).mono size⟩
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (power_le_pow (Nat.le_ceil b) pos) K) C

/-- If the padded language has circuits at all large lengths, then so have the polynomials. -/
theorem Family.circuits_at_all_lengths {a c : ℕ} (ha : 1 ≤ a)
    (sizes : ∀ m, 𝓕.M m ≤ c * (m ^ a + 1) ∧ 𝓕.I m ≤ 𝓕.M m ^ 2) :
    ∃ U ∈ NPWith W.O, ∀ k : ℝ, 1 ≤ k → padded U (2 * ⌈k⌉₊) ∈ SIZEWith W.A (power k) →
      ∀ ε, 0 < ε → 𝓕.HasCircuits (power (2 * a * k + ε)) := by
  obtain ⟨U, hU, each⟩ := 𝓕.circuits_at_each_length ha sizes
  refine ⟨U, hU, fun k hk hypothesis ε hε => ?_⟩
  have k_pos : 0 < k := by linarith
  obtain ⟨b, above, below⟩ := exists_between (show 2 * a < (2 * a * k + ε) / k by rw [lt_div_iff₀ k_pos]; linarith)
  rw [lt_div_iff₀ k_pos] at below
  have b_pos : 0 < b := lt_of_le_of_lt (by positivity) above
  refine (each k hk b _ above below).imp fun _ step => ?_
  filter_upwards [step, (tendsto_power b_pos).eventually hypothesis] with m step circuit using step circuit

end MALowerBound
