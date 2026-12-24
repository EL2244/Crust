import NoQuantumKEM.Sanity.BasisStates

/-!
# A secret key that is a superposition

The secret key reaches `dec` without being measured. We show this with the sign state of Section 2, which one query
makes and another checks. A measured key would pass the check with probability only `1 / |X|`.
-/

noncomputable section
namespace NoQuantumKEM.Sanity
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder

variable {X : Register}

/-- Here the oracle's values are single bits. -/
abbrev Bit : Register := ⟨ZMod 2⟩

/-- The superposition of all points `x`, with the signs `(-1) ^ H x`. -/
def signState (H : X → ZMod 2) : Ket X := fun x => (if H x = 1 then -1 else 1) * uniformKet X x

/-- One query turns the uniform superposition into the sign state. -/
theorem exists_signs : ∃ signs : (X → ZMod 2) → Op X,
    QueryImplements standardOracle signs 1 ∧ ∀ H, signs H *ᵥ uniformKet X = signState H :=
  ⟨_, (QueryImplements.signs _ id fun _ => true).substitute (.phase_of_standard fun H : X → ZMod 2 => H),
    fun H => funext fun x => by simp [mulVec_diagonal, signState]⟩

/-- There is a KEM of completeness 1 whose secret key is the sign state. Its encapsulated key is always `true`, and
`dec` outputs `true` if the state that it is given passes the check. -/
theorem sign_state_scheme : ∃ gen enc dec,
    let M : KEM X Bit := { PublicKey := ⟨Unit⟩, SecretKey := X, Key := ⟨Bool⟩, Ciphertext := ⟨Unit⟩, gen, enc, dec }
    (∀ S, Fintype.card X ≤ 2 ^ S → M.HasSize S 1) ∧
    (∀ H, stateWith gen (standardOracle H) () = ketbra (signState H) (signState H)) ∧
    (∀ H φ, (dec ()).prob (standardOracle H) (ketbra φ φ ⊗ₖ 1) (· = true) = ‖braket (signState H) φ‖ ^ 2) ∧
    M.completeness = 1 := by
  obtain ⟨signs, one_query, makes⟩ := exists_signs (X := X)
  have uniform := (isState_uniformKet (ι := X)).isDensity
  let P := ketbra (uniformKet X) (uniformKet X)
  have check : IsPOVM fun pass : Bool => if pass then P else 1 - P :=
    ⟨Bool.rec uniform.isEffect.le_one uniform.posSemidef, by simp⟩
  obtain ⟨_, ⟨gen, -, runs⟩, prepares⟩ := ((StateCosts.const (Y := Bit) uniform).andThen
    one_query.hasQueryChannel).andThen (StateCosts.const (X := X) (Y := Bit) isDensity_unit).prepend
  obtain ⟨dec, queries, checks⟩ := (Costs.map (Y := Bit) (one_query.inverse (H := fun H => H)).hasQueryChannel
    check.isChannel).comap (isChannel_traceRight (κ := Unit))
  have key (H) : stateWith gen (standardOracle H) () = ketbra (signState H) (signState H) := by
    simp [stateWith, runs, prepares, branch_kronecker, conj_ketbra, makes]
  have passes (H φ) : dec.prob (standardOracle H) (ketbra φ φ ⊗ₖ 1) (· = true) = ‖braket (signState H) φ‖ ^ 2 := by
    rw [← makes, braket_mulVec_left, ← expectation_ketbra_ketbra, ← conj_ketbra, QueryChannel.prob, checks]
    simp [expectation_proj, isDensity_unit.traceRight_kronecker]
    rfl
  refine ⟨gen, fun _ => compute fun _ => (true, ()), fun _ => dec,
    fun S short => ⟨fun _ => (zero_add _).trans_le queries, .inl ⟨Nat.one_le_two_pow, short⟩⟩, key, passes, ?_⟩
  have state (H : X → ZMod 2) : IsState (signState H) :=
    makes H ▸ (one_query.isIsometry (isUnitary_standardOracle H)).isState_mulVec isState_uniformKet
  simp only [KEM.completeness, key]
  simp only [stateWith, one_eq_basisState, run_compute, branch_basisState, kronecker_smul, prob_smul]
  simp [← one_eq_basisState, passes, (state _).braket_self, Law.ex_const]

end NoQuantumKEM.Sanity
