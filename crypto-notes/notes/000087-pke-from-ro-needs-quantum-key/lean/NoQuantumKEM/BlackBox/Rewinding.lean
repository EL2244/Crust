import NoQuantumKEM.BlackBox.Inversion
import Shared.LinearAlgebra.Growth

/-!
# Reductions that rewind

An adversary can be made unitary without further queries. A unitary and its inverse have the same degree, so a
reduction that applies both is still an inverter of polynomial degree.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Shared Shared.Quantum
open scoped Kronecker

/-- The unitary form of an adversary. Its workspace holds the adversary's registers and all that it discards. -/
theorem exists_unitary_adversary {Q : Type} [Fintype Q] [DecidableEq Q] {Challenge : Register}
    (A : QueryChannel Q Challenge Bool) {O : LengthPreserving → Op Q} (hO : ∀ F, IsUnitary (O F))
    (oracle : DegreeIn values 1 O) :
    ∃ (Work : Register) (blank : Work) (U : LengthPreserving → Op (Bool × Challenge × Work)),
      (∀ F, IsUnitary (U F)) ∧ DegreeIn values A.queries U ∧ ∀ F, channelOf (U F) blank = A.run (O F) := by
  have : DecidableEq A.Discarded := Classical.decEq _
  obtain ⟨r⟩ := (A.prepare_isIsometry.isState_mulVec isState_uniformKet).nonempty
  obtain ⟨-, -, ⟨d⟩⟩ := A.nonempty
  obtain ⟨c⟩ := Challenge.nonempty
  let start := basisMap fun challenge : Challenge => (false, challenge, r, d)
  let inside (ψ : Ket (Q × A.Work)) := tensor (ket false) (tensor (ket c) (tensor ψ (ket d)))
  let store := basisMap fun discarded : A.Discarded => (c, r, discarded)
  have start_isometry : IsIsometry start := isIsometry_basisMap fun _ _ => by simp
  have store_isometry : IsIsometry store := isIsometry_basisMap fun _ _ => by simp
  have keeps (φ ψ) : braket (inside φ) (inside ψ) = braket φ ψ := by simp [inside, braket_tensor]
  obtain ⟨first, first_unitary, prepares⟩ := exists_unitary_of_gram_eq (φ := fun φ => start *ᵥ φ)
    (ψ := fun φ => inside (A.prepare *ᵥ φ)) <| funext fun _ => funext fun _ => by
      simp only [Quantum.gram, keeps, start_isometry.braket_mulVec, A.prepare_isIsometry.braket_mulVec]
  obtain ⟨last, last_unitary, finishes⟩ := exists_unitary_of_gram_eq (φ := inside)
    (ψ := fun ψ => (1 : Op Bool) ⊗ₖ store *ᵥ A.finish *ᵥ ψ) <| funext fun _ => funext fun _ => by
      simp only [Quantum.gram, keeps, ((isUnitary_one (ι := Bool)).kronecker store_isometry).braket_mulVec,
        A.finish_isIsometry.braket_mulVec]
  let run (F : LengthPreserving) := evolve (fun s => A.step s * O F ⊗ₖ (1 : Op A.Work)) A.queries
  let whole (V : Op (Q × A.Work)) :=
    last * (1 : Op Bool) ⊗ₖ ((1 : Op Challenge) ⊗ₖ (V ⊗ₖ (1 : Op A.Discarded))) * first
  refine ⟨{ Basis := (Q × A.Work) × A.Discarded, nonempty := ⟨r, d⟩ }, (r, d), fun F => whole (run F),
    fun F => ?_, ?_, fun F => funext fun ρ => ?_⟩
  · have unitary : IsUnitary (run F) :=
      isUnitary_evolve (fun s => (A.step_isUnitary s).mul ((hO F).kronecker isUnitary_one)) _
    exact (last_unitary.mul <| isUnitary_one.kronecker <| isUnitary_one.kronecker <|
      unitary.kronecker isUnitary_one).mul first_unitary
  · exact ((oracle.evolve_queries A.step A.queries).map whole fun _ _ => by
      simp only [whole, add_kronecker, kronecker_add, Matrix.mul_add, Matrix.add_mul]).mono (one_mul _).le
  · have acts : whole (run F) * start = (1 : Op Bool) ⊗ₖ store * A.isometry (O F) := ext_ket fun challenge => by
      simp only [QueryChannel.isometry, whole, ← mulVec_mulVec, prepares, ← finishes]
      simp only [inside, kronecker_mulVec_tensor, one_mulVec, run]
    refine (congrArg (fun V => traceRight (V * ρ * Vᴴ)) acts).trans (.trans ?_ (store_isometry.traceRight_conj _))
    simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The workspace can be laid out on qubits, with the blank state at zero. -/
theorem exists_qubits {Challenge Work : Register} (blank : Work) {d : ℕ}
    {U : LengthPreserving → Op (Bool × Challenge × Work)} (unitary : ∀ F, IsUnitary (U F))
    (degree : DegreeIn values d U) :
    ∃ (w : ℕ) (U' : LengthPreserving → Op (Bool × Challenge × Qubits w)), (∀ F, IsUnitary (U' F)) ∧
      DegreeIn values d U' ∧ ∀ F, channelOf (U' F) (fun _ => false) = channelOf (U F) blank := by
  obtain ⟨code⟩ : Nonempty (Work ↪ Qubits (Fintype.card Work)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.lt_two_pow_self.le)
  let place := code.setValue blank fun _ => false
  let store := basisMap fun z : Challenge × Work => (z.1, place z.2)
  have store_isometry : IsIsometry store := isIsometry_basisMap (Function.injective_id.prodMap place.injective)
  let V := (1 : Op Bool) ⊗ₖ store
  have cancel : Vᴴ * V = 1 := isUnitary_one.kronecker store_isometry
  have cancel' {T : Type} (B : Matrix _ T ℂ) : Vᴴ * (V * B) = B := by rw [← Matrix.mul_assoc, cancel, Matrix.one_mul]
  refine ⟨_, fun F => V * U F * Vᴴ + (1 - V * Vᴴ), fun F => ?_, ?_, fun F => funext fun ρ => ?_⟩
  · have back {T : Type} (B : Matrix _ T ℂ) : (U F)ᴴ * (U F * B) = B := by
      rw [← Matrix.mul_assoc, show (U F)ᴴ * U F = 1 from unitary F, Matrix.one_mul]
    simp only [IsUnitary, IsIsometry, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.one_mul, Matrix.mul_one, cancel', back]
    abel
  · exact (degree.map (fun B => V * B * Vᴴ) fun _ _ => by simp only [Matrix.mul_add, Matrix.add_mul]).add
      ((DegreeIn.const _).mono d.zero_le)
  · have start : (basisMap fun c : Challenge => (false, c, (fun _ => false : Qubits (Fintype.card Work)))) =
        V * basisMap fun c : Challenge => (false, c, blank) := ext_ket fun c => by
      simp only [← mulVec_mulVec, basisMap_mulVec_ket, V]
      rw [← tensor_ket false (c, blank), kronecker_mulVec_tensor, one_mulVec, basisMap_mulVec_ket, tensor_ket,
        Function.Embedding.setValue_eq]
    have acts : (V * U F * Vᴴ + (1 - V * Vᴴ)) *
        (basisMap fun c : Challenge => (false, c, (fun _ => false : Qubits (Fintype.card Work)))) =
        V * (U F * basisMap fun c : Challenge => (false, c, blank)) := by
      simp only [start, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, cancel', sub_self, add_zero]
    refine (congrArg (fun W => traceRight (W * ρ * Wᴴ)) acts).trans (.trans ?_ (store_isometry.traceRight_conj _))
    simp only [V, conjTranspose_mul, Matrix.mul_assoc]

variable {Space : ℕ → Register} {N κ d : ℕ}

theorem isUnitary_directSum {U : ∀ κ, Op (Space κ)} (h : ∀ κ, IsUnitary (U κ)) : IsUnitary (directSum U (N := N)) := by
  rw [IsUnitary, IsIsometry, directSum, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
  exact congrArg _ (funext fun κ => h κ)

theorem degreeIn_directSum {U : LengthPreserving → ∀ κ, Op (Space κ)}
    (h : ∀ κ : Fin N, DegreeIn values d fun F => U F κ) : DegreeIn values d fun F => directSum (U F) (N := N) :=
  .matrix fun ⟨κ, a⟩ ⟨κ', b⟩ => by
    obtain rfl | ne := eq_or_ne κ' κ
    · exact ((h κ').matrix_apply a b).congr fun _ => by simp [directSum]
    · exact (DegreeIn.const 0).congr fun _ => (blockDiagonal'_apply_ne _ _ _ ne.symm).symm

/-- The reduction, run with an adversary that has the oracle too. -/
def RewindingReduction.inverter (R : RewindingReduction Space κ) (U : LengthPreserving → ∀ κ, Op (Space κ)) :
    Inverter κ := fun y F =>
  R.algorithm.run (either (oracleOf F) (either (directSum (U F)) (directSum (U F))ᴴ)) (ketbra (ket y) (ket y))

theorem RewindingReduction.hasPolynomialDegree {R : ∀ κ, RewindingReduction Space κ}
    (cheap : PolyBounded fun κ => (R κ).cost) {U : ∀ κ, LengthPreserving → Op (Space κ)} {d : ℕ → ℕ}
    (unitary : ∀ κ F, IsUnitary (U κ F)) (degree : ∀ κ, DegreeIn values (d κ) (U κ)) (low : PolyBounded d) :
    HasPolynomialDegree fun κ => (R κ).inverter fun F κ' => U κ' F := by
  obtain ⟨q, polynomial, monotone, le⟩ := low.exists_monotone
  refine ⟨fun κ => 2 * ((q (R κ).cost + 1) * (R κ).algorithm.queries),
    (PolyBounded.const 2).mul (((polynomial.comp cheap).add (.const 1)).mul (cheap.mono fun _ => Nat.le_add_right _ _)),
    fun κ y => ?_⟩
  have calls := degreeIn_directSum (d := q (R κ).cost + 1) (N := (R κ).largestParameter + 1) (U := fun F κ' => U κ' F)
    fun κ' => (degree κ').mono (Nat.le_succ_of_le ((le κ').trans (monotone (κ'.is_le.trans (Nat.le_add_left _ _)))))
  have forwards (F) := isUnitary_directSum (N := (R κ).largestParameter + 1) fun κ' => unitary κ' F
  exact (channelOfDegree_run (R κ).algorithm
    (fun F => (isUnitary_oracleOf F).either ((forwards F).either (forwards F).conjTranspose))
    ((degreeIn_oracleOf.mono (Nat.le_add_left _ _)).either (calls.either calls.conjTranspose))).apply
      (stateOfDegree_ket y)

end NoQuantumKEM
