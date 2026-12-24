import Shared.Quantum.Circuits.Wires

/-! # The named gates and gate sets -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
variable {ι : Type}

/-! ## Matrices on one qubit -/

theorem sum_oneQubit {R : Type} [AddCommMonoid R] (f : (Fin 1 → Bool) → R) :
    ∑ x, f x = f (fun _ => false) + f fun _ => true := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]; rfl

theorem oneQubit_mul (a b c d a' b' c' d' : ℂ) : oneQubit a b c d * oneQubit a' b' c' d' =
    oneQubit (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext y x
  rw [mul_apply, sum_oneQubit]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, hy, hx]

theorem conjTranspose_oneQubit (a b c d : ℂ) : (oneQubit a b c d)ᴴ = oneQubit (star a) (star c) (star b) (star d) := by
  ext y x; cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, hy, hx]

theorem smul_oneQubit (r a b c d : ℂ) : r • oneQubit a b c d = oneQubit (r * a) (r * b) (r * c) (r * d) := by
  ext y x; cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, hy, hx]

theorem oneBit_eq_iff (y x : Fin 1 → Bool) : y = x ↔ y 0 = x 0 :=
  ⟨fun h => congrFun h 0, fun h => funext fun i => by rwa [Subsingleton.elim i 0]⟩

theorem oneQubit_diagonal (a d : ℂ) : oneQubit a 0 0 d = diagonal fun x => if x 0 then d else a := by
  ext y x; cases hy : y 0 <;> cases hx : x 0 <;> simp [oneQubit, diagonal_apply, oneBit_eq_iff, hy, hx]

theorem oneQubit_one : oneQubit 1 0 0 1 = 1 := by simp [oneQubit_diagonal]

theorem invSqrtTwo_mul_self : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]; simp

/-! ## The gates -/

namespace QGate

/-- The inverse of a unitary gate. -/
@[reducible] def inv (g : QGate) : QGate := ⟨g.arity, g.matrixᴴ⟩

theorem not_matrix : QGate.not.matrix = basisMap fun x : Fin 1 → Bool => update x 0 (!x 0) :=
  congrArg basisMap (by funext x i; fin_cases i; rfl)

theorem cnot_matrix : cnot.matrix = basisMap fun x : Fin 2 → Bool => update x 1 (xor (x 1) (x 0)) :=
  congrArg basisMap (by funext x i; fin_cases i <;> rfl)

theorem toffoli_matrix : toffoli.matrix = basisMap fun x : Fin 3 → Bool => update x 2 (xor (x 2) (x 0 && x 1)) :=
  congrArg basisMap (by funext x i; fin_cases i <;> rfl)

theorem phase_matrix (θ : ℝ) :
    (phase θ).matrix = diagonal fun x : Fin 1 → Bool => if x 0 then Complex.exp (θ * Complex.I) else 1 :=
  oneQubit_diagonal _ _

theorem hadamard_mul_self : hadamard.matrix * hadamard.matrix = 1 := by
  change (_ • oneQubit 1 1 1 (-1)) * (_ • oneQubit 1 1 1 (-1)) = (1 : Op (Fin 1 → Bool))
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, invSqrtTwo_mul_self, oneQubit_mul, smul_oneQubit, ← oneQubit_one]
  norm_num

theorem conjTranspose_hadamard : hadamard.matrixᴴ = hadamard.matrix := by
  change (_ • oneQubit 1 1 1 (-1))ᴴ = _ • oneQubit 1 1 1 (-1)
  simp [conjTranspose_oneQubit]

theorem isUnitary_phase (θ : ℝ) : IsUnitary (phase θ).matrix := by
  rw [phase_matrix]
  exact isUnitary_diagonal fun x => by split_ifs; exacts [Complex.norm_exp_ofReal_mul_I θ, norm_one]

theorem inv_phase (θ : ℝ) : (phase θ).inv = phase (-θ) :=
  congrArg (QGate.mk 1) ((conjTranspose_oneQubit ..).trans (by simp [← Complex.exp_conj]))

end QGate

/-- One, two or three distinct qubits. -/
def wire₁ (i : ι) : Fin 1 ↪ ι := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

@[inherit_doc wire₁] def wire₂ (i j : ι) (h : i ≠ j) : Fin 2 ↪ ι :=
  ⟨![i, j], fun a b => by fin_cases a <;> fin_cases b <;> intro e <;> first | exact (h e).elim | exact (h e.symm).elim | rfl⟩

@[inherit_doc wire₁] def wire₃ (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ ι :=
  ⟨![i, j, k], fun a b => by
    fin_cases a <;> fin_cases b <;> intro e
    exacts [rfl, (hij e).elim, (hik e).elim, (hij e.symm).elim, rfl, (hjk e).elim, (hik e.symm).elim, (hjk e.symm).elim, rfl]⟩

@[simp] theorem wire₁_apply (i : ι) (a : Fin 1) : wire₁ i a = i := rfl
@[simp] theorem wire₂_zero (i j : ι) (h) : wire₂ i j h 0 = i := rfl
@[simp] theorem wire₂_one (i j : ι) (h) : wire₂ i j h 1 = j := rfl
@[simp] theorem wire₃_zero (i j k : ι) (h₁ h₂ h₃) : wire₃ i j k h₁ h₂ h₃ 0 = i := rfl
@[simp] theorem wire₃_one (i j k : ι) (h₁ h₂ h₃) : wire₃ i j k h₁ h₂ h₃ 1 = j := rfl
@[simp] theorem wire₃_two (i j k : ι) (h₁ h₂ h₃) : wire₃ i j k h₁ h₂ h₃ 2 = k := rfl

section
variable [Fintype ι] [DecidableEq ι]

theorem onWires_not (w : Fin 1 ↪ ι) : onWires w QGate.not.matrix = basisMap fun y => update y (w 0) (!y (w 0)) := by
  rw [QGate.not_matrix, onWires_basisMap]
  exact congrArg basisMap (funext fun y => overwrite_update w y _ _)

theorem onWires_cnot (w : Fin 2 ↪ ι) :
    onWires w QGate.cnot.matrix = basisMap fun y => update y (w 1) (xor (y (w 1)) (y (w 0))) := by
  rw [QGate.cnot_matrix, onWires_basisMap]
  exact congrArg basisMap (funext fun y => overwrite_update w y _ _)

theorem onWires_toffoli (w : Fin 3 ↪ ι) :
    onWires w QGate.toffoli.matrix = basisMap fun y => update y (w 2) (xor (y (w 2)) (y (w 0) && y (w 1))) := by
  rw [QGate.toffoli_matrix, onWires_basisMap]
  exact congrArg basisMap (funext fun y => overwrite_update w y _ _)

theorem conjTranspose_basisMap_of_involutive {κ : Type} [DecidableEq κ] {f : κ → κ} (h : Involutive f) :
    (basisMap f)ᴴ = basisMap f := conjTranspose_basisMap ⟨f, f, h, h⟩

theorem basisMap_mulVec_of_involutive {f : ι → ι} (h : Involutive f) (ψ : Ket ι) : basisMap f *ᵥ ψ = ψ ∘ f :=
  basisMap_equiv_mulVec ⟨f, f, h, h⟩ ψ

end

/-! ## Gate sets -/

/-- NOT, CNOT and Toffoli, the gates of classical reversible circuits. -/
def reversibleGates : Set QGate := {.not, .cnot, .toffoli}

/-- Every gate of the set is unitary. -/
def UnitaryGates (G : Set QGate) : Prop := ∀ g ∈ G, IsUnitary g.matrix

/-- Every gate of the set is unitary, and its inverse is in the set too. -/
structure InvertibleGates (G : Set QGate) : Prop where
  unitary : UnitaryGates G
  inv_mem : ∀ g ∈ G, g.inv ∈ G

theorem not_mem_reversibleGates : QGate.not ∈ reversibleGates := Or.inl rfl
theorem cnot_mem_reversibleGates : QGate.cnot ∈ reversibleGates := Or.inr (Or.inl rfl)
theorem toffoli_mem_reversibleGates : QGate.toffoli ∈ reversibleGates := Or.inr (Or.inr rfl)
theorem hadamard_mem_toffoliHadamard : QGate.hadamard ∈ toffoliHadamard := Or.inr (Or.inr (Or.inr rfl))

theorem reversibleGates_subset : reversibleGates ⊆ toffoliHadamard := fun _ => Or.imp_right (Or.imp_right Or.inl)

theorem toffoliHadamard_subset_standardGates : toffoliHadamard ⊆ standardGates := fun _ => Or.inl

/-- These four gates are unitary, and each is its own inverse. -/
theorem selfInverse_of_mem_toffoliHadamard {g : QGate} (h : g ∈ toffoliHadamard) :
    IsUnitary g.matrix ∧ g.matrixᴴ = g.matrix := by
  have perm {n : ℕ} {f : (Fin n → Bool) → Fin n → Bool} (hf : Involutive f) :
      IsUnitary (basisMap f) ∧ (basisMap f)ᴴ = basisMap f :=
    ⟨isIsometry_basisMap hf.injective, conjTranspose_basisMap_of_involutive hf⟩
  obtain rfl | rfl | rfl | rfl : g = .not ∨ g = .cnot ∨ g = .toffoli ∨ g = .hadamard := h
  · rw [QGate.not_matrix]; exact perm fun x => by simp
  · rw [QGate.cnot_matrix]; exact perm fun x => by simp
  · rw [QGate.toffoli_matrix]; exact perm fun x => by simp
  · exact ⟨(congrArg (· * _) QGate.conjTranspose_hadamard).trans QGate.hadamard_mul_self, QGate.conjTranspose_hadamard⟩

theorem invertibleGates_of_subset {G : Set QGate} (h : G ⊆ toffoliHadamard) : InvertibleGates G where
  unitary _ hg := (selfInverse_of_mem_toffoliHadamard (h hg)).1
  inv_mem g hg := by rwa [show g.inv = g from congrArg (QGate.mk _) (selfInverse_of_mem_toffoliHadamard (h hg)).2]

theorem invertibleGates_reversibleGates : InvertibleGates reversibleGates := invertibleGates_of_subset reversibleGates_subset

theorem invertibleGates_toffoliHadamard : InvertibleGates toffoliHadamard := invertibleGates_of_subset fun _ => id

theorem phase_mem_standardGates (k : ℤ) : QGate.phase (k * Real.pi / 4) ∈ standardGates := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ (q : ℤ) (r : ℕ), r < 8 ∧ k = 8 * q + r := ⟨k / 8, (k % 8).toNat, by omega, by omega⟩
  refine Or.inr ⟨⟨r, hr⟩, congrArg (fun z => QGate.mk 1 (oneQubit 1 0 0 z)) ?_⟩
  rw [← one_mul (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I q, ← Complex.exp_add]
  exact congrArg Complex.exp (by push_cast; ring)

theorem invertibleGates_standardGates : InvertibleGates standardGates where
  unitary := by
    rintro g (h | ⟨k, rfl⟩)
    exacts [invertibleGates_toffoliHadamard.unitary g h, QGate.isUnitary_phase _]
  inv_mem := by
    rintro g (h | ⟨k, rfl⟩)
    · exact Or.inl (invertibleGates_toffoliHadamard.inv_mem g h)
    · rw [QGate.inv_phase, show -((k : ℕ) * Real.pi / 4) = ((-(k : ℕ) : ℤ) : ℝ) * Real.pi / 4 by push_cast; ring]
      exact phase_mem_standardGates _

theorem invertibleGates_gatesOn (k : ℕ) : InvertibleGates (gatesOn k) :=
  ⟨fun _ h => h.2, fun _ h => ⟨h.1, IsIsometry.conjTranspose h.2⟩⟩

theorem gatesOn_mono {k l : ℕ} (h : k ≤ l) : gatesOn k ⊆ gatesOn l := fun _ hg => ⟨hg.1.trans h, hg.2⟩

theorem standardGates_subset_gatesOn : standardGates ⊆ gatesOn 3 := fun g h => by
  refine ⟨?_, invertibleGates_standardGates.unitary g h⟩
  rcases h with h | ⟨k, rfl⟩
  · obtain rfl | rfl | rfl | rfl : g = .not ∨ g = .cnot ∨ g = .toffoli ∨ g = .hadamard := h
    all_goals simp
  · simp

theorem toffoliHadamard_subset_gatesOn : toffoliHadamard ⊆ gatesOn 3 := fun _ h => standardGates_subset_gatesOn (Or.inl h)

theorem isGateSet_toffoliHadamard : IsGateSet toffoliHadamard :=
  ⟨(((Set.finite_singleton _).insert _).insert _).insert _, invertibleGates_toffoliHadamard.unitary, fun _ => id⟩

theorem isGateSet_standardGates : IsGateSet standardGates :=
  ⟨isGateSet_toffoliHadamard.finite.union (Set.finite_range _), invertibleGates_standardGates.unitary, fun _ => Or.inl⟩

end Shared.Quantum
