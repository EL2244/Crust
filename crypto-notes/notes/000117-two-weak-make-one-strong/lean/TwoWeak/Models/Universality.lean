import TwoWeak.Unitaries.Poincare
import Shared.Complexity.Circuit.PPoly
import Shared.Quantum.Circuits.Control
import Shared.Quantum.Circuits.GateSets
import Shared.Quantum.Circuits.Phases

/-!
# Every unitary has a circuit

Rotations in the plane of two basis vectors clear the entries of a unitary, one after the other. Such a rotation is a gate on one
qubit that acts only if the other qubits are zero, up to a renaming of the basis vectors. So two-qubit gates are universal, and
exactly so.
-/

noncomputable section
namespace TwoWeak.Models
open Complexity Function Matrix Shared.Quantum
variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-! ## Rotations generate the unitary group -/

/-- `M` on the image of the isometry `E`, and the identity on its complement. -/
def within (E : Matrix X R ℂ) (M : Op R) : Op X := 1 + E * (M - 1) * Eᴴ

theorem isUnitary_within {E : Matrix X R ℂ} {M : Op R} (hE : IsIsometry E) (hM : IsUnitary M) : IsUnitary (within E M) := by
  have middle : (Mᴴ - 1) + (M - 1) + (Mᴴ - 1) * (M - 1) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, hM.conjTranspose_mul]; simp
  have cross : E * (Mᴴ - 1) * Eᴴ * (E * (M - 1) * Eᴴ) = E * ((Mᴴ - 1) * (M - 1)) * Eᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ E, hE.conjTranspose_mul, Matrix.one_mul]
  have adjoint : (within E M)ᴴ = within E Mᴴ := by simp [within, Matrix.mul_assoc]
  rw [IsUnitary, IsIsometry, adjoint, within, within, add_mul, mul_add, mul_add, cross, one_mul, one_mul, mul_one, add_assoc,
    add_eq_left, ← add_assoc, add_comm (E * (M - 1) * Eᴴ), ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add,
    ← Matrix.mul_add, middle, Matrix.mul_zero, Matrix.zero_mul]

theorem within_mul_left {V : Op X} (hV : IsUnitary V) (E : Matrix X R ℂ) (M : Op R) :
    within (V * E) M = V * within E M * Vᴴ := by
  simp only [within, mul_add, add_mul, mul_one, hV.mul_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]

theorem within_mul_right {A : Op R} (hA : IsUnitary A) (E : Matrix X R ℂ) (M : Op R) :
    within (E * A) M = within E (A * M * Aᴴ) := by
  rw [within, within, ← hA.mul_conjTranspose]
  simp only [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hA.mul_conjTranspose, Matrix.one_mul]
  rw [← Matrix.mul_assoc A Aᴴ, hA.mul_conjTranspose, Matrix.one_mul]

theorem within_mulVec (e : R ↪ X) (M : Op R) (v : Ket X) :
    (∀ r, (within (basisMap e) M *ᵥ v) (e r) = (M *ᵥ (v ∘ e)) r) ∧ ∀ x ∉ Set.range e, (within (basisMap e) M *ᵥ v) x = v x := by
  have back : (basisMap e)ᴴ *ᵥ v = v ∘ e := by ext r; simp [mulVec, dotProduct, basisMap_apply]
  simp only [within, add_mulVec, one_mulVec, ← mulVec_mulVec, back, Pi.add_apply]
  refine ⟨fun r => ?_, fun x outside => ?_⟩
  · rw [basisMap_mulVec_image e.injective, sub_mulVec, one_mulVec]; simp
  · have : ∀ r, x ≠ e r := fun r same => outside ⟨r, same.symm⟩
    simp [mulVec, dotProduct, basisMap_apply, this]

/-- `W` fixes the basis vectors outside `S`. -/
def FixesOutside (S : Finset X) (W : Op X) : Prop := ∀ x ∉ S, W *ᵥ ket x = ket x

/-- The two points `i` and `j`, as the two values of one bit. -/
def plane {i j : X} (ne : i ≠ j) : (Fin 1 → Bool) ↪ X :=
  ⟨fun b => if b 0 then j else i, fun b c same => funext fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    cases hb : b 0 <;> cases hc : c 0 <;> simp_all⟩

omit [Fintype X] [DecidableEq X] in
theorem plane_apply {i j : X} (ne : i ≠ j) (b : Fin 1 → Bool) : plane ne b = if b 0 then j else i := rfl

theorem sum_bit (f : (Fin 1 → Bool) → ℂ) : ∑ b, f b = f (fun _ => false) + f fun _ => true := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]; rfl

theorem within_plane {i j : X} (ne : i ≠ j) (a b c d : ℂ) (v : Ket X) (x : X) :
    (within (basisMap (plane ne)) (oneQubit a b c d) *ᵥ v) x =
      if x = i then a * v i + b * v j else if x = j then c * v i + d * v j else v x := by
  obtain ⟨inside, outside⟩ := within_mulVec (plane ne) (oneQubit a b c d) v
  split_ifs with first second
  · subst first
    exact (inside fun _ => false).trans (by simp [mulVec, dotProduct, sum_bit, oneQubit, plane_apply])
  · subst second
    exact (inside fun _ => true).trans (by simp [mulVec, dotProduct, sum_bit, oneQubit, plane_apply])
  · refine outside x ?_
    rintro ⟨bit, rfl⟩
    cases h : bit 0 <;> simp [plane_apply, h] at first second

theorem isUnitary_oneQubit {a b c d : ℂ} (first : star a * a + star c * c = 1) (second : star b * b + star d * d = 1)
    (cross : star a * b + star c * d = 0) : IsUnitary (oneQubit a b c d) := by
  have cross' : star b * a + star d * c = 0 := by simpa [mul_comm] using congrArg star cross
  ext y x
  have same : y = x ↔ y 0 = x 0 := by simp [funext_iff, Fin.forall_fin_one]
  cases hy : y 0 <;> cases hx : x 0 <;> simp_all [mul_apply, sum_bit, oneQubit, one_apply]

section Generate
variable [Nontrivial X] {P : Op X → Prop} (mul : ∀ U V, P U → P V → P (U * V))
  (rotation : ∀ (e : (Fin 1 → Bool) ↪ X) M, IsUnitary M → P (within (basisMap e) M))
include mul rotation

/-- Rotations take a state to a basis vector. -/
theorem exists_clearing (i : X) (T : Finset X) : i ∉ T → ∀ v : Ket X, IsState v → (∀ x ∉ insert i T, v x = 0) →
    ∃ W, IsUnitary W ∧ P W ∧ FixesOutside (insert i T) W ∧ W *ᵥ v = ket i := by
  have turn {j : X} (ne : i ≠ j) {a b c d : ℂ} (unitary : IsUnitary (oneQubit a b c d)) :
      IsUnitary (within (basisMap (plane ne)) (oneQubit a b c d)) ∧ P (within (basisMap (plane ne)) (oneQubit a b c d)) :=
    ⟨isUnitary_within (isIsometry_basisMap (plane ne).injective) unitary, rotation _ _ unitary⟩
  induction T using Finset.induction_on with
  | empty =>
    intro _ v unit zero
    obtain ⟨j, ne⟩ := exists_ne i
    have one : star (v i) * v i = 1 := by
      rw [← unit.braket_self, braket_def, Finset.sum_eq_single i (fun x _ h => by simp [zero x (by simpa)]) (by simp)]
    obtain ⟨unitary, good⟩ := turn ne.symm (isUnitary_oneQubit (a := star (v i)) (b := 0) (c := 0) (d := 1)
      (by simpa [mul_comm] using one) (by simp) (by simp))
    refine ⟨_, unitary, good, fun x outside => funext fun y => ?_, funext fun y => ?_⟩
    · have : i ≠ x := by rintro rfl; simp at outside
      rw [within_plane]
      split_ifs with h h' <;> simp_all [ket_apply]
    · rw [within_plane]
      split_ifs with h h'
      · simpa [h] using one
      · simp [ket_apply, h', ne, zero j (by simpa)]
      · simp [ket_apply, h, zero y (by simpa)]
  | insert j T new ih =>
    intro outside v unit zero
    have ne : i ≠ j := by rintro rfl; simp at outside
    have outside' : i ∉ T := fun h => outside (Finset.mem_insert_of_mem h)
    obtain ⟨G, unitary, good, fixes, clears, keeps⟩ : ∃ G, IsUnitary G ∧ P G ∧ FixesOutside {i, j} G ∧ (G *ᵥ v) j = 0 ∧
        ∀ x, x ≠ i → x ≠ j → (G *ᵥ v) x = v x := by
      have shape {a b c d : ℂ} (unitary : IsUnitary (oneQubit a b c d)) (clears : c * v i + d * v j = 0) :
          ∃ G, IsUnitary G ∧ P G ∧ FixesOutside {i, j} G ∧ (G *ᵥ v) j = 0 ∧ ∀ x, x ≠ i → x ≠ j → (G *ᵥ v) x = v x := by
        refine ⟨_, (turn ne unitary).1, (turn ne unitary).2, fun x far => funext fun y => ?_, ?_, fun x hi hj => ?_⟩
        · have : i ≠ x ∧ j ≠ x := by constructor <;> rintro rfl <;> simp at far
          rw [within_plane]
          split_ifs with h h' <;> simp_all [ket_apply]
        · rw [within_plane, ite_eq_right ne.symm, ite_eq_left rfl, clears]
        · rw [within_plane, ite_eq_right hi, ite_eq_right hj]
      by_cases already : v j = 0
      · exact shape (isUnitary_oneQubit (a := 1) (b := 0) (c := 0) (d := 1) (by simp) (by simp) (by simp)) (by simp [already])
      · obtain ⟨r, real, pos, square⟩ : ∃ r : ℂ, star r = r ∧ r ≠ 0 ∧ r * r = star (v i) * v i + star (v j) * v j := by
          have pos : 0 < ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by positivity
          refine ⟨(√(‖v i‖ ^ 2 + ‖v j‖ ^ 2) : ℝ), Complex.conj_ofReal _, by simpa using (Real.sqrt_pos.2 pos).ne', ?_⟩
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt pos.le]
          simp [Complex.conj_mul']
        refine shape (isUnitary_oneQubit (a := star (v i) / r) (b := star (v j) / r) (c := -v j / r) (d := v i / r) ?_ ?_ ?_) ?_
        all_goals (try simp only [star_div₀, star_star, star_neg, real]); field_simp
        · linear_combination -square
        · linear_combination -square
        · ring
        · ring
    obtain ⟨W, unitary', good', fixes', takes⟩ := ih outside' (G *ᵥ v) (unitary.isState_mulVec unit) fun x far => by
      obtain rfl | hj := eq_or_ne x j
      · exact clears
      · rw [keeps x (by rintro rfl; simp at far) hj]
        exact zero x (by simp_all)
    refine ⟨W * G, unitary'.mul unitary, mul _ _ good' good, fun x far => ?_, by rw [← mulVec_mulVec, takes]⟩
    rw [← mulVec_mulVec, fixes x (by simp_all), fixes' x (by simp_all)]

/-- Rotations generate the unitary group. -/
theorem of_rotations (inverse : ∀ U, P U → P Uᴴ) {U : Op X} (unitary : IsUnitary U) : P U := by
  suffices ∀ (S : Finset X) (U : Op X), IsUnitary U → FixesOutside S U → P U from this .univ U unitary (by simp [FixesOutside])
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro U _ fixes
    obtain ⟨i, j, ne⟩ := exists_pair_ne X
    have : U = within (basisMap (plane ne)) 1 := ext_ket fun x => by rw [fixes x (by simp)]; simp [within, -mulVec_ket]
    exact this ▸ rotation _ _ isUnitary_one
  | insert i T new ih =>
    intro U unitary fixes
    obtain ⟨W, unitary', good, fixes', takes⟩ := exists_clearing mul rotation i T new (U *ᵥ ket i)
      (unitary.isState_mulVec (isState_ket i)) fun x far => by
        rw [← braket_ket_left x (U *ᵥ ket i), ← fixes x far, unitary.braket_mulVec, braket_ket_left]
        exact ket_of_ne (by rintro rfl; simp at far)
    have rest := ih (W * U) (unitary'.mul unitary) fun x far => by
      obtain rfl | ne := eq_or_ne x i
      · rw [← mulVec_mulVec, takes]
      · rw [← mulVec_mulVec, fixes x (by simp_all), fixes' x (by simp_all)]
    have := mul _ _ (inverse _ good) rest
    rwa [← Matrix.mul_assoc, unitary'.conjTranspose_mul, Matrix.one_mul] at this

end Generate

/-! ## Rotations have circuits -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Some circuit of two-qubit gates applies `U` exactly, and returns its ancillas to |0⟩. -/
def HasCircuit (U : Op (ι → Bool)) : Prop := ∃ c, Implementable (gatesOn 2) U c c c

theorem HasCircuit.of_implementable {U : Op (ι → Bool)} {s a d : ℕ} (h : Implementable (standardGates ∪ gatesOn 2) U s a d) :
    HasCircuit U := by
  have expresses : Expresses (gatesOn 2) (standardGates ∪ gatesOn 2) 19 := by
    rintro g (standard | small)
    exacts [expresses_standardGates_gatesOn_two g standard, (IsProductOf.of_mem small).mono (by omega)]
  exact ⟨19 * s + a, (h.translate expresses).mono (by omega) (by omega) (by omega)⟩

theorem HasCircuit.mul {U V : Op (ι → Bool)} : HasCircuit U → HasCircuit V → HasCircuit (U * V)
  | ⟨c, h⟩, ⟨c', h'⟩ => ⟨c + c', (h.mul h').mono le_rfl (by omega) le_rfl⟩

theorem HasCircuit.conjTranspose {U : Op (ι → Bool)} : HasCircuit U → HasCircuit Uᴴ
  | ⟨c, h⟩ => ⟨c, h.conjTranspose (invertibleGates_gatesOn 2)⟩

theorem hasCircuit_rotation (i : ι) (e : (Fin 1 → Bool) ↪ (ι → Bool)) {M : Op (Fin 1 → Bool)} (unitary : IsUnitary M) :
    HasCircuit (within (basisMap e) M) := by
  have classical : toffoliHadamard ⊆ standardGates ∪ gatesOn 2 := toffoliHadamard_subset_standardGates.trans Set.subset_union_left
  have : IsStarNormal M := ⟨unitary.conjTranspose_mul.trans unitary.mul_conjTranspose.symm⟩
  obtain ⟨⟨A, hA⟩, d, diagonalizes⟩ := Poincare.exists_diagonal M
  replace hA := isUnitary_iff_mem.2 hA
  have phases : IsUnitary (diagonal d) := diagonalizes ▸ (hA.conjTranspose.mul unitary).mul hA
  obtain rfl : M = A * diagonal d * Aᴴ := by
    simp only [← diagonalizes, ← Matrix.mul_assoc, hA.mul_conjTranspose, Matrix.one_mul]
    rw [Matrix.mul_assoc, hA.mul_conjTranspose, Matrix.mul_one]
  -- After a renaming of the basis vectors, the plane is that of qubit `i`, with zeros elsewhere.
  let axis (b : Fin 1 → Bool) : ι → Bool := overwrite (wire₁ i) b fun _ => false
  have injective : Injective axis := fun b c same => by simpa [axis] using congrArg (· ∘ wire₁ i) same
  obtain ⟨σ, renames⟩ := Equiv.Perm.exists_extending_pair (f := axis) (g := e) injective e.injective
  have moves : basisMap axis * A = onWires (wire₁ i) A * basisMap axis := by
    ext y b
    rw [mul_basisMap, submatrix_apply, id]
    by_cases agree : ∀ k, k ∉ Set.range (wire₁ i) → y k = axis b k
    · have : y = axis (y ∘ wire₁ i) :=
        (eq_overwrite_iff ..).2 ⟨fun k far => (agree k far).trans (overwrite_of_notMem _ _ _ far), rfl⟩
      rw [onWires_of_agree _ _ agree, overwrite_comp]
      exact (congrArg _ this).trans (basisMap_mulVec_image injective (fun c => A c b) _)
    · rw [onWires_of_not_agree _ _ agree]
      rw [mul_apply]
      refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left (ite_eq_right ?_) _
      rintro rfl
      exact agree fun k far => (overwrite_of_notMem _ _ _ far).trans (overwrite_of_notMem _ b (fun _ => false) far).symm
  have relabel : HasCircuit (basisMap σ) :=
    .of_implementable (implementable_inPlace classical (.table σ) (.table σ.symm) σ.symm_apply_apply)
  have gate : HasCircuit (onWires (wire₁ i) A) := ⟨1, (implementable_gatesOn hA (by simp)).onWires _⟩
  -- The phases depend on two bits: whether the basis vector is in the plane, and qubit `i`.
  let read (y : ι → Bool) : Unit ⊕ Fin 1 → Bool := Sum.elim (fun _ => y ∈ Set.range axis) (y ∘ wire₁ i)
  let phase (z : Unit ⊕ Fin 1 → Bool) : ℂ := if z (.inl ()) then d (z ∘ .inr) else 1
  have size (b) : ‖d b‖ = 1 := by
    have := congrFun₂ phases.conjTranspose_mul b b
    simp only [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at this
    have := congrArg norm this
    simp only [norm_mul, Pi.star_apply, norm_star, norm_one] at this
    nlinarith [norm_nonneg (d b)]
  have conditional : HasCircuit (diagonal fun y => phase (read y)) := .of_implementable <|
    ((implementable_gatesOn (k := 2) (a := 0) (isUnitary_diagonal fun z => by dsimp only [phase]; split_ifs <;> simp [size])
      (by simp)).of_subset Set.subset_union_right).diagonal_comp classical (.table read)
  have same : within (basisMap axis) (diagonal d) = diagonal fun y => phase (read y) := by
    refine Matrix.ext_of_mulVec_single fun x => funext fun y => ?_
    obtain ⟨inside, outside⟩ := within_mulVec ⟨axis, injective⟩ (diagonal d) (Pi.single x 1)
    by_cases there : y ∈ Set.range axis
    · obtain ⟨b, rfl⟩ := there
      have : phase (read (axis b)) = d b := (ite_eq_left (decide_eq_true ⟨b, rfl⟩)).trans (congrArg d (overwrite_comp (wire₁ i) b fun _ => false))
      exact (inside b).trans (by rw [mulVec_diagonal, mulVec_diagonal, this]; rfl)
    · have : phase (read y) = 1 := ite_eq_right (by simpa only [read, Sum.elim_inl, decide_eq_true_eq])
      exact (outside y there).trans (by rw [mulVec_diagonal, this, one_mul])
  have renamed : basisMap e = basisMap σ * basisMap axis := by
    rw [basisMap_mul_basisMap]; exact congrArg basisMap (funext fun b => (renames b).symm)
  rw [renamed, within_mul_left (isIsometry_basisMap σ.injective), ← within_mul_right hA, moves, within_mul_left (hA.onWires _),
    same]
  exact (relabel.mul ((gate.mul conditional).mul gate.conjTranspose)).mul relabel.conjTranspose

/-- **Two-qubit gates are universal.** -/
theorem hasCircuit_of_isUnitary {U : Op (ι → Bool)} (unitary : IsUnitary U) : HasCircuit U := by
  obtain empty | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, implementable_gatesOn unitary (by simp)⟩
  · have : Nonempty ι := ⟨i⟩
    exact of_rotations (fun _ _ => .mul) (fun e _ => hasCircuit_rotation i e) (fun _ => .conjTranspose) unitary

end TwoWeak.Models
