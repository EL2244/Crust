import CollisionMemory.Definitions
import CollisionMemory.Attained.Hits
import Shared.LinearAlgebra.Orthonormal
import Shared.Quantum.Compressed.Purified

/-!
# The algorithm of Brassard, Høyer and Tapp, in place

The algorithm has a position register, an answer register and a table. It fills the table with the values at some positions,
and then runs Grover's search for another position whose value is in the table. Each round erases its answer, so no further
memory is needed.
-/

noncomputable section
namespace CollisionMemory.Search
open Matrix Shared.Quantum Finset Function
open scoped Kronecker
variable {X Y W I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype W] [DecidableEq W]

/-- Exactly `q` queries to `f` turn the state `χ f` into `ψ f`, with no registers but these three. -/
def Turns (χ : (X → Y) → Ket ((X × Y) × W)) (q : ℕ) (ψ : (X → Y) → Ket ((X × Y) × W)) : Prop :=
  ∃ (first : Op ((X × Y) × W)) (step : ℕ → Op ((X × Y) × W)), IsUnitary first ∧ (∀ t, IsUnitary (step t)) ∧
    ∀ f, ψ f = evolve (fun s => step s * standardOracle f ⊗ₖ (1 : Op W)) q *ᵥ first *ᵥ χ f

/-- The positions are in the superposition `ψ`, each with the answer `answer x`, and the table is `table`. -/
def holding (ψ : Ket X) (answer : X → Y) (table : W) : Ket ((X × Y) × W) :=
  fun p => if p.1.2 = answer p.1.1 ∧ p.2 = table then ψ p.1.1 else 0

omit [DecidableEq X] [AddCommGroup Y] in
theorem sum_holding (ψ : Ket X) (answer : X → Y) (table : W) (g : (X × Y) × W → ℝ) :
    ∑ z, ‖holding ψ answer table z‖ ^ 2 * g z = ∑ x, ‖ψ x‖ ^ 2 * g ((x, answer x), table) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (answer x) (fun _ _ ne => by simp [holding, ne]) (by simp),
    sum_eq_single table (fun _ _ ne => by simp [holding, ne]) (by simp)]
  simp [holding]

namespace Turns
variable {q : ℕ} {χ ψ ψ' : (X → Y) → Ket ((X × Y) × W)}

theorem refl : Turns χ 0 χ := ⟨1, fun _ => 1, isUnitary_one, fun _ => isUnitary_one, fun _ => by simp⟩

theorem congr (h : Turns χ q ψ) (eq : ∀ f p, ψ f p = ψ' f p) : Turns χ q ψ' := funext₂ eq ▸ h

theorem step (h : Turns χ q ψ) {U : Op ((X × Y) × W)} (hU : IsUnitary U) :
    Turns χ (q + 1) fun f => (U * standardOracle f ⊗ₖ (1 : Op W)) *ᵥ ψ f := by
  obtain ⟨first, step, unit, unitary, eq⟩ := h
  refine ⟨first, fun t => if t < q then step t else U, unit, fun t => ?_, fun f => ?_⟩
  · beta_reduce
    split_ifs
    exacts [unitary t, hU]
  · simp only [evolve_succ_mulVec, lt_irrefl, ite_false, eq]
    exact congrArg (_ *ᵥ · *ᵥ first *ᵥ χ f) (evolve_congr fun s lt => by rw [ite_eq_left lt])

theorem unitary (h : Turns χ q ψ) {U : Op ((X × Y) × W)} (hU : IsUnitary U) : Turns χ q fun f => U *ᵥ ψ f := by
  obtain ⟨first, steps, unit, unitary, eq⟩ := h
  cases q with
  | zero => exact ⟨U * first, steps, hU.mul unit, unitary, fun f => by simp [eq, evolve]⟩
  | succ q =>
    exact (step (χ := χ) (q := q) ⟨first, steps, unit, unitary, fun _ => rfl⟩ (hU.mul (unitary q))).congr fun f p => by
      simp only [eq, evolve, mulVec_mulVec, Matrix.mul_assoc]

theorem trans {q' : ℕ} (h : Turns χ q ψ) (h' : Turns ψ q' ψ') : Turns χ (q + q') ψ' := by
  obtain ⟨first, steps, unit, unitary, eq⟩ := h'
  induction q' generalizing ψ' with
  | zero => exact (h.unitary unit).congr fun f p => by rw [eq, evolve_zero, one_mulVec]
  | succ q' ih => exact ((ih fun _ => rfl).step (unitary q')).congr fun f p => by rw [eq, evolve_succ_mulVec]

theorem involution (h : Turns χ q ψ) (σ : (X × Y) × W → (X × Y) × W) (hσ : Involutive σ) :
    Turns χ q fun f p => ψ f (σ p) :=
  (h.unitary (isIsometry_basisMap (hσ.toPerm σ).injective)).congr fun f p => by rw [basisMap_equiv_mulVec]; rfl

variable {φ : (X → Y) → Ket X} {answer : (X → Y) → X → Y} {table : (X → Y) → W}

theorem query (h : Turns χ q fun f => holding (φ f) (answer f) (table f)) :
    Turns χ (q + 1) fun f => holding (φ f) (answer f + f) (table f) :=
  (h.step isUnitary_one).congr fun f p => by
    simp only [Matrix.one_mul, kronecker_one_mulVec, standardOracle_mulVec, holding, sub_eq_iff_eq_add, Pi.add_apply]

theorem onPositions (h : Turns χ q fun f => holding (φ f) (0 : X → Y) (table f)) {U : Op X} (hU : IsUnitary U) :
    Turns χ q fun f => holding (U *ᵥ φ f) (0 : X → Y) (table f) :=
  (h.unitary (U := (U ⊗ₖ (1 : Op Y)) ⊗ₖ (1 : Op W)) ((hU.kronecker isUnitary_one).kronecker isUnitary_one)).congr fun f p => by
    simp only [kronecker_one_mulVec, holding, Pi.zero_apply]
    by_cases c : p.1.2 = 0 ∧ p.2 = table f
    · simp only [ite_eq_left c]
    · simp only [ite_eq_right c]
      exact congrFun (mulVec_zero U) _

/-- Two queries flip the sign of the marked positions: one to see the value, and one to erase it. -/
theorem mark (h : Turns χ q fun f => holding (φ f) (0 : X → Y) (table f)) (marked : (X × Y) × W → Prop) :
    Turns χ (q + 2) fun f =>
      holding (flipSign (proj fun x => marked ((x, f x), table f)) *ᵥ φ f) (0 : X → Y) (table f) := by
  classical
  have flipped : Turns χ (q + 1) fun f =>
      holding (flipSign (proj fun x => marked ((x, f x), table f)) *ᵥ φ f) (-f) (table f) := by
    refine ((h.query.unitary (isUnitary_flipSign (isProjection_proj marked))).involution
      (fun p => ((p.1.1, -p.1.2), p.2)) fun p => by simp).congr ?_
    rintro f ⟨⟨x, y⟩, w⟩
    simp only [flipSign_mulVec, Pi.sub_apply, Pi.smul_apply, proj_mulVec, holding, zero_add, Pi.neg_apply, neg_eq_iff_eq_neg]
    by_cases c : y = -f x ∧ w = table f
    · obtain ⟨rfl, rfl⟩ := c
      simp
    · simp [c]
  simpa only [neg_add_cancel] using flipped.query

end Turns

theorem exists_unitary_mulVec_ket (x : X) {ψ : Ket X} (unit : IsState ψ) : ∃ U : Op X, IsUnitary U ∧ U *ᵥ ket x = ψ := by
  obtain ⟨U, mem, column⟩ := exists_unitary_col_eq ((braket_eq_dotProduct ψ ψ).symm.trans unit.braket_self) x
  exact ⟨U, isUnitary_iff_mem.2 mem, (mulVec_ket U x).trans column⟩

/-- Between searches, the position register holds `x₀` and the answer register is blank. -/
def resting (x₀ : X) (table : W) : Ket ((X × Y) × W) := holding (ket x₀) 0 table

omit [Fintype X] [Fintype Y] [Fintype W] in
theorem resting_eq (x₀ : X) (table : W) : resting x₀ table = ket ((x₀, (0 : Y)), table) := by
  ext ⟨⟨x, y⟩, w⟩
  by_cases here : x = x₀ <;> simp [resting, holding, ket_def, here]

theorem isState_resting (x₀ : X) (table : W) : IsState (resting (Y := Y) x₀ table) := by
  rw [resting_eq]
  exact isState_ket _

/-- The position lies in `R`, and the answer occurs in the table. -/
def Hit (R : Finset X) (z : (X × Y) × (I → Y)) : Prop := z.1.1 ∈ R ∧ ∃ i, z.2 i = z.1.2

/-- The pair that a hit reveals, if cell `i` of the table holds the value at `pos i`. -/
def found [Nonempty I] (pos : I → X) (z : (X × Y) × (I → Y)) : X × X := (pos (invFun z.2 z.1.2), z.1.1)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem Hit.isCollision [Nonempty I] {R : Finset X} {pos : I → X} {f : X → Y} {x : X} (h : Hit R ((x, f x), f ∘ pos))
    (apart : ∀ i, pos i ∉ R) : IsCollision f (found pos ((x, f x), f ∘ pos)) :=
  ⟨(ne_of_mem_of_not_mem h.1 (apart _)).symm, invFun_eq h.2⟩

variable [Fintype I] [DecidableEq I]

/-- Filling the table takes one query for each cell. -/
theorem turns_table (x₀ : X) (pos : I → X) :
    Turns (fun _ : X → Y => resting x₀ (0 : I → Y)) (Fintype.card I) fun f => resting x₀ (f ∘ pos) := by
  suffices some : ∀ (s : Finset I) (ψ : Ket X), IsState ψ → Turns (fun _ : X → Y => resting x₀ (0 : I → Y)) s.card
      fun f => holding ψ (0 : X → Y) fun i => if i ∈ s then f (pos i) else 0 from
    (some univ _ (isState_ket x₀)).congr fun f p => by simp only [mem_univ, ite_true]; rfl
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro ψ unit
    obtain ⟨U, hU, rfl⟩ := exists_unitary_mulVec_ket x₀ unit
    exact Turns.onPositions (φ := fun _ => ket x₀) (table := fun _ => 0) .refl hU
  | insert a s fresh ih =>
    intro ψ unit
    obtain ⟨U, hU, rfl⟩ := exists_unitary_mulVec_ket (pos a) unit
    rw [card_insert_of_notMem fresh]
    refine Turns.onPositions (φ := fun _ => ket (pos a)) ?_ hU
    refine ((ih _ (isState_ket (pos a))).query.involution (fun p => ((p.1.1, p.2 a), update p.2 a p.1.2))
      fun p => by simp).congr ?_
    rintro f ⟨⟨x, y⟩, w⟩
    by_cases here : x = pos a
    · refine if_congr ?_ rfl rfl
      simp only [here, zero_add, Pi.zero_apply, update_eq_iff, ite_eq_right fresh]
      rw [funext_iff]
      refine ⟨fun ⟨cell, blank, rest⟩ => ⟨blank, fun t => ?_⟩, fun ⟨blank, all⟩ => ⟨by simp [all], blank, fun t ne => ?_⟩⟩
      · by_cases eq : t = a
        · simp [eq, cell]
        · simp [eq, rest t eq]
      · simp [all, ne]
    · simp [holding, ket_def, here]

/-- **The search.** With `s` values in the table, `2 √(N/s)` queries find a hit in `R` with constant probability. -/
theorem exists_search [Nonempty I] (x₀ : X) {pos : I → X} {R : Finset X} (injective : Injective pos) (apart : ∀ i, pos i ∉ R)
    (small : Fintype.card I ≤ Fintype.card Y) (large : Fintype.card Y ≤ 2 * (R.card * Fintype.card I)) :
    ∃ (q : ℕ) (φ : (X → Y) → Ket X), q ≤ 2 * √(Fintype.card Y / Fintype.card I) ∧ (∀ f, IsState (φ f)) ∧
      Turns (fun f => resting x₀ (f ∘ pos)) q (fun f => holding (φ f) f (f ∘ pos)) ∧
      1 / 10000 ≤ (unif (X → Y)).ex fun f => outcomeProb (φ f) fun x => Hit R ((x, f x), f ∘ pos) := by
  have nonempty : R.Nonempty :=
    card_pos.1 (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le large)))
  have size : (univ.image pos).card = Fintype.card I := card_image_of_injective _ injective
  obtain ⟨n, θ, few, angle, success⟩ := exists_rounds_of_table (Y := Y) (T := univ.image pos)
    (fun x hx mem => by obtain ⟨i, -, rfl⟩ := mem_image.1 mem; exact apart i hx) (size ▸ small) (size ▸ large) nonempty
  let ψ := lawKet (unifOn R nonempty)
  have unit : IsState ψ := isState_lawKet _
  have mirror : IsUnitary (-flipSign (ketbra ψ ψ)) :=
    (isUnitary_flipSign (.of_isHermitian (conjTranspose_ketbra _ _)
      (by rw [mul_ketbra, ketbra_mulVec, unit.braket_self, one_smul]))).neg
  let φ (n : ℕ) (f : X → Y) := groverIterate (ketbra ψ ψ) (proj fun x => Hit R ((x, f x), f ∘ pos)) ^ n *ᵥ ψ
  have rounds (n : ℕ) :
      Turns (fun f : X → Y => resting x₀ (f ∘ pos)) (2 * n) fun f => holding (φ n f) (0 : X → Y) (f ∘ pos) := by
    induction n with
    | zero =>
      obtain ⟨U, hU, eq⟩ := exists_unitary_mulVec_ket x₀ unit
      exact (Turns.onPositions (φ := fun _ => ket x₀) (table := (· ∘ pos)) .refl hU).congr fun f p => by
        simp only [φ, pow_zero, one_mulVec, eq]
    | succ n ih =>
      refine ((ih.mark (Hit R)).onPositions mirror).congr fun f p => ?_
      simp only [φ, pow_succ', mulVec_mulVec, groverIterate, Matrix.mul_assoc]
  have one_le : 1 ≤ √(Fintype.card Y / Fintype.card I) :=
    Real.one_le_sqrt.2 ((one_le_div (Nat.cast_pos.2 Fintype.card_pos)).2 (Nat.cast_le.2 small))
  refine ⟨2 * n + 1, φ n, by rw [size] at few; push_cast; linarith,
    fun f => ((mirror.mul (isUnitary_flipSign (isProjection_proj _))).pow n).isState_mulVec unit,
    by simpa only [zero_add] using (rounds n).query, success.trans_eq (Law.ex_congr _ fun f => ?_)⟩
  rw [outcomeProb_eq_normSq]
  refine (normSq_amplified (isProjection_proj _) unit ?_ n).symm
  classical
  rw [← outcomeProb_eq_normSq, ← angle, outcomeProb_eq, Law.pr_eq, Law.ex_eq_sum_mass]
  simp [ψ, norm_lawKet_sq, Hit]

end CollisionMemory.Search
