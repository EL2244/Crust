import QuantumSponge.Iteration
import QuantumSponge.Worlds.Masks
import Shared.Quantum.Compressed.Cells

/-! # Writing one state into the registers of its path

A path has a register for the oracle's value and a compressed register for the simulator's inner part. The isometry `store`,
the paper's V, puts them into the uniform superposition of all pairs that give the path a chosen state. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Classical
open scoped Kronecker
variable {M Ω X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]

/-- A state that is not on file becomes the uniform superposition. At a leaf, the uniform superposition is projected away. -/
def prepare (leaf : Prop) : Matrix X (Option X) ℂ :=
  of fun w o => o.elim (uniformKet X w) fun s => ket s w - if leaf then (Fintype.card X : ℂ)⁻¹ else 0

theorem prepare_mulVec (leaf : Prop) (ζ : Ket (Option X)) : prepare leaf *ᵥ ζ = (fun w => ζ (some w)) +
    fun _ => ((√(Fintype.card X))⁻¹ : ℝ) * ζ none - (if leaf then (Fintype.card X : ℂ)⁻¹ else 0) * ∑ s, ζ (some s) := by
  funext w
  simp only [mulVec, dotProduct, Fintype.sum_option, prepare, of_apply, Option.elim, sub_mul, sum_sub_distrib, ← mul_sum,
    Pi.add_apply, uniformKet]
  rw [show ∑ s, ket s w * ζ (some s) = ζ (some w) by simp [ket_def]]
  ring

omit [DecidableEq X] in
theorem normSq_option (ζ : Ket (Option X)) : normSq ζ = ‖ζ none‖ ^ 2 + normSq fun w => ζ (some w) := Fintype.sum_option _

theorem normSq_prepare_le [Nonempty X] (leaf : Prop) {ζ : Ket (Option X)} (h : ζ none = 0 ∨ ∀ w, ζ (some w) = 0) :
    normSq (prepare leaf *ᵥ ζ) ≤ normSq ζ := by
  have pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [prepare_mulVec, normSq_option ζ]
  rcases h with h | h
  · refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    split_ifs
    · obtain ⟨c, hc⟩ : ∃ c : ℂ, ∑ s, ζ (some s) = Fintype.card X * c := ⟨_, (mul_div_cancel₀ _ (by simp)).symm⟩
      have shape : ((fun w => ζ (some w)) + fun _ : X => (((√(Fintype.card X))⁻¹ : ℝ) : ℂ) * ζ none -
          (Fintype.card X : ℂ)⁻¹ * ∑ s, ζ (some s)) = (fun w => ζ (some w)) - fun _ => c := by
        funext w; simp [h, hc, sub_eq_add_neg]
      have inner : braket (fun _ : X => c) (fun w => ζ (some w)) = braket (fun _ : X => c) fun _ => c := by
        simp only [braket_def]; rw [← mul_sum, ← mul_sum, hc]; simp
      rw [shape, normSq_sub, re_braket_comm, inner, ← normSq_eq_re]
      linarith [normSq_nonneg fun _ : X => c]
    · simp [normSq, h]
  · simp [normSq, h, mul_pow, Real.sq_sqrt pos.le]

namespace Iteration
variable (C : Iteration M Ω X G) {p : List M}

omit [DecidableEq X] in
theorem sum_setInner (F : X → ℝ) (v : G) :
    ∑ y, F (C.setInner y v) = Fintype.card G * ∑ s, if C.inner s = v then F s else 0 := by
  have swap : (fun c : X × G => (C.setInner c.1 c.2, C.inner c.1)).Involutive := fun c => by
    simp [C.setInner_setInner, C.setInner_inner, C.inner_setInner]
  have := swap.bijective.sum_comp fun c : X × G => if C.inner c.1 = v then F c.1 else 0
  simpa [Fintype.sum_prod_type, C.inner_setInner, mul_sum] using this

/-- The inner part by which the simulator can recognize the state `s` of the path `p`. -/
def label (p : List M) (s : X) : Option G := if C.Terminal p then none else some (C.inner s)

def store (p : List M) : Matrix (X × Option G) X ℂ :=
  (1 : Op X) ⊗ₖ compressValue G * of fun (c : X × G) s => if C.stateAt p c.1 c.2 = s then uniformKet G c.2 else 0

theorem store_mulVec (ζ : Ket X) (c : X × Option G) :
    (C.store p *ᵥ ζ) c = (compressValue G *ᵥ fun g => uniformKet G g * ζ (C.stateAt p c.1 g)) c.2 := by
  rw [store, ← mulVec_mulVec, one_kronecker_mulVec]
  congr 1
  funext g
  simp [mulVec, dotProduct]

theorem store_none (ζ : Ket X) (y : X) : (C.store p *ᵥ ζ) (y, none) = ((Fintype.card G : ℝ)⁻¹ : ℝ) * ∑ g, ζ (C.stateAt p y g) := by
  have square (g : G) : star (uniformKet G g) * uniformKet G g = ((Fintype.card G : ℝ)⁻¹ : ℝ) := by
    rw [uniformKet, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [store_mulVec, compressValue_mulVec, Option.elim, braket_def, ← mul_assoc, square, mul_sum]

theorem store_some (ζ : Ket X) (y : X) (g : G) :
    (C.store p *ᵥ ζ) (y, some g) = uniformKet G g * (ζ (C.stateAt p y g) - (C.store p *ᵥ ζ) (y, none)) := by
  simp only [store_mulVec, compressValue_mulVec, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- What `Ψ` writes into the registers of `p`, given the table's entry for `p`. -/
def cell (p : List M) (leaf : Prop) : Matrix (X × Option G) (Option X) ℂ := C.store p * prepare leaf

theorem cell_eq_mulVec (leaf : Prop) (c : X × Option G) (o : Option X) : C.cell p leaf c o = (C.store p *ᵥ fun w => prepare leaf w o) c :=
  rfl

theorem cell_of_not_leaf {leaf : Prop} (h : ¬leaf) (c : X × Option G) (s : X) : C.cell p leaf c (some s) = (C.store p *ᵥ ket s) c := by
  simp only [cell_eq_mulVec, prepare, of_apply, Option.elim, ite_eq_right h, sub_zero]

theorem cell_eq_sum (leaf : Prop) {leaf' : Prop} (h : ¬leaf') (c : X × Option G) (o : Option X) :
    C.cell p leaf c o = ∑ w, C.cell p leaf' c (some w) * prepare leaf w o := by
  simp only [C.cell_of_not_leaf h, mulVec_ket]
  rfl

variable [Inhabited G]

theorem isIsometry_store (hp : p ≠ []) : IsIsometry (C.store p) := isIsometry_of_normSq fun ζ => by
  have total : ∑ y, ∑ g, ‖ζ (C.stateAt p y g)‖ ^ 2 = Fintype.card G * normSq ζ := by
    by_cases terminal : C.Terminal p
    · simp [stateAt, hp, terminal, normSq, mul_sum]
    · simp only [stateAt, ite_eq_right hp, ite_eq_right terminal]
      rw [sum_comm, sum_congr rfl fun v _ => C.sum_setInner (‖ζ ·‖ ^ 2) v, ← mul_sum, sum_comm]
      simp [normSq]
  rw [normSq_eq_sum_fst]
  simp only [store_mulVec]
  refine (sum_congr rfl fun y _ => isIsometry_compressValue.normSq_mulVec _).trans ?_
  simp only [normSq, norm_mul, mul_pow, norm_uniformKet_sq, ← mul_sum] at total ⊢
  rw [total, inv_mul_cancel_left₀ (by simp)]

/-- A state in uniform superposition leaves the simulator's register empty. This is how it forgets. -/
theorem store_const (a : ℂ) (c : X × Option G) : (C.store p *ᵥ fun _ => a) c = a * ket none c.2 := by
  rw [store_mulVec, show (fun g => uniformKet G g * a) = a • uniformKet G from funext fun _ => mul_comm _ _, mulVec_smul,
    compressValue_mulVec_uniformKet]
  rfl

theorem cell_none (leaf : Prop) (c : X × Option G) : C.cell p leaf c none = ((√(Fintype.card X))⁻¹ : ℝ) * ket none c.2 :=
  C.store_const _ c

/-- Where the simulator's register is not empty, the projection at a leaf makes no difference. -/
theorem cell_mulVec_some (leaf : Prop) (ζ : Ket (Option X)) (y : X) (g : G) :
    (C.cell p leaf *ᵥ ζ) (y, some g) = (C.store p *ᵥ fun w => ζ (some w)) (y, some g) := by
  rw [cell, ← mulVec_mulVec, prepare_mulVec, mulVec_add, Pi.add_apply, store_const]
  simp [ket_def]

theorem cell_some_congr (leaf leaf' : Prop) (y : X) (g : G) (o : Option X) :
    C.cell p leaf (y, some g) o = C.cell p leaf' (y, some g) o := by
  simpa only [mulVec_ket] using (C.cell_mulVec_some (p := p) leaf (ket o) y g).trans (C.cell_mulVec_some leaf' (ket o) y g).symm

/-- There the oracle has the right outer part. -/
theorem exists_stateAt_of_cell_ne_zero {leaf : Prop} {y s : X} {g : G} (h : C.cell p leaf (y, some g) (some s) ≠ 0) :
    ∃ g, C.stateAt p y g = s := by
  by_contra none
  rw [C.cell_some_congr leaf False, C.cell_of_not_leaf id, store_some, store_none] at h
  simp [ket_of_ne (not_exists.1 none _)] at h

/-- After decompression, the registers of a path that is not a leaf give its state. -/
theorem stateAt_of_decompress {leaf : Prop} (inner : ¬leaf) {y s : X} {g : Option G}
    (h : (compression G *ᵥ fun g => C.cell p leaf (y, g) (some s)) g ≠ 0) : C.stateAt p y (g.getD default) = s := by
  simp only [C.cell_of_not_leaf inner, store_mulVec] at h
  change (compression G *ᵥ compressValue G *ᵥ _) g ≠ 0 at h
  rw [mulVec_mulVec, compressValue, ← Matrix.mul_assoc, compression_mul_self, Matrix.one_mul] at h
  obtain ⟨g', image, value⟩ := exists_ne_zero_of_mulVec_ne_zero h
  obtain rfl : g = some g' := by_contra fun ne => image (ite_eq_right ne)
  exact by_contra fun ne => right_ne_zero_of_mul value (ket_of_ne ne)

/-- The registers of a leaf are orthogonal to their initial state. -/
theorem sum_cell_leaf (hp : p ≠ []) {leaf : Prop} (h : leaf) (s : X) : ∑ y, C.cell p leaf (y, none) (some s) = 0 := by
  have : Nonempty X := ⟨s⟩
  have kept := (C.isIsometry_store hp).braket_mulVec (fun _ => 1) fun w => prepare leaf w (some s)
  simp only [braket_def, store_const, ← cell_eq_mulVec] at kept
  simpa [Fintype.sum_prod_type, Fintype.sum_option, prepare, h, ket_def] using kept

theorem normSq_cell_le [Nonempty X] (hp : p ≠ []) (leaf : Prop) {ζ : Ket (Option X)} (h : ζ none = 0 ∨ ∀ w, ζ (some w) = 0) :
    normSq (C.cell p leaf *ᵥ ζ) ≤ normSq ζ := by
  rw [cell, ← mulVec_mulVec, (C.isIsometry_store hp).normSq_mulVec]
  exact normSq_prepare_le leaf h

theorem prob_label (leaf : Prop) (ζ : Ket (Option X)) (v : G) : outcomeProb (C.cell p leaf *ᵥ ζ) (·.2 = some v) =
    (Fintype.card G : ℝ)⁻¹ * ∑ y, ‖ζ (some (C.stateAt p y v)) - (C.store p *ᵥ fun w => ζ (some w)) (y, none)‖ ^ 2 := by
  rw [outcomeProb_eq_sum_fst, mul_sum]
  refine sum_congr rfl fun y _ => (outcomeProb_single _ (some v)).trans ?_
  rw [cell_mulVec_some, store_some, norm_mul, mul_pow, norm_uniformKet_sq]

/-- **Lemma 9.4.** The register rarely shows an inner part that the state does not have, ... -/
theorem prob_false_label_le (hp : p ≠ []) (leaf : Prop) {ζ : Ket (Option X)} {v : G} (h : ∀ s, ζ (some s) ≠ 0 → C.label p s ≠ some v) :
    outcomeProb (C.cell p leaf *ᵥ ζ) (·.2 = some v) ≤ (Fintype.card G : ℝ)⁻¹ * normSq ζ := by
  rw [prob_label, normSq_option ζ, ← (C.isIsometry_store hp).normSq_mulVec, normSq_eq_sum_fst]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (sq_nonneg _) (sum_le_sum fun y _ => ?_)) (by positivity)
  by_cases terminal : C.Terminal p
  · refine le_trans (le_of_eq ?_) (normSq_nonneg _)
    simp [store_none, stateAt, hp, terminal]
  · have zero : ζ (some (C.stateAt p y v)) = 0 :=
      by_contra fun ne => h _ ne (by simp [label, stateAt, hp, terminal, C.inner_setInner])
    rw [zero, zero_sub, norm_neg, normSq_option]
    exact le_add_of_nonneg_right (normSq_nonneg _)

/-- ... and rarely fails to show the one that it has. -/
theorem prob_missing_label_le [Nonempty X] (hp : p ≠ []) (leaf : Prop) {ζ : Ket (Option X)} {v : G} (filed : ζ none = 0)
    (h : ∀ s, ζ (some s) ≠ 0 → C.inner s = v) (terminal : ¬C.Terminal p) :
    outcomeProb (C.cell p leaf *ᵥ ζ) (¬·.2 = some v) ≤ 2 * (Fintype.card G : ℝ)⁻¹ * normSq ζ := by
  have state (y g) : C.stateAt p y g = C.setInner y g := by simp [stateAt, hp, terminal]
  have each (y : X) : ζ (some (C.stateAt p y v)) - (C.store p *ᵥ fun w => ζ (some w)) (y, none) =
      ((1 - (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * ζ (some (C.setInner y v)) := by
    rw [store_none, sum_eq_single v (fun g _ ne => by_contra fun hg => ne (by rw [← h _ hg, state, C.inner_setInner])) (by simp), state]
    push_cast; ring
  have total : ∑ y, ‖ζ (some (C.setInner y v))‖ ^ 2 = Fintype.card G * normSq ζ := by
    rw [C.sum_setInner (fun s => ‖ζ (some s)‖ ^ 2), normSq_option, filed, norm_zero, zero_pow two_ne_zero, zero_add]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    by_cases zero : ζ (some s) = 0
    exacts [by simp [zero], ite_eq_left (h s zero)]
  have shown : outcomeProb (C.cell p leaf *ᵥ ζ) (·.2 = some v) = (1 - (Fintype.card G : ℝ)⁻¹) ^ 2 * normSq ζ := by
    simp only [prob_label, each, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sum, total]
    rw [mul_left_comm, inv_mul_cancel_left₀ (by simp)]
  linarith [outcomeProb_add_not (C.cell p leaf *ᵥ ζ) (·.2 = some v), C.normSq_cell_le hp leaf (.inl filed),
    mul_nonneg (sq_nonneg (Fintype.card G : ℝ)⁻¹) (normSq_nonneg ζ)]

end Iteration

end QuantumSponge
