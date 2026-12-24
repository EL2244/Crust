import Shared.Quantum.Programs.Classical

/-! # Anything can be done to a small register

A register with one qubit for each value can be put into any state, and so reflected about any state. One reflection prepares a state by
a unitary, and a few give any isometry. -/

noncomputable section
namespace EKEX
open Matrix Complexity Shared.Quantum
variable [Model] {α β C : Type} [Register α] [Register β] [Register C] {n : ℕ}

/-- The register has `n` values and one qubit for each. -/
structure OneHot (C : Type) [Register C] (n : ℕ) : Prop where
  card : Fintype.card C = n
  len : len C = n
  bit : ∀ c, IsProj fun d : C => decide (d = c)
  creates : ∀ u : Ket C, IsState u → Creates (2 ^ 21 * n) u

theorem exists_oneHot (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ (C : Type) (_ : Register C) (_ : ι ≃ C), OneHot C (Fintype.card ι) :=
  ⟨Hot ι, inferInstance, .refl ι, rfl, len_hot, fun c _ => .inl ⟨c, funext fun d => by
    by_cases same : d = c
    · subst same; exact (ite_eq_left rfl).trans (ite_eq_left (decide_eq_true rfl)).symm
    · exact (ite_eq_right same).trans (ite_eq_right (mt of_decide_eq_true same)).symm⟩, fun _ => creates_any⟩

namespace OneHot

theorem reflection (hot : OneHot C n) {d : Ket C} (ne : normSq d ≠ 0) :
    Runs (3 * 2 ^ 26 * n) fun _ => 1 - (2 / normSq d : ℂ) • ketbra d d := by
  have root : (√(normSq d))⁻¹ ^ 2 = (normSq d)⁻¹ := by rw [inv_pow, Real.sq_sqrt (normSq_nonneg d)]
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hot.card ▸ Fintype.card_pos
  refine ((hot.creates ((((√(normSq d))⁻¹ : ℝ) : ℂ) • d) ?_).reflection.mono (by rw [hot.len]; linarith)).congr fun _ => ?_
  · rw [IsState, normSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, root, inv_mul_cancel₀ ne]
  · rw [div_eq_mul_inv, ← Complex.ofReal_inv (normSq d), ← root]
    congr 1; ext a b
    simp only [Matrix.smul_apply, ketbra_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_pow]
    ring

/-- A unitary that takes a given value to a given real state. -/
theorem preparation (hot : OneHot C n) (start : C) {s : C → ℝ} (unit : ∑ c, s c ^ 2 = 1) :
    ∃ U : Op C, (Runs (3 * 2 ^ 26 * n) fun _ => U) ∧ U *ᵥ ket start = fun c => (s c : ℂ) := by
  rcases eq_or_ne (normSq (ket start - fun c => (s c : ℂ))) 0 with same | same
  · exact ⟨1, runs_one.mono (by positivity), (one_mulVec _).trans (sub_eq_zero.1 (normSq_eq_zero.1 same))⟩
  refine ⟨_, hot.reflection same, ?_⟩
  have length : (normSq (ket start - fun c => (s c : ℂ)) : ℂ) = 2 * braket (ket start - fun c => (s c : ℂ)) (ket start) := by
    rw [normSq_sub, show normSq (fun c => (s c : ℂ)) = 1 by simpa [normSq] using unit]
    simp; ring
  rw [sub_mulVec, one_mulVec, smul_mulVec, ketbra_mulVec, smul_smul, div_mul_eq_mul_div, ← length,
    div_self (Complex.ofReal_ne_zero.2 same), one_smul, sub_sub_cancel]

/-- A unitary that takes one orthonormal family to another, orthogonal to the first. -/
theorem exchange (hot : OneHot C n) {u v : α → Ket C} (hu : ∀ a b, braket (u a) (u b) = if a = b then 1 else 0)
    (hv : ∀ a b, braket (v a) (v b) = if a = b then 1 else 0) (apart : ∀ a b, braket (u a) (v b) = 0) (S : Finset α) :
    ∃ U : Op C, (Runs (S.card * (3 * 2 ^ 26 * n)) fun _ => U) ∧ ∀ a, U *ᵥ u a = if a ∈ S then v a else u a := by
  have apart' a b : braket (v a) (u b) = 0 := by rw [← star_braket, apart, star_zero]
  induction S using Finset.induction_on with
  | empty => exact ⟨1, runs_one.mono (by simp), by simp⟩
  | insert b S new ih =>
    obtain ⟨U, runs, ih⟩ := ih
    have length : normSq (u b - v b) = 2 := by
      norm_num [normSq_eq_re, braket_sub_left, braket_sub_right, hu, hv, apart, apart']
    refine ⟨_, (runs.andThen (hot.reflection (d := u b - v b) (by simp [length]))).mono ?_, fun a => ?_⟩
    · rw [Finset.card_insert_of_notMem new]; push_cast; linarith
    rw [← mulVec_mulVec, ih, sub_mulVec, one_mulVec, smul_mulVec, ketbra_mulVec, braket_sub_left, length]
    rcases eq_or_ne b a with rfl | ne
    · simp [new, hu, apart']
    · by_cases mem : a ∈ S <;> simp [mem, hu, hv, apart, apart', ne, ne.symm]

end OneHot

/-- **Every isometry between small registers has a small circuit.** -/
theorem runs_small {V : Matrix β α ℂ} (isometry : IsIsometry V) (few : Fintype.card α + Fintype.card β ≤ n) (hα : len α ≤ n) (hβ : len β ≤ n) :
    Runs (2 ^ 28 * n ^ 2) fun _ => V := by
  obtain ⟨C, _, e, hot⟩ := exists_oneHot (α ⊕ β)
  rw [Fintype.card_sum] at hot
  have embed {γ : Type} [Register γ] {f : γ → C} (injective : f.Injective) (short : len γ ≤ n) : Runs (152 * n ^ 2) fun _ => basisMap f := by
    refine (runs_injection (HasCirc.table f) (HasCirc.table _) (Function.leftInverse_invFun injective)).mono ?_
    have length := hot.len.trans_le few
    have forward : Fintype.card γ * (len γ + 2 * len C) ≤ n * (3 * n) :=
      Nat.mul_le_mul ((Fintype.card_le_of_injective f injective).trans (hot.card.trans_le few)) (by omega)
    have back : Fintype.card C * (len C + 2 * len γ) ≤ n * (3 * n) := Nat.mul_le_mul (hot.card.trans_le few) (by omega)
    have := Nat.le_self_pow two_ne_zero n
    norm_cast; linarith
  have left : (e ∘ Sum.inl).Injective := e.injective.comp Sum.inl_injective
  have right : (e ∘ Sum.inr).Injective := e.injective.comp Sum.inr_injective
  obtain ⟨U, runs, hU⟩ := hot.exchange (u := fun a => basisMap (e ∘ Sum.inl) *ᵥ ket a) (v := fun a => (basisMap (e ∘ Sum.inr) * V) *ᵥ ket a)
    (fun a b => by rw [(isIsometry_basisMap left).braket_mulVec, braket_ket_left, ket_apply])
    (fun a b => by rw [((isIsometry_basisMap right).mul isometry).braket_mulVec, braket_ket_left, ket_apply])
    (fun a b => by rw [basisMap_mulVec_ket, braket_ket_left]; simp [Matrix.mul_apply, basisMap_apply]) .univ
  refine ((embed right hβ).cancel (W := fun _ => V) (((embed left hα).andThen runs).congr fun _ => ext_ket fun a => by
    rw [← mulVec_mulVec, hU, ite_eq_left (Finset.mem_univ a)])).mono ?_
  have : (Fintype.card α * (Fintype.card α + Fintype.card β : ℕ) : ℝ) ≤ n * n := by exact_mod_cast Nat.mul_le_mul (by omega) few
  rw [Finset.card_univ]; linarith [sq_nonneg (n : ℝ)]

end EKEX
