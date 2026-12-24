import EKEM.Background.Parameters
import Shared.LinearAlgebra.Subspaces

/-! # The coordinates `(x, z)` of a word -/

noncomputable section
namespace EKEM
open Matrix Module Finset

theorem div_two (x : F) : x / 2 = 19 * x := by
  rw [div_eq_iff (by decide)]
  linear_combination (-x) * (by decide : (37 : F) = 0)

theorem isLinear_xPart : IsLinearMap F xPart := by
  constructor <;> refine fun _ _ => funext (Fin.addCases (Fin.addCases (fun i => ?_) fun i => ?_) fun i => ?_) <;>
    simp only [xPart, Pi.add_apply, Pi.smul_apply, Fin.append_left, Fin.append_right, div_two,
      positions, block₁, block₂,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem isLinear_zPart : IsLinearMap F zPart := by
  constructor <;> refine fun _ _ => funext (Fin.addCases (Fin.addCases (fun i => ?_) fun i => ?_) fun i => ?_) <;>
    simp only [zPart, Pi.add_apply, Pi.smul_apply, Fin.append_left, Fin.append_right, positions, block₁, block₂,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

section
variable (c c' : Word) (a : F)

@[simp] theorem xPart_add : xPart (c + c') = xPart c + xPart c' := isLinear_xPart.map_add c c'
@[simp] theorem zPart_add : zPart (c + c') = zPart c + zPart c' := isLinear_zPart.map_add c c'
@[simp] theorem xPart_smul : xPart (a • c) = a • xPart c := isLinear_xPart.map_smul a c
@[simp] theorem zPart_smul : zPart (a • c) = a • zPart c := isLinear_zPart.map_smul a c
@[simp] theorem xPart_zero : xPart 0 = 0 := map_zero (isLinear_xPart.mk' _)
@[simp] theorem zPart_zero : zPart 0 = 0 := map_zero (isLinear_zPart.mk' _)
@[simp] theorem xPart_sub : xPart (c - c') = xPart c - xPart c' := map_sub (isLinear_xPart.mk' _) c c'
@[simp] theorem zPart_sub : zPart (c - c') = zPart c - zPart c' := map_sub (isLinear_zPart.mk' _) c c'

@[simp] theorem xPart_natAdd (k : Fin w) : xPart c (k.natAdd _) = (block₂ c).1 k := Fin.append_right ..
@[simp] theorem zPart_natAdd (k : Fin w) : zPart c (k.natAdd _) = (block₂ c).2 k := Fin.append_right ..

/-- The first `half + w` coordinates do not depend on the second block. -/
theorem xPart_of_lt (y : Block) {i : Fin R} (h : i.val < half + w) : xPart (positions c, block₁ c, y) i = xPart c i :=
  (Fin.append_left _ _ ⟨i, h⟩).trans (Fin.append_left _ _ ⟨i, h⟩).symm

@[inherit_doc xPart_of_lt]
theorem zPart_of_lt (y : Block) {i : Fin R} (h : i.val < half + w) : zPart (positions c, block₁ c, y) i = zPart c i :=
  (Fin.append_left _ _ ⟨i, h⟩).trans (Fin.append_left _ _ ⟨i, h⟩).symm

end

theorem eq_zero_of_parts {c : Word} (hx : xPart c = 0) (hz : zPart c = 0) : c = 0 := by
  have pair (a b : F) (h : (a - 6 * b) / 2 = 0) (h' : a + 6 * b = 0) : a = 0 ∧ b = 0 := by
    have zero : (37 : F) = 0 := by decide
    rw [div_two] at h
    exact ⟨by linear_combination h + 19 * h' - a * zero, by linear_combination 6 * h - 3 * h' + (19 * b - 3 * a) * zero⟩
  have x₁ (i) := (Fin.append_left _ _ i).symm.trans (congrFun hx _)
  have z₁ (i) := (Fin.append_left _ _ i).symm.trans (congrFun hz _)
  refine Prod.ext (funext fun ⟨p, hp⟩ => ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · have := pair _ _ ((Fin.append_left _ _ ⟨p / 2, by grind⟩).symm.trans (x₁ _))
      ((Fin.append_left _ _ ⟨p / 2, by grind⟩).symm.trans (z₁ _))
    rcases (by omega : 2 * (p / 2) = p ∨ 2 * (p / 2) + 1 = p) with h | h
    · simpa [h] using this.1
    · simpa [h] using this.2
  · exact funext fun i => (Fin.append_right _ _ i).symm.trans (x₁ _)
  · exact funext fun i => (Fin.append_right _ _ i).symm.trans (z₁ _)
  · exact funext fun i => (xPart_natAdd c i).symm.trans (congrFun hx _)
  · exact funext fun i => (zPart_natAdd c i).symm.trans (congrFun hz _)

theorem eq_of_parts {c c' : Word} (hx : xPart c = xPart c') (hz : zPart c = zPart c') : c = c' :=
  sub_eq_zero.1 (eq_zero_of_parts (by simp [hx]) (by simp [hz]))

/-- A word and its coordinates `(x, z)`. -/
def parts : Word ≃ₗ[F] (Fin R → F) × (Fin R → F) :=
  let f := (isLinear_xPart.mk' _).prod (isLinear_zPart.mk' _)
  have inj : Function.Injective f := fun _ _ h => eq_of_parts (congrArg (·.1) h) (congrArg (·.2) h)
  .ofBijective f ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [n, R]; omega)).1 inj⟩

@[simp] theorem parts_apply (c : Word) : parts c = (xPart c, zPart c) := rfl

@[simp] theorem xPart_parts_symm (p) : xPart (parts.symm p) = p.1 := congrArg (·.1) (parts.apply_symm_apply p)
@[simp] theorem zPart_parts_symm (p) : zPart (parts.symm p) = p.2 := congrArg (·.2) (parts.apply_symm_apply p)

theorem sum_consecutive {m : ℕ} (f : Fin (m + m) → F) :
    ∑ i, f i = ∑ i : Fin m, (f ⟨2 * i, by omega⟩ + f ⟨2 * i + 1, by omega⟩) := by
  have pairs (g : ℕ → F) (m) : ∑ i ∈ range (m + m), g i = ∑ i ∈ range m, (g (2 * i) + g (2 * i + 1)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show m + 1 + (m + 1) = m + m + 1 + 1 by omega]
      simp only [sum_range_succ, ih, two_mul, add_assoc (∑ _ ∈ _, _)]
  have := pairs (fun i => if h : i < m + m then f ⟨i, h⟩ else 0) m
  simp only [sum_range, Fin.is_lt, dite_true] at this
  exact this.trans (sum_congr rfl fun i _ => by rw [dite_eq_left (by omega), dite_eq_left (by omega)])

/-- In these coordinates the form is `x ⬝ z' + z ⬝ x'`. -/
theorem dot_eq_parts (c c' : Word) :
    positions c ⬝ᵥ positions c' + (blockDot (block₁ c) (block₁ c') + blockDot (block₂ c) (block₂ c')) =
      xPart c ⬝ᵥ zPart c' + zPart c ⬝ᵥ xPart c' := by
  have append {a b : ℕ} (u u' : Fin a → F) (v v' : Fin b → F) :
      Fin.append u v ⬝ᵥ Fin.append u' v' = u ⬝ᵥ u' + v ⬝ᵥ v' := by
    simp [dotProduct, Fin.sum_univ_add]
  have pair (a b a' b' : F) :
      a * a' + b * b' = (a - 6 * b) / 2 * (a' + 6 * b') + (a + 6 * b) * ((a' - 6 * b') / 2) := by
    rw [div_two, div_two]
    linear_combination (37 * b * b' - a * a') * (by decide : (37 : F) = 0)
  rw [dotProduct, sum_consecutive, sum_congr rfl fun i _ => pair .., sum_add_distrib]
  simp only [xPart, zPart, append, blockDot]
  simp only [dotProduct]
  abel

/-! ## The code of a matrix -/

variable {T T' : Matrix (Fin R) (Fin R) F} {t t' : Fin R → F}

theorem mem_graph {c : Word × F} : c ∈ graph T t ↔ zPart c.1 = xPart c.1 ᵥ* T ∧ c.2 = xPart c.1 ⬝ᵥ t :=
  mem_span_of_closed (by simp) (fun _ h _ h' => by simp [h.1, h.2, h'.1, h'.2, add_vecMul])
    fun _ _ h => by simp [h.1, h.2, smul_vecMul]

/-- The codeword of `graph T t` with a given `x`. -/
def graphWord (T : Matrix (Fin R) (Fin R) F) (t x : Fin R → F) : Word × F := (parts.symm (x, x ᵥ* T), x ⬝ᵥ t)

theorem graphWord_mem (T t x) : graphWord T t x ∈ graph T t := by simp [mem_graph, graphWord]

theorem graph_injective (h : graph T t = graph T' t') : T = T' ∧ t = t' := by
  have row (i) : T i = T' i ∧ t i = t' i := by
    have := mem_graph.1 (h ▸ graphWord_mem T t (Pi.single i 1))
    simpa [graphWord, Matrix.row] using this
  exact ⟨funext fun i => (row i).1, funext fun i => (row i).2⟩

end EKEM
