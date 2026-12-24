import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.LinearAlgebra.Estimates

/-!
# Matrices with `B v * A w + A' w * B' v = [v = w] I`

This is Lemma 10.1 as printed, with the paper's proof. A row is a string on a `D × K` grid. A *transversal* picks one cell in
each line of the grid, and `B v` writes the label `v` into the cells of a transversal. Two different transversals produce an
unwanted term, which `A' w * B' v` removes. That takes few columns if the transversals rarely meet.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-- The identity holds for labels in `ι` and matrices on `Ω`, with inner dimensions at most `n`. -/
def Anticommute (ι Ω : Type) [DecidableEq ι] [DecidableEq Ω] (n : ℕ) : Prop :=
  ∃ (Z Z' : Type) (_ : Fintype Z) (_ : Fintype Z') (B : ι → Matrix Ω Z F2) (A : ι → Matrix Z Ω F2) (A' : ι → Matrix Ω Z' F2)
    (B' : ι → Matrix Z' Ω F2), card Z ≤ n ∧ card Z' ≤ n ∧ ∀ v w, B v * A w + A' w * B' v = if v = w then 1 else 0

section
variable {ι ι' Ω Ω' : Type} [DecidableEq ι] [DecidableEq ι'] [DecidableEq Ω] [DecidableEq Ω'] {n n' : ℕ}

private theorem Anticommute.copies (h : Anticommute ι Ω n) (m : ℕ) : Anticommute ι (Ω × Fin m) (n * m) := by
  obtain ⟨Z, Z', _, _, B, A, A', B', small, small', h⟩ := h
  let one : Matrix (Fin m) (Fin m) F2 := 1
  refine ⟨Z × Fin m, Z' × Fin m, inferInstance, inferInstance, (B · ⊗ₖ one), (A · ⊗ₖ one), (A' · ⊗ₖ one), (B' · ⊗ₖ one),
    by simpa using Nat.mul_le_mul_right m small, by simpa using Nat.mul_le_mul_right m small', fun v w => ?_⟩
  simp only [← mul_kronecker_mul, ← add_kronecker, h, one, Matrix.one_mul]
  split_ifs
  exacts [one_kronecker_one, zero_kronecker _]

theorem Anticommute.mono [Fintype ι] [Fintype ι'] [Fintype Ω] [Fintype Ω'] (h : Anticommute ι Ω n)
    (labels : card ι' ≤ card ι) (rows : card Ω' ≤ card Ω) (le : n ≤ n') : Anticommute ι' Ω' n' := by
  obtain ⟨Z, Z', _, _, B, A, A', B', small, small', h⟩ := h
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le labels
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le rows
  refine ⟨Z, Z', _, _, fun v => (B (l v)).submatrix e id, fun v => (A (l v)).submatrix id e, fun v => (A' (l v)).submatrix e id,
    fun v => (B' (l v)).submatrix id e, small.trans le, small'.trans le, fun v w => ?_⟩
  ext x y
  refine (congrFun₂ (h (l v) (l w)) (e x) (e y)).trans ?_
  by_cases same : v = w <;> simp [same, Matrix.one_apply]

end

open Classical in
/-- The matrix of a relation. -/
private def incidence {m n : Type} (R : m → n → Prop) : Matrix m n F2 := .of fun x y => if R x y then 1 else 0

private theorem incidence_mul {m n o : Type} [Fintype n] {R : m → n → Prop} {R' : n → o → Prop}
    (unique : ∀ x y z z', R x z → R' z y → R x z' → R' z' y → z = z') :
    incidence R * incidence R' = incidence fun x y => ∃ z, R x z ∧ R' z y := by
  ext x y
  simp only [incidence, Matrix.mul_apply, of_apply]
  split_ifs with h
  · obtain ⟨z, h, h'⟩ := h
    rw [Finset.sum_eq_single z (fun z' _ _ => by have := unique x y z z' h h'; grind) (by simp)]
    simp [h, h']
  · exact Finset.sum_eq_zero fun z _ => by by_cases a : R x z <;> simp_all

namespace Transversals
variable {D K C : Type} [DecidableEq K] (t : D → C → K)

/-- A transversal, and a string on the other cells. -/
private abbrev Row : Type := Σ c, {p : D × K // p.2 ≠ t p.1 c} → F2

/-- The cells that lie in both transversals or in neither. -/
private abbrev Common (c c' : C) : Type := {p : D × K // p.2 = t p.1 c ↔ p.2 = t p.1 c'}

/-- Two different transversals, and a string on their common cells. -/
private abbrev Overlap : Type := Σ c : {c : C × C // c.1 ≠ c.2}, Common t c.1.1 c.1.2 → F2

variable {t}

/-- The string with the label `v` on its transversal. -/
private def fill (v : D → F2) (x : Row t) (p : D × K) : F2 := if h : p.2 = t p.1 x.1 then v p.1 else x.2 ⟨p, h⟩

/-- The string shows the label `v` on the transversal `c` too, and agrees with the overlap `z`. -/
private def Fits (v : D → F2) (x : Row t) (c : C) (z : Overlap t) : Prop :=
  (∀ p : D × K, p.2 = t p.1 c → fill v x p = v p.1) ∧ ∀ p, z.2 p = fill v x p.1

private theorem fill_eq_iff_of_same {v w : D → F2} {x y : Row t} (same : x.1 = y.1) : fill v x = fill w y ↔ v = w ∧ x = y := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  obtain rfl : c = c' := same
  refine ⟨fun h => ⟨funext fun i => ?_, congrArg _ (funext fun p => ?_)⟩, fun h => by rw [h.1, h.2]⟩
  · simpa [fill] using congrFun h (i, t i c)
  · simpa [fill, p.2] using congrFun h p.1

private theorem exists_overlap_iff {v w : D → F2} {x y : Row t} :
    (∃ z : Overlap t, (z.1.1.1 = x.1 ∧ Fits w x z.1.1.2 z) ∧ z.1.1.2 = y.1 ∧ Fits v y z.1.1.1 z) ↔
      x.1 ≠ y.1 ∧ fill v x = fill w y := by
  have cell (p : D × K) : fill v x p = fill w y p ↔ (p.2 = t p.1 y.1 → fill w x p = w p.1) ∧
      (p.2 = t p.1 x.1 → fill v y p = v p.1) ∧ ((p.2 = t p.1 x.1 ↔ p.2 = t p.1 y.1) → fill w x p = fill v y p) := by
    unfold fill
    grind
  constructor
  · rintro ⟨⟨⟨⟨c, c'⟩, ne⟩, z⟩, ⟨e, hx, zx⟩, e', hy, zy⟩
    obtain rfl : c = x.1 := e
    obtain rfl : c' = y.1 := e'
    exact ⟨ne, funext fun p => (cell p).2 ⟨hx p, hy p, fun h => (zx ⟨p, h⟩).symm.trans (zy ⟨p, h⟩)⟩⟩
  · rintro ⟨ne, h⟩
    have all (p) := (cell p).1 (congrFun h p)
    exact ⟨⟨⟨(x.1, y.1), ne⟩, fun p => fill w x p.1⟩, ⟨rfl, fun p => (all p).1, fun _ => rfl⟩, rfl, fun p => (all p).2.1,
      fun p => (all p.1).2.2 p.2⟩

variable [Fintype D] [Fintype K] [Fintype C] [DecidableEq D] [DecidableEq C] {n e : ℕ}

private theorem anticommute (strings : 2 ^ (card D * card K) ≤ n) (overlaps : card (Overlap t) ≤ n) :
    Anticommute (D → F2) (Row t) n := by
  refine ⟨D × K → F2, Overlap t, inferInstance, inferInstance,
    fun v => incidence fun x y => y = fill v x, fun w => incidence fun y x => y = fill w x,
    fun w => incidence fun x z => z.1.1.1 = x.1 ∧ Fits w x z.1.1.2 z,
    fun v => incidence fun z y => z.1.1.2 = y.1 ∧ Fits v y z.1.1.1 z,
    by simpa using strings, overlaps, fun v w => ?_⟩
  rw [incidence_mul fun _ _ _ _ h _ h' _ => h.trans h'.symm, incidence_mul]
  · simp only [exists_overlap_iff, exists_eq_left]
    ext x y
    by_cases same : x.1 = y.1
    · by_cases h : v = w <;> simp [incidence, same, fill_eq_iff_of_same same, h, Matrix.one_apply]
    · have ne : x ≠ y := fun h => same (h ▸ rfl)
      by_cases h : v = w <;> by_cases e : fill v x = fill w y <;> simp_all [incidence, show (1 + 1 : F2) = 0 from rfl]
  · rintro x y ⟨c, z⟩ ⟨c', z'⟩ ⟨a, -, h⟩ ⟨b, -⟩ ⟨a', -, h'⟩ ⟨b', -⟩
    obtain rfl : c = c' := Subtype.ext (Prod.ext (a.trans a'.symm) (b.trans b'.symm))
    exact congrArg _ (funext fun p => (h p).trans (h' p).symm)

omit [DecidableEq K] [DecidableEq D] in
private theorem card_cells (Q : D × K → Prop) [DecidablePred Q] :
    card {p // Q p} = ∑ i, (Finset.univ.filter fun j => Q (i, j)).card := by
  simp only [card_subtype, Finset.card_filter, sum_prod_type]

omit [DecidableEq C] in
private theorem card_row (width : card K = e + 2) : card (Row t) = card C * 2 ^ (card D * (e + 1)) := by
  have (c : C) : card {p : D × K // p.2 ≠ t p.1 c} = card D * (e + 1) := by rw [card_cells]; simp [Finset.filter_ne', width]
  simp only [card_sigma, card_fun, this, ZMod.card, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem card_overlap (width : card K = e + 2) :
    card (Overlap t) = ∑ c : {c : C × C // c.1 ≠ c.2}, ∏ i, if t i c.1.1 = t i c.1.2 then 2 ^ (e + 2) else 2 ^ e := by
  rw [card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_fun, ZMod.card, card_cells, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [h, width]
  · have : (Finset.univ.filter fun j => j = t i c.1.1 ↔ j = t i c.1.2) = {t i c.1.1, t i c.1.2}ᶜ := by ext; simp; grind
    simp only [this, Finset.card_compl, Finset.card_pair h, width, Nat.add_sub_cancel]

/-- Random transversals rarely meet. -/
private theorem exists_few_overlaps (width : card K = e + 2) :
    ∃ t : D → C → K, (card (Overlap t) : ℝ) ≤ card C * card C * (2 ^ e * (1 + 3 / (e + 2))) ^ card D := by
  have : Nonempty K := card_pos_iff.1 (by omega)
  have line (c : {c : C × C // c.1 ≠ c.2}) :
      ((unif (C → K)).ex fun f => if f c.1.1 = f c.1.2 then 2 ^ (e + 2) else 2 ^ e) = 2 ^ e * (1 + 3 / (e + 2)) := by
    have meet : ((unif (C → K)).pr fun f => f c.1.1 = f c.1.2) = 1 / card K := by
      rw [unif_pi, Law.pr_pi_update _ c.1.1]
      simp only [Function.update_self, Function.update_of_ne c.2.symm, pr_unif_eq, Law.ex_const]
    rw [Law.ex_ite, meet, width]
    push_cast
    ring
  refine ((unif (D → C → K)).exists_le_ex fun t => card (Overlap t)).imp fun t h => h.trans ?_
  simp only [card_overlap width]
  push_cast
  rw [Law.ex_sum, Finset.sum_congr rfl fun c _ =>
    (ex_unif_prod fun (_ : D) (f : C → K) => if f c.1.1 = f c.1.2 then 2 ^ (e + 2) else 2 ^ e)]
  simp only [line, Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_subtype_le _).trans_eq (card_prod C C)) (by positivity)

end Transversals

/-- **The rectangular identity** (Lemma 10.1). For labels of `d` bits and matrices on `ω ≥ 64 d² / q` index bits, the inner
dimensions have only `q + 1` bits more. -/
theorem anticommute {d q ω : ℕ} (pos : 0 < q) (le : q ≤ d) (room : 64 * d ^ 2 ≤ ω * q) :
    Anticommute (Fin d → F2) (Fin (2 ^ ω)) (2 ^ (ω + q + 1)) := by
  -- The grid has `d` lines of `k = ⌊ω / d⌋` cells. The remaining index bits number the copies.
  obtain ⟨k, more, rest, rfl⟩ : ∃ k more, more < d ∧ ω = d * k + more :=
    ⟨_, _, Nat.mod_lt ω (by omega), (Nat.div_add_mod ω d).symm⟩
  have wide : 63 * d ≤ k * q :=
    Nat.le_of_mul_le_mul_left (c := d) (by linarith [Nat.mul_le_mul rest.le le]) (by omega)
  have : 63 ≤ k := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left 63 le).trans wide) pos
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  obtain ⟨t, few⟩ := Transversals.exists_few_overlaps (D := Fin d) (C := Fin (2 ^ d)) (card_fin (e + 2))
  have rare : (1 + 3 / (e + 2) : ℝ) ^ d ≤ 2 ^ q := by
    refine (Real.one_add_pow_le_exp_mul (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ _)) d).trans ?_
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
    have wide : (63 * d : ℝ) ≤ (e + 2) * q := by exact_mod_cast wide
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos two_pos) (Nat.cast_nonneg q))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [wide, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine ((Transversals.anticommute (t := t) (n := 2 ^ (d * (e + 2) + q)) (Nat.pow_le_pow_right two_pos (by simp)) ?_).copies
    (2 ^ more)).mono le_rfl (le_of_eq ?_) (pow_add 2 _ more ▸ Nat.pow_le_pow_right two_pos (by omega))
  · simp only [card_fin, mul_pow] at few
    have : card (Transversals.Overlap t) ≤ 2 ^ d * 2 ^ d * ((2 ^ e) ^ d * 2 ^ q) := by
      refine (Nat.cast_le (α := ℝ)).1 (few.trans ?_)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      gcongr _ * (_ * ?_)
    simp only [← pow_mul, ← pow_add] at this
    exact this.trans_eq (congrArg _ (by ring))
  · rw [card_prod, Transversals.card_row (card_fin (e + 2))]
    simp only [card_fin, ← pow_add]
    exact congrArg _ (by ring)

end OneHardCode.Pads
