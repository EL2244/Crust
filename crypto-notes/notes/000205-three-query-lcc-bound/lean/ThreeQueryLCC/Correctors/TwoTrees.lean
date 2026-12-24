import ThreeQueryLCC.Correctors.HeavyTuples

/-!
# Substituting the corrector into itself (Section 13, Steps 2 and 4)

With `q = 2 r + 2` queries, the entries of a corrector's matrix have odd degree. If one of the arguments is itself a
value of `T`, then a term consists of a path in a first tree, with `2 r` variables, and a path in a second tree, with
`2 r + 2`. Both lists split into equal halves.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors.SmoothMap

open Matrix
open Finset hiding card
open Fintype (card)

variable {X ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] {q r : ℕ} {δ B u : ℝ}

/-- The matrix `T.slot g Y`, as a linear function of the argument in the place `h`. -/
def slot₂ (T : SmoothMap q δ ι A) (g h : Fin q) (Y : Fin q → ι × A → ℝ) :
    (ι × A → ℝ) →ₗ[ℝ] Matrix (ι × A) (ι × A) ℝ where
  toFun f := of fun i j =>
    ∑ π, f (π h) * if π g = j then T.weight i π * ∏ k ∈ (univ.erase g).erase h, Y k (π k) else 0
  map_add' f f' := by ext i j; simp only [Pi.add_apply, add_mul, sum_add_distrib, of_apply, Matrix.add_apply]
  map_smul' c f := by
    ext i j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, of_apply, Matrix.smul_apply, Finset.mul_sum, RingHom.id_apply]

theorem slot₂_eq (T : SmoothMap q δ ι A) {g h : Fin q} (ne : h ≠ g) (Y : Fin q → ι × A → ℝ) (f : ι × A → ℝ) :
    T.slot₂ g h Y f = T.slot g (Function.update Y h f) := by
  ext i j
  refine sum_congr rfl fun π _ => ?_
  rw [prod_comp_update (by simpa) fun k (Y : ι × A → ℝ) => Y (π k)]
  split_ifs <;> ring

namespace Scales

variable {T : SmoothMap (2 * r + 2) δ ι A} (S : T.Scales B u)
include S

/-- Hypothesis (Degrees), where `φ` is the contribution of the second tree. If the first halves have no variable in
common, then smoothness averages `φ` over the rows. With probability about `1 / n` they do, and then their overlap
`u ^ (2 r)` and the largest value `u` of `φ` multiply to `n`. -/
theorem sum_first_tree {φ : ι × A → ℝ} {c : ℝ} (hc : 0 ≤ c) (nonneg : ∀ v, 0 ≤ φ v) (each : ∀ v, φ v ≤ c * u)
    (total : ∑ v, φ v ≤ c * card ι) (i : ι × A) (h : Fin (2 * r + 2)) (e : Fin r → Fin (2 * r + 2))
    (ξ : Fin r → Var (2 * r + 2) ι A) : ∑ π, T.weight i π * ((u ^ 2) ^ common ξ (half e π) * φ (π h)) ≤ B ^ 3 * c := by
  have hB := S.two_le
  have hu := S.one_le
  have hn := S.length_pos
  have averaged : ∑ π, T.weight i π * φ (π h) ≤ B / card ι * (c * card ι) :=
    calc _ = ∑ v, (∑ π, if π h = v then T.weight i π else 0) * φ v := by
          simp only [Finset.sum_mul]
          rw [sum_comm]
          simp
      _ ≤ ∑ v, B / card ι * φ v := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (S.marginal i h v) (nonneg v)
      _ ≤ _ := by grw [← Finset.mul_sum, total]
  calc _ ≤ ∑ π, T.weight i π * (φ (π h) + (u ^ 2) ^ r * common ξ (half e π) * (c * u)) :=
        sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (by
          have := nonneg (π h)
          grw [pow_le_one_add (one_le_pow₀ hu) (common_le ξ (half e π)) le_rfl, ← each (π h)]
          linarith) (T.nonneg i π)
    _ = ∑ π, T.weight i π * φ (π h) + c * card ι * ∑ π, T.weight i π * common ξ (half e π) := by
        simp only [Finset.mul_sum, ← sum_add_distrib, ← S.root_even]
        exact sum_congr rfl fun _ _ => by ring
    _ ≤ (B + B ^ 2) * c := by
        grw [averaged, S.sum_common (by omega)]
        exact le_of_eq (by field_simp)
    _ ≤ _ := by gcongr; nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.2 hB)]

theorem isQuadratic_slot₂ {g h : Fin (2 * r + 2)} (ne : h ≠ g) {Y Y' : X → Fin (2 * r + 2) → ι × A → ℝ}
    (hY : ∀ x k v, |Y x k v| ≤ 2) (hY' : ∀ x k v, |Y' x k v| ≤ 2) :
    IsQuadraticUpTo B 17 (cost B u (card ι)) fun x => T.slot₂ g h (Y x) (T.eval (Y' x)) := by
  have hB := S.two_le
  have hu := S.one_le
  obtain ⟨d, d', first⟩ := exists_halves ι A (S := (univ.erase g).erase h) (r := r) (by simp [ne]; omega)
  obtain ⟨e, e', second⟩ := exists_halves ι A (S := (univ : Finset (Fin (2 * r + 2)))) (r := r + 1) (by simp; omega)
  obtain ⟨H, few, light, light'⟩ := S.exists_heavy e e'
  -- A term is a path `t.1` of the first tree and a path `t.2` of the tree that corrects its `h`th answer.
  let Path := Fin (2 * r + 2) → ι × A
  let c (i) (t : Path × Path) := T.weight i t.1 * T.weight (t.1 h) t.2
  have columns (j) : ∑ i, ∑ t : Path × Path, (if t.1 g = j then c i t else 0) ≤ B ^ 2 * B := by
    grw [← S.columns g j]
    simp only [Finset.sum_mul]
    refine sum_le_sum fun i _ => (Fintype.sum_prod_type _).trans_le (sum_le_sum fun π _ => ?_)
    by_cases hit : π g = j
    · simpa [hit, c, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left (S.row (π h)) (T.nonneg i π)
    · simp [hit]
  have degrees (d : Fin r → Fin (2 * r + 2)) {e} (light : ∀ ξ ∉ H, u * T.frequency e ξ ≤ 1) (i) (ξ : _ × _) :
      ∑ t, c i t * (B * (u ^ 2) ^ common ξ.1 (half d t.1) * (B ^ 6 * heavyOverlap u H ξ.2 (half e t.2))) ≤
        B ^ 7 * (B ^ 3 * B ^ 4) := by
    grw [← S.sum_first_tree (by positivity)
      (fun v => sum_nonneg fun π _ => mul_nonneg (T.nonneg v π) (by unfold heavyOverlap; positivity))
      (S.heavyOverlap_row · ξ.2) (S.heavyOverlap_rows light ξ.2) i h d ξ.1]
    simp only [Fintype.sum_prod_type, Finset.mul_sum, c]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_of_eq (by ring)
  have quadratic := (((S.readable (r := r) (by omega) hY).comp Prod.fst).mul
    ((S.readable_heavy hY' few).comp Prod.snd)).isQuadratic (c := c) (fun t => (half d t.1, half e t.2))
    (fun t => (half d' t.1, half e' t.2)) (fun _ _ => mul_nonneg (T.nonneg _ _) (T.nonneg _ _)) (by positivity) columns
    (degrees d light) (degrees d' light')
  have entries (x) : T.slot₂ g h (Y x) (T.eval (Y' x)) = of fun i j => ∑ t : Path × Path, if t.1 g = j then
      c i t * (monomial (Y x) (half d t.1) * monomial (Y' x) (half e t.2) *
        (monomial (Y x) (half d' t.1) * monomial (Y' x) (half e' t.2))) else 0 := by
    ext i j
    refine (sum_congr rfl fun π _ => ?_).trans (Fintype.sum_prod_type _).symm
    simp only [eval, Finset.sum_mul, first, second, c]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [entries]
  refine quadratic.mono ?_ (le_of_eq (by ring))
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 17))) S.cost_nonneg
  nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.2 hB)]

end Scales

end ThreeQueryLCC.Correctors.SmoothMap
