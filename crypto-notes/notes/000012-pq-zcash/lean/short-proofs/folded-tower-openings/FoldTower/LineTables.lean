import FoldTower.TowerDefinitions
import PolyMultipliers.WholeTowers
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
section Fold
variable {F V V' : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] {h : ℕ}
  {lag : Bool}

lemma tab_ext {f g : Tab (h + 1) V} (h0 : lo f = lo g) (h1 : hi f = hi g) : f = g := by
  funext b
  rw [← Fin.cons_self_tail b]
  cases b 0
  · exact congrFun h0 _
  · exact congrFun h1 _

lemma tab_ext' {f g : Tab (h + 1) V} (h0 : lo f = lo g) (h1 : slope lag f = slope lag g) : f = g := by
  refine tab_ext h0 ?_
  unfold slope at h1
  cases lag
  · simpa using h1
  · simpa [h0] using h1

/-- The line with given point and slope. -/
def line (lag : Bool) (g s : Tab h V) : Tab (h + 1) V :=
  fun b => if b 0 then (if lag then s + g else s) (Fin.tail b) else g (Fin.tail b)
@[simp] lemma lo_line (g s : Tab h V) : lo (line lag g s) = g := by funext b; simp [lo, line]
@[simp] lemma slope_line (g s : Tab h V) : slope lag (line lag g s) = s := by
  have : hi (line lag g s) = if lag then s + g else s := by funext b; simp [hi, line]
  unfold slope; rw [this, lo_line]; cases lag <;> simp
lemma fold_line (y : F) (g s : Tab h V) : fold lag y (line lag g s) = g + y • s := by simp [fold]

lemma slope_add (f g : Tab (h + 1) V) : slope lag (f + g) = slope lag f + slope lag g := by
  cases lag <;> funext b <;> simp [slope, lo, hi]; abel
lemma slope_smul (a : F) (f : Tab (h + 1) V) : slope lag (a • f) = a • slope lag f := by
  cases lag <;> funext b <;> simp [slope, lo, hi, smul_sub]
lemma fold_add (y : F) (f g : Tab (h + 1) V) : fold lag y (f + g) = fold lag y f + fold lag y g := by
  have : lo (f + g) = lo f + lo g := rfl
  simp only [fold, slope_add, this, smul_add]; abel
lemma fold_smul (y a : F) (f : Tab (h + 1) V) : fold lag y (a • f) = a • fold lag y f := by
  have : lo (a • f) = a • lo f := rfl
  simp only [fold, slope_smul, this, smul_add, smul_comm a y]
lemma foldAll_add : ∀ {h : ℕ} (y : Fin h → F) (f g : Tab h V),
    foldAll lag y (f + g) = foldAll lag y f + foldAll lag y g
  | 0, _, _, _ => rfl
  | _ + 1, y, f, g => by simp only [foldAll, fold_add, foldAll_add]
lemma foldAll_smul : ∀ {h : ℕ} (y : Fin h → F) (a : F) (f : Tab h V),
    foldAll lag y (a • f) = a • foldAll lag y f
  | 0, _, _, _ => rfl
  | _ + 1, y, a, f => by simp only [foldAll, fold_smul, foldAll_smul]
/-- As a linear map. -/
def foldAllL (lag : Bool) (y : Fin h → F) : Tab h V →ₗ[F] V where
  toFun := foldAll lag y
  map_add' := foldAll_add y
  map_smul' := foldAll_smul y
lemma foldAll_cons (y : F) (ys : Fin h → F) (f : Tab (h + 1) V) :
    foldAll lag (Fin.cons y ys : Fin (h + 1) → F) f = foldAll lag ys (fold lag y f) := by
  simp [foldAll]

lemma fold_map (φ : V →ₗ[F] V') (y : F) (f : Tab (h + 1) V) :
    fold lag y (fun b => φ (f b)) = fun b => φ (fold lag y f b) := by
  cases lag <;> funext b <;> simp [fold, slope, lo, hi]
lemma foldAll_map (φ : V →ₗ[F] V') : ∀ {h : ℕ} (y : Fin h → F) (f : Tab h V),
    foldAll lag y (fun b => φ (f b)) = φ (foldAll lag y f)
  | 0, _, _ => rfl
  | _ + 1, y, f => by simp only [foldAll, fold_map, foldAll_map]

/-- Two folds fix the line. -/
lemma line_unique {y y' : F} (hy : y ≠ y') {f g : Tab (h + 1) V} (e : fold lag y f = fold lag y g)
    (e' : fold lag y' f = fold lag y' g) : f = g := by
  unfold fold at e e'
  have : (y - y') • (slope lag f - slope lag g) = 0 := by
    linear_combination (norm := module) e - e'
  have hs := sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hy))
  exact tab_ext' (by rw [hs] at e; exact add_right_cancel e) hs
lemma line_exists {y y' : F} (hy : y ≠ y') (g g' : Tab h V) :
    ∃ l, fold lag y l = g ∧ fold lag y' l = g' := by
  have h0 := sub_ne_zero.2 hy
  refine ⟨line lag (g - y • ((y - y')⁻¹ • (g - g'))) ((y - y')⁻¹ • (g - g')), by simp [fold_line], ?_⟩
  have : (y - y') • ((y - y')⁻¹ • (g - g')) = g - g' := smul_inv_smul₀ h0 _
  rw [fold_line]; generalize (y - y')⁻¹ • (g - g') = s at this ⊢; linear_combination (norm := module) -this
end Fold

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
namespace Code
variable (c : Code B F) {h τ : ℕ}

noncomputable def polyL : c.Row →ₗ[F] F[X] where
  toFun := c.poly
  map_add' g g' := by simp [poly, add_mul, sum_add_distrib]
  map_smul' a g := by simp [poly, smul_sum, smul_eq_C_mul, mul_assoc]
/-- Evaluation of a row at a point of `F`. -/
noncomputable def atL (ζ : F) : Dual F c.Row := (Polynomial.leval ζ).comp c.polyL
lemma atL_apply (ζ : F) (g : c.Row) : c.atL ζ g = (c.poly g).eval ζ := rfl
lemma ev_poly (g : c.Row) (x : c.Dom) : ev (c.poly g) x = c.atL (algebraMap B F x) g := rfl
lemma poly_deg (g : c.Row) : (c.poly g).degree < c.k := by
  refine deg_sum_lt _ fun I _ => lt_of_le_of_lt ?_ (c.deg I)
  rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans (degree_map_le)
lemma poly_inj : Function.Injective c.poly := by
  refine (injective_iff_map_eq_zero c.polyL).2 fun g hg => funext fun I => ?_
  refine (Module.forall_dual_apply_eq_zero_iff B (g I)).1 fun φ => ?_
  refine Fintype.linearIndependent_iff.1 c.ind (fun I => φ (g I)) ?_ I
  ext i
  have := congrArg (fun p => φ (coeff p i)) (show c.poly g = 0 from hg)
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_map,
    map_sum, coeff_zero, map_zero] at this
  rw [finsetSum_coeff, coeff_zero]
  refine Eq.trans (sum_congr rfl fun J _ => Eq.symm ?_) this
  rw [mul_comm, ← Algebra.smul_def, map_smul, coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm]
lemma poly_surj {P : F[X]} (hP : P.degree < c.k) : ∃ g, c.poly g = P := by
  let φ : c.Row →ₗ[F] degreeLT F c.k := c.polyL.codRestrict _ fun g => mem_degreeLT.2 (c.poly_deg g)
  have hi : Function.Injective φ := fun g g' e => c.poly_inj (congrArg Subtype.val e)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((degreeLTEquiv F c.k).finrank_eq).symm).1 hi
  obtain ⟨g, hg⟩ := hs ⟨P, mem_degreeLT.2 hP⟩
  exact ⟨g, congrArg Subtype.val hg⟩
/-- Two rows that agree on `k` points are equal. -/
lemma row_eq {g g' : c.Row} {S : Finset c.Dom} (hS : c.k ≤ #S)
    (e : ∀ x ∈ S, ev (c.poly g) x = ev (c.poly g') x) : g = g' := by
  refine c.poly_inj (sub_eq_zero.1 (eq_zero_of_ev (S := S)
    (deg_lt_mono (deg_sub_lt (c.poly_deg g) (c.poly_deg g')) hS) fun x hx => ?_))
  simp [ev, eval_sub] at e ⊢; exact sub_eq_zero.2 (e x x.2 hx)
lemma tab_eq {f f' : Tab h c.Row} {S : Finset c.Dom} (hS : c.k ≤ #S)
    (e : ∀ x ∈ S, c.col f x = c.col f' x) : f = f' :=
  funext fun b => c.row_eq hS fun x hx => congrFun (e x hx) b
lemma mem_fit {f : Tab h c.Row} {U : c.Oracle h} {x} : x ∈ c.fit f U ↔ c.col f x = U x := by simp [fit]
lemma mem_fitRow {g : c.Row} {W : c.Dom → F} {x} : x ∈ c.fitRow g W ↔ ev (c.poly g) x = W x := by
  simp [fitRow]
lemma col_fold (y : F) (f : Tab (h + 1) c.Row) (x : c.Dom) :
    c.col (fold c.lag y f) x = fold c.lag y (c.col f x) := (fold_map (c.atL _) y f).symm
lemma ev_foldAll (y : Fin h → F) (f : Tab h c.Row) (x : c.Dom) :
    ev (c.poly (foldAll c.lag y f)) x = foldAll c.lag y (c.col f x) := (foldAll_map (c.atL _) y f).symm
lemma fit_fold (y : F) (f : Tab (h + 1) c.Row) (U : c.Oracle (h + 1)) :
    c.fit f U ⊆ c.fit (fold c.lag y f) (c.foldO y U) := fun x hx => by
  rw [mem_fit] at hx ⊢; rw [col_fold, hx]; rfl
/-- A point outside `S(f, U)` serves one coin at most. -/
lemma fit_once {y y' : F} {f : Tab (h + 1) c.Row} {U : c.Oracle (h + 1)} {x} (hx : x ∉ c.fit f U)
    (e : x ∈ c.fit (fold c.lag y f) (c.foldO y U)) (e' : x ∈ c.fit (fold c.lag y' f) (c.foldO y' U)) :
    y = y' := by
  by_contra hy
  rw [mem_fit] at hx e e'; rw [col_fold] at e e'
  exact hx (line_unique hy e e')
def extL (z : Fin c.ν → F) : Dual F c.Row := (foldAllL true z).comp c.cells
def valL (z : (Fin h → F) × (Fin c.ν → F)) : Dual F (Tab h c.Row) := (c.extL z.2).comp (foldAllL c.lag z.1)
lemma valL_apply (z : (Fin h → F) × (Fin c.ν → F)) (f) : c.valL z f = c.val z f := rfl
lemma val_succ (z : c.Pts τ (h + 1)) (p) (f : Tab (h + 1) c.Row) :
    c.val (z p) f = c.val (c.rest z p) (fold c.lag ((z p).1 0) f) := rfl
lemma val_fold (z : (Fin h → F) × (Fin c.ν → F)) (y : F) (f : Tab (h + 1) c.Row) :
    c.val z (fold c.lag y f) = c.val z (lo f) + y * c.val z (slope c.lag f) := by
  simp only [← valL_apply, fold, map_add, map_smul, smul_eq_mul]
end Code
end FoldTowerTests
