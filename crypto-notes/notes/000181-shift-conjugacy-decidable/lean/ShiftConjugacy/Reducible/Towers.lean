import ShiftConjugacy.Reducible.Blocks
import ShiftConjugacy.Reducible.Lowering
/-!
# Towers

A graph with p + 1 cyclic classes is conjugate to a tower over its first returns to one class, and a conjugacy between
the bases of two towers extends to the towers. So a map that respects the classes is realizable if it is realizable on
the class 0. This is the reduction in Proposition 13.1.
-/
namespace ShiftConjugacy.Components
open Matrix Finset
open scoped Kronecker
variable {ι κ ι₀ κ₀ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι₀] [DecidableEq ι₀]
  [Fintype κ₀] [DecidableEq κ₀] {p : ℕ} {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ}

/-! ## A conjugacy of the bases extends to the towers -/

/-- An edge from each floor to the one below. -/
def stairs (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ := of fun d d' => if d.1 = d'.1 + 1 then 1 else 0

/-- One edge, from the ground floor to the top. -/
def lift (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ := of fun d d' => if d.1 = 0 ∧ d'.1 = p then 1 else 0

/-- A path goes down one floor at a time, and from floor 0 it follows an edge of `A` to floor `p`. -/
def tower (p : ℕ) (A : Matrix ι ι ℤ) : Matrix (Fin (p + 1) × ι) (Fin (p + 1) × ι) ℤ := stairs p ⊗ₖ 1 + lift p ⊗ₖ A

omit [Fintype ι] in
theorem stairs_lowers : Lowers (fun x : Fin (p + 1) × ι => x.1.1) (stairs p ⊗ₖ 1) := by
  constructor <;> rintro ⟨d, i⟩ ⟨d', j⟩ <;> simp only [kronecker_apply, stairs, of_apply, Matrix.one_apply] <;>
    split_ifs <;> omega

theorem tower_steps (h : PositiveSteps A B R) (p : ℕ) : PositiveSteps (tower p A) (tower p B) (1 ⊗ₖ R) := by
  induction h with
  | @step _ _ _ _ _ _ _ _ R S hR hS hA hB =>
    have keeps : KeepsHeight _ _ _ _ ((1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ) ⊗ₖ R) :=
      { source := stairs_lowers
        target := stairs_lowers
        nonneg := fun x y => mul_nonneg (Nonneg.one x.1 y.1) (hR x.2 y.2)
        level := fun x y h => by simpa [Matrix.one_apply, Fin.ext_iff] using left_ne_zero_of_mul h
        HR := by simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] }
    have := keeps.steps (S := lift p ⊗ₖ S) (fun _ _ => mul_nonneg (by rw [lift, of_apply]; split_ifs <;> simp) (hS _ _))
      p (fun x => x.1.is_le) fun x => x.1.is_le
    simpa only [tower, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hA, hB] using this
  | trans _ _ ih ih' => simpa only [← mul_kronecker_mul, Matrix.mul_one] using Steps.trans ih ih'

theorem tower_realizable (hA : Nonneg A) (h : RealizableBySteps A B R) (p : ℕ) :
    RealizableBySteps (tower p A) (tower p B) (1 ⊗ₖ R) := by
  obtain ⟨n, h⟩ := h
  have delay := tower_steps (.pow hA n) p
  rw [← delay.realizable.mul_iff_right delay.isEquivalence, ← mul_kronecker_mul, Matrix.mul_one]
  exact (tower_steps h p).realizable

/-! ## Cyclic classes -/

/-- Every edge lowers the class `c` by one, modulo p + 1, and `f` lists the class 0. -/
structure CyclicClasses (A : Matrix ι ι ℤ) (c : ι → Fin (p + 1)) (f : ι₀ → ι) : Prop where
  nonneg : Nonneg A
  edge : ∀ i j, A i j ≠ 0 → (c i).1 = (c j + 1) % (p + 1)
  injective : Function.Injective f
  base : ∀ i, (c i).1 = 0 ↔ ∃ x, f x = i

/-- A vertex goes to the floor of its class, above the vertices at which its paths first meet the class 0. -/
def toTower (A : Matrix ι ι ℤ) (c : ι → Fin (p + 1)) (f : ι₀ → ι) : Matrix ι (Fin (p + 1) × ι₀) ℤ :=
  of fun i x => if c i = x.1 then (A ^ x.1.1) i (f x.2) else 0

namespace CyclicClasses
variable {c : ι → Fin (p + 1)} {f : ι₀ → ι} (h : CyclicClasses A c f)
include h

omit [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀] in
theorem edge_cases (i j : ι) (e : A i j ≠ 0) : (c i).1 = c j + 1 ∨ (c i).1 = 0 ∧ (c j).1 = p := by
  rw [h.edge i j e]
  rcases (c j).is_le.lt_or_eq with lt | eq
  exacts [.inl (Nat.mod_eq_of_lt (by omega)), .inr ⟨by rw [eq, Nat.mod_self], eq⟩]

omit [Fintype ι₀] [DecidableEq ι₀] in
theorem path {n : ℕ} {i j : ι} (hn : n ≤ c i) (path : (A ^ n) i j ≠ 0) : (c i).1 = c j + n := by
  induction n generalizing j with
  | zero =>
    obtain rfl : i = j := by simpa [Matrix.one_apply] using path
    rfl
  | succ n ih =>
    obtain ⟨x, path, edge⟩ := exists_middle (pow_succ A n ▸ path)
    have := ih (by omega) path
    have := h.edge_cases _ _ edge
    omega

omit [DecidableEq ι₀] in
/-- After `c i` steps, a path from `i` is in the class 0. -/
theorem sum_base (i : ι) (y : ι → ℤ) : ∑ x, (A ^ (c i).1) i (f x) * y (f x) = ∑ j, (A ^ (c i).1) i j * y j := by
  refine Fintype.sum_of_injective f h.injective _ _ (fun j hj => by_contra fun hne => ?_) fun _ => rfl
  have := h.path le_rfl (left_ne_zero_of_mul hne)
  exact hj ((h.base j).1 (by omega))

end CyclicClasses

variable {c : ι → Fin (p + 1)} {f : ι₀ → ι}

omit [DecidableEq ι₀] [Fintype κ] [DecidableEq κ] in
theorem toTower_mul (M : Matrix (Fin (p + 1) × ι₀) κ ℤ) (i : ι) (k : κ) :
    (toTower A c f * M) i k = ∑ x, (A ^ (c i).1) i (f x) * M (c i, x) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp [toTower]

omit [Fintype ι₀] [DecidableEq ι₀] [Fintype κ] [DecidableEq κ] in
/-- A row that leads into the class `d` only. -/
theorem mul_toTower {M : Matrix κ ι ℤ} {k : κ} {d : ℕ} (h : ∀ i, M k i ≠ 0 → (c i).1 = d) (x : Fin (p + 1) × ι₀) :
    (M * toTower A c f) k x = if d = x.1 then (M * A ^ d) k (f x.2) else 0 := by
  have term (i : ι) : M k i * toTower A c f i x = if d = x.1 then M k i * (A ^ d) i (f x.2) else 0 := by
    by_cases hi : M k i = 0
    · simp [hi]
    · simp +contextual [toTower, Fin.ext_iff, h i hi]
  simp only [Matrix.mul_apply, term]
  split_ifs <;> simp

/-- **A graph is conjugate to the tower over its first returns to the class 0.** Let H be the edges that leave the other
classes, and S those that leave the class 0. With R = `toTower`, the graph is H + RS and the tower is stairs + SR. -/
theorem CyclicClasses.steps (h : CyclicClasses A c f) :
    PositiveSteps A (tower p ((A ^ (p + 1)).submatrix f f)) (toTower A c f) := by
  let H : Matrix ι ι ℤ := of fun i j => if (c i).1 = 0 then 0 else A i j
  let S : Matrix (Fin (p + 1) × ι₀) ι ℤ := of fun x j => if x.1.1 = 0 then A (f x.2) j else 0
  have graph : A = H + toTower A c f * S := by
    ext i j
    rw [Matrix.add_apply, toTower_mul]
    by_cases hi : (c i).1 = 0
    · simp only [H, S, of_apply, ite_eq_left hi]
      rw [h.sum_base i (A · j), ← Matrix.mul_apply, hi, pow_zero, one_mul, zero_add]
    · simp only [H, S, of_apply, ite_eq_right hi, mul_zero, sum_const_zero, add_zero]
  have returns : lift p ⊗ₖ (A ^ (p + 1)).submatrix f f = S * toTower A c f := by
    ext ⟨d, x⟩ ⟨d', y⟩
    have base := (h.base (f x)).2 ⟨x, rfl⟩
    rw [mul_toTower (d := p) fun j => by have := h.edge_cases (f x) j; simp only [S, of_apply]; split_ifs <;> omega]
    by_cases hd : d.1 = 0 <;>
      simp only [S, lift, kronecker_apply, of_apply, Matrix.mul_apply, pow_succ', submatrix_apply, hd] <;>
      simp [eq_comm]
  have lowers : Lowers (fun i => (c i).1) H := by
    constructor <;> intro i j <;> have := h.nonneg i j <;> have := h.edge_cases i j <;> simp only [H, of_apply] <;>
      split_ifs <;> omega
  have intertwines : H * toTower A c f = toTower A c f * stairs p ⊗ₖ (1 : Matrix ι₀ ι₀ ℤ) := by
    ext i ⟨d, y⟩
    rw [toTower_mul, mul_toTower (d := (c i).1 - 1) fun j => by
      have := h.edge_cases i j; simp only [H, of_apply]; split_ifs <;> omega]
    simp only [H, stairs, kronecker_apply, of_apply, Matrix.mul_apply]
    rcases (c i).1 with _ | n
    · simp
    · by_cases hd : n = d.1 <;> simp [hd, Matrix.one_apply, pow_succ', Matrix.mul_apply]
  have hR : Nonneg (toTower A c f) := fun i x => by
    rw [toTower, of_apply]; split_ifs; exacts [h.nonneg.pow _ _ _, le_rfl]
  have hS : Nonneg S := fun x j => by simp only [S, of_apply]; split_ifs; exacts [h.nonneg _ _, le_rfl]
  have := KeepsHeight.steps ⟨lowers, stairs_lowers, hR, fun i x => by simp +contextual [toTower], intertwines⟩ hS p
    (fun i => (c i).is_le) fun x => x.1.is_le
  rwa [← graph, ← returns] at this

/-- **A map that respects the cyclic classes is realizable if it is realizable on the class 0.** -/
theorem realizable_of_base {d : κ → Fin (p + 1)} {g : κ₀ → κ} (hA : CyclicClasses A c f) (hB : CyclicClasses B d g)
    (AR : A * R = R * B) (classes : ∀ i j, R i j ≠ 0 → (d j).1 = c i)
    (h : RealizableBySteps ((A ^ (p + 1)).submatrix f f) ((B ^ (p + 1)).submatrix g g) (R.submatrix f g)) :
    RealizableBySteps A B R := by
  refine (realizable_square hA.steps hB.steps AR ?_).2 (tower_realizable (fun _ _ => hA.nonneg.pow _ _ _) h p)
  ext i ⟨e, y⟩
  rw [mul_toTower (classes i), toTower_mul, ← pow_intertwine AR, Matrix.mul_apply, ← hA.sum_base i (R · (g y))]
  by_cases he : (c i).1 = e <;> simp [Matrix.one_apply, Fin.ext_iff, he]

end ShiftConjugacy.Components
