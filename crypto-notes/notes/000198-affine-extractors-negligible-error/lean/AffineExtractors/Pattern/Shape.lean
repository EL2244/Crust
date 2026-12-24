import AffineExtractors.Formula

/-!
# The shape of the pattern

Two facts about the pattern `Φ` hold in every commutative ring. It is a form of degree `2R + 3`. And each of its
monomials contains `y 0`, `y 1`, `y 3` and one variable from each block, so that zeros in two of these places kill
both `Φ` and its derivative.
-/

noncomputable section

namespace AffineExtractors

open Finset Polynomial

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {T R g : ℕ}

theorem map_Φ {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F) (y : ℕ → A) :
    φ (Φ T R g y) = Φ T R g fun i => φ (y i) := by
  simp only [Φ, alternatives, map_mul, map_Ψ, map_sum]
  rfl

/-- `Φ'`, the derivative of the pattern at `y` in the direction `δ`: the coefficient of `t` in `Φ(y + t δ)`. -/
def Φ' (T R g : ℕ) (y δ : ℕ → A) : A := (Φ T R g fun i => C (y i) + X * C (δ i)).coeff 1

/-- Where `y 3` vanishes, only the partial derivative with respect to it contributes. -/
theorem Φ'_of_eq_zero {y : ℕ → A} (zero : y 3 = 0) (δ : ℕ → A) :
    Φ' T R g y δ = δ 3 * (y 0 * y 1 * Ψ R (alternatives T R g y)) := by
  have factor (a b c d : A[X]) : a * b * (X * c) * d = X * (c * (a * b * d)) := by ring
  rw [Φ', Φ, zero, map_zero, zero_add, factor, coeff_X_mul, ← constantCoeff_apply]
  simp only [map_mul, map_Ψ, alternatives, map_sum]
  simp only [constantCoeff_apply, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
  rfl

/-! ## The pattern is a form -/

/-- A relation between two rings, one for each positive degree, that respects sums and products as forms do. -/
structure Graded (Rel : ℕ → A → B → Prop) : Prop where
  zero : ∀ {D}, 0 < D → Rel D 0 0
  add : ∀ {D a b a' b'}, Rel D a b → Rel D a' b' → Rel D (a + a') (b + b')
  mul : ∀ {D D' a b a' b'}, Rel D a b → Rel D' a' b' → Rel (D + D') (a * a') (b * b')

namespace Graded

variable {Rel : ℕ → A → B → Prop} {D : ℕ} {y : ℕ → A} {z : ℕ → B}

theorem sum (h : Graded Rel) (pos : 0 < D) (rel : ∀ i, Rel D (y i) (z i)) (I : Finset ℕ) :
    Rel D (∑ i ∈ I, y i) (∑ i ∈ I, z i) := by
  induction I using Finset.induction_on with
  | empty => exact h.zero pos
  | insert i I new ih => simpa only [sum_insert new] using h.add (rel i) ih

theorem formula (h : Graded Rel) (pos : 0 < D) (hR : 0 < R) (rel : ∀ i, Rel D (y i) (z i)) :
    Rel (D * R) (Ψ R y) (Ψ R z) := by
  induction R using halving_induction generalizing y z with
  | leaf R small => simpa only [Ψ_leaf le_rfl, le_antisymm small hR, mul_one] using rel 0
  | node R large left right =>
    rw [Ψ_node large, Ψ_node large]
    refine h.sum (Nat.mul_pos pos hR) (fun i => ?_) _
    rw [show D * R = D * ((R + 1) / 2) + D * (R / 2) by rw [← mul_add]; congr 1; omega]
    exact h.mul (left (by omega) fun _ => rel _) (right (by omega) fun _ => rel _)

/-- What holds for the variables in degree 1 holds for the pattern in degree `2R + 3`. -/
theorem pattern {α : Type*} {Rel : ℕ → (α → A) → B → Prop} {y : ℕ → α → A} (h : Graded Rel) (hR : 0 < R)
    (rel : ∀ i, Rel 1 (y i) (z i)) : Rel (2 * R + 3) (fun x => Φ T R g (y · x)) (Φ T R g z) := by
  rw [← show Φ T R g y = fun x => Φ T R g (y · x) from funext fun x => map_Φ (Pi.evalRingHom _ x) y, add_comm]
  exact h.mul (h.mul (h.mul (rel 0) (rel 1)) (rel 3))
    (h.formula two_pos hR fun _ => h.sum two_pos (fun _ => h.mul (rel _) (rel _)) _)

end Graded

/-! ## Each monomial meets each block -/

/-- `Ψ` is set-multilinear: a common factor of each class of variables can be taken out. -/
theorem prod_dvd_Ψ (hR : 0 < R) {w y : ℕ → A} (h : ∀ e < leaves R, w (classOf R e) ∣ y e) :
    ∏ b ∈ range R, w b ∣ Ψ R y := by
  induction R using halving_induction generalizing w y with
  | leaf R small => simpa [le_antisymm small hR, Ψ_leaf, classOf] using h 0 (leaves_pos R)
  | node R large left right =>
    rw [Ψ_node large, show range R = range ((R + 1) / 2 + R / 2) by congr 1; omega, prod_range_add]
    refine dvd_sum fun i hi => ?_
    have product (r : ℕ) (lt : r < leaves ((R + 1) / 2) + leaves (R / 2)) :=
      h ((leaves ((R + 1) / 2) + leaves (R / 2)) * i + r) <| by
        have := Nat.mul_le_mul_left (leaves ((R + 1) / 2) + leaves (R / 2)) (Nat.le_of_lt_succ (mem_range.1 hi))
        rw [leaves_node large]
        omega
    refine mul_dvd_mul (left (by omega) fun e he => ?_) (right (by omega) fun e he => ?_)
    · have := product e (by omega)
      rw [classOf, ite_eq_right large.not_ge] at this
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_add_right _ he), he, ite_true] using this
    · have := product _ (Nat.add_lt_add_left he _)
      rw [classOf, ite_eq_right large.not_ge] at this
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.add_lt_add_left he _), (Nat.le_add_right _ e).not_gt, ite_false,
        Nat.add_sub_cancel_left, add_assoc] using this

theorem classOf_lt (hR : 0 < R) (e : ℕ) : classOf R e < R := by
  fun_induction classOf R e <;> omega

/-- `λ`, the number of switches in the pattern. The surviving rotations are this far apart. -/
def spacing (T R : ℕ) : ℕ := 3 * T * leaves R

/-- The variables `y` vanish at two of the places 0, 1 and 3, or on two neighboring blocks. -/
def VanishesTwice (R g : ℕ) (y : ℕ → A) : Prop :=
  (y 0 = 0 ∧ y 1 = 0) ∨ (y 0 = 0 ∧ y 3 = 0) ∨ (y 1 = 0 ∧ y 3 = 0) ∨
    ∃ b, b + 1 < R ∧ ∀ i, (5 + b) * g ≤ i → i < (7 + b) * g → y i = 0

namespace VanishesTwice

variable {y : ℕ → A}

/-- If the zeros are replaced by multiples of `t`, then the pattern is a multiple of `t²`. -/
theorem sq_dvd (h : VanishesTwice R g y) (fit : spacing T R ≤ g) {z : ℕ → B} {t : B} (dvd : ∀ i, y i = 0 → t ∣ z i) :
    t ^ 2 ∣ Φ T R g z := by
  rw [pow_two, Φ]
  obtain ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨b, hb, zero⟩ := h
  · exact ((mul_dvd_mul (dvd _ h) (dvd _ h')).mul_right _).mul_right _
  · exact (mul_dvd_mul ((dvd _ h).mul_right _) (dvd _ h')).mul_right _
  · exact (mul_dvd_mul ((dvd _ h).mul_left _) (dvd _ h')).mul_right _
  have two_classes : ∏ a ∈ range R, (if a ∈ ({b, b + 1} : Finset ℕ) then t else 1) = t * t := by
    rw [prod_ite_mem, inter_eq_right.2 (by simp [insert_subset_iff]; omega), prod_pair (by omega)]
  refine (two_classes ▸ prod_dvd_Ψ (by omega) fun e he => ?_ : t * t ∣ _).mul_left _
  split_ifs with mem
  · refine dvd_sum fun c hc => Dvd.dvd.mul_left (dvd _ ?_) _
    have : c < g := (mem_Ico.1 hc).2.trans_le ((Nat.mul_le_mul_left _ he).trans fit)
    simp only [mem_insert, mem_singleton] at mem
    obtain same | same := mem <;> apply zero <;> simp only [same, add_mul] <;> omega
  · exact one_dvd _

theorem pattern (h : VanishesTwice R g y) (fit : spacing T R ≤ g) : Φ T R g y = 0 := by
  simpa using h.sq_dvd fit (z := y) (t := 0) fun _ zero => zero ▸ dvd_rfl

theorem derivative (h : VanishesTwice R g y) (fit : spacing T R ≤ g) (δ : ℕ → A) : Φ' T R g y δ = 0 :=
  X_pow_dvd_iff.1 (h.sq_dvd fit fun i zero => by rw [zero, map_zero, zero_add]; exact dvd_mul_right ..) 1 one_lt_two

end VanishesTwice

end AffineExtractors
