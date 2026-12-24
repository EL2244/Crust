import EKEX.Ends.Families
import EKEX.Cost

/-! # Vectors with a given number of entries of each kind -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode
variable {p : ℕ} [Modulus p] {I J : Type} [Fintype I] [Fintype J] (kind : ZMod p → Fin 4) (ℓ : Fin 4 → ℕ)

/-- `z` has `ℓ a` entries of the kind `a`. -/
def Shaped (z : I → ZMod p) : Prop := ∀ a, #{i | kind (z i) = a} = ℓ a

/-- The number of field elements of one kind. -/
def variety (a : Fin 4) : ℕ := #{x | kind x = a}

/-- The number of such vectors. The factorials are computed by binary splitting, so that the kernel can evaluate them. -/
def ways : ℕ := (∑ a, ℓ a).factorialBinarySplitting * (∏ a, variety kind a ^ ℓ a) / ∏ a, (ℓ a).factorialBinarySplitting

/-- The entries ±1 form a kind of their own, more common than any other nonzero one. -/
def Pointed : Prop := (∀ x, kind (-x) = kind x) ∧ (∀ x, kind x = kind 1 → x = 1 ∨ x = -1) ∧ 0 < ℓ (kind 1) ∧
  ∀ c, c ≠ 0 → ℓ (kind 1) ≤ ℓ (kind c) → c = 1 ∨ c = -1

variable {kind ℓ} {ℓ' : Fin 4 → ℕ} {y z : I → ZMod p}

theorem Shaped.comp (s : Shaped kind ℓ z) (e : J ≃ I) : Shaped kind ℓ (z ∘ e) := fun a => by
  rw [← s a, card_filter, card_filter]; exact Equiv.sum_comp e fun i => if kind (z i) = a then 1 else 0

theorem Shaped.join {z : J ⊕ I → ZMod p} (s : Shaped kind ℓ (z ∘ Sum.inl)) (s' : Shaped kind ℓ' (z ∘ Sum.inr)) :
    Shaped kind (fun a => ℓ a + ℓ' a) z := fun a => by
  show _ = ℓ a + ℓ' a
  rw [← s a, ← s' a, card_filter, card_filter, card_filter, Fintype.sum_sum_type]; rfl

theorem Shaped.congr (s : Shaped kind ℓ z) (e : ∀ i, kind (y i) = kind (z i)) : Shaped kind ℓ y := by simpa only [Shaped, e] using s

theorem Shaped.exists_perm (s : Shaped kind ℓ z) (s' : Shaped kind ℓ y) : ∃ π : Equiv.Perm I, ∀ i, kind (z (π i)) = kind (y i) :=
  ⟨_, Equiv.ofFiberEquiv_map (f := fun i => kind (y i)) (g := fun i => kind (z i))
    fun a => Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, s a, s' a])⟩

theorem Pointed.rigid (P : Pointed kind ℓ) {c : ZMod p} (s : Shaped kind ℓ z) (s' : Shaped kind ℓ (c • z)) : c = 1 ∨ c = -1 := by
  by_cases c0 : c = 0
  · obtain ⟨i, m⟩ := card_pos.1 (P.2.2.1.trans_eq (s' _).symm)
    exact P.2.1 c (by simpa [c0] using (mem_filter.1 m).2)
  refine P.2.2.2 c c0 ((s _).ge.trans (le_of_le_of_eq (card_le_card fun i m => ?_) (s' _)))
  rcases P.2.1 _ (mem_filter.1 m).2 with e | e <;> simp [e, P.1]

/-- Their number is a multinomial coefficient, times the choices for each entry. -/
theorem num_shaped_mul (n : ℕ) (total : ∑ a, ℓ a = n) :
    num (Shaped (I := Fin n) kind ℓ) * ∏ a, ((ℓ a).factorial : ℝ) = n.factorial * ∏ a, (variety kind a : ℝ) ^ ℓ a := by
  classical
  induction n generalizing ℓ with
  | zero => simp [num_eq_sum, Shaped, fun a => sum_eq_zero_iff.1 total a (mem_univ a)]
  | succ n ih =>
    have first (b : Fin 4) : variety kind b * ((num fun z : Fin n → ZMod p => ∀ a, (if b = a then 1 else 0) + #{i | kind (z i) = a} = ℓ a) *
        ∏ a, ((ℓ a).factorial : ℝ)) = ℓ b * (n.factorial * ∏ a, (variety kind a : ℝ) ^ ℓ a) := by
      by_cases none : ℓ b = 0
      · rw [num_false fun z k => by simpa [none] using k b]; simp [none]
      obtain ⟨m, rfl⟩ : ∃ m : Fin 4 → ℕ, ℓ = fun a => (if b = a then 1 else 0) + m a :=
        ⟨fun a => ℓ a - if b = a then 1 else 0, funext fun a => by dsimp only; split <;> subst_vars <;> omega⟩
      have := ih (ℓ := m) (by simp [sum_add_distrib] at total; omega)
      rw [num_congr (Q := Shaped kind m) fun z => forall_congr' fun a => Nat.add_left_cancel_iff,
        prod_congr rfl (g := fun a => (if b = a then (m a + 1 : ℝ) else 1) * (m a).factorial) fun a _ => by
          by_cases e : b = a <;> simp [e, add_comm 1, Nat.factorial_succ]]
      simp only [pow_add, prod_mul_distrib, pow_ite, pow_one, pow_zero, prod_ite_eq, mem_univ, ite_true]
      push_cast; linear_combination variety kind b * (m b + 1 : ℝ) * this
    have split : num (Shaped (I := Fin (n + 1)) kind ℓ) =
        ∑ x, num fun z : Fin n → ZMod p => ∀ a, (if kind x = a then 1 else 0) + #{i | kind (z i) = a} = ℓ a := by
      rw [← num_equiv (Fin.consEquiv fun _ => ZMod p), num_eq_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => (num_eq_sum _).symm.trans (num_congr fun z => forall_congr' fun a => ?_)
      rw [card_filter, card_filter, Fin.sum_univ_succ]; rfl
    rw [split, ← sum_fiberwise' univ kind fun b => num fun z : Fin n → ZMod p => ∀ a, (if b = a then 1 else 0) + #{i | kind (z i) = a} = ℓ a,
      sum_mul, sum_congr rfl fun b _ => by rw [sum_const, nsmul_eq_mul, mul_assoc, ← variety, first], ← sum_mul, ← Nat.cast_sum, total,
      Nat.factorial_succ]
    push_cast; ring

theorem num_shaped (total : ∑ a, ℓ a = Fintype.card I) : num (Shaped (I := I) kind ℓ) = ways kind ℓ := by
  have e := num_shaped_mul (kind := kind) _ total
  have renamed : num (Shaped (I := Fin (Fintype.card I)) kind ℓ) = num (Shaped (I := I) kind ℓ) :=
    (num_equiv ((Fintype.equivFin I).arrowCongr (.refl (ZMod p))) (Shaped kind ℓ)).symm.trans (num_congr fun z =>
      ⟨fun s => (s.comp (Fintype.equivFin I)).congr fun i => congrArg (kind ∘ z) ((Fintype.equivFin I).symm_apply_apply i).symm,
        fun s => s.comp (Fintype.equivFin I).symm⟩)
  rw [renamed] at e
  rw [ways, total, ← Nat.factorial_eq_factorialBinarySplitting]
  unfold num at e ⊢
  exact congrArg _ (Nat.div_eq_of_eq_mul_left (prod_pos fun _ _ => Nat.factorial_pos _) (by exact_mod_cast e.symm)).symm

theorem exists_shaped (total : ∑ a, ℓ a = Fintype.card I) (pos : 0 < ways kind ℓ) : ∃ z : I → ZMod p, Shaped kind ℓ z := by
  by_contra n
  exact (Nat.cast_pos.2 pos).ne ((num_false (not_exists.1 n)).symm.trans (num_shaped total))

/-- If each kind that occurs is one element up to sign, a mask makes such a vector uniform. -/
theorem Shaped.law_mask {n : ℕ} {e : Fin n → ZMod p} (s : Shaped kind ℓ e) (symm : ∀ x, kind (-x) = kind x)
    (narrow : ∀ x y, 0 < ℓ (kind x) → kind x = kind y → y = x ∨ y = -x) :
    (law fun (g : Mask n) i => sign (g.2 i) * e (g.1 i)) = uniformOn (Shaped kind ℓ) := by
  refine Samples.by_symmetry (fun g => (s.comp g.1).congr fun i => by cases g.2 i <;> simp [sign, symm]) fun y z sy sz => ?_
  obtain ⟨π, same⟩ := sy.exists_perm sz
  have signed (i) : ∃ b, z i = sign b * y (π i) :=
    (narrow _ _ ((card_pos.2 ⟨π i, by simp⟩).trans_eq (sy _)) (same i)).elim (fun k => ⟨false, by simp [sign, k]⟩) fun k => ⟨true, by simp [sign, k]⟩
  choose b signs using signed
  refine ⟨fun g => (g.1 * π, fun i => xor (b i) (g.2 (π i))), fun g g' k => Prod.ext (mul_right_cancel (Prod.mk.inj k).1)
    (funext fun i => by simpa using congrFun (Prod.mk.inj k).2 (π.symm i)), fun g k => funext fun i => ?_⟩
  rw [signs, ← k]; dsimp only; cases b i <;> cases g.2 (π i) <;> simp [sign]

/-! ## A combination of two random entries -/

variable {μ : Law (ZMod p)} {a b : ZMod p}

theorem pr_combination_zero (a0 : a ≠ 0) (b0 : b ≠ 0) (w : ZMod p) : ((μ.prod μ).pr fun x => a * x.1 + b * x.2 + w = 0) ≤ μ.collision := by
  have other := (Finite.injective_iff_bijective.1 (show Function.Injective fun x => -(a * x + w) / b from
    fun x y e => by simpa [a0, b0] using e)).sum_comp fun y => μ.mass y * μ.mass y
  rw [Law.pr_prod, μ.ex_congr (ψ := fun x => μ.mass (-(a * x + w) / b)) fun x => μ.pr_congr fun y => by
    rw [eq_div_iff b0]; exact ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩, Law.collision, Law.ex_eq_sum_mass,
    Law.ex_eq_sum_mass]
  have := sum_le_sum (s := univ) fun x _ => two_mul_le_add_sq (μ.mass x) (μ.mass (-(a * x + w) / b))
  simp only [mul_assoc, ← mul_sum, sum_add_distrib, sq, other] at this
  linarith

theorem pr_combination_sign (symm : μ.mass (-1) = μ.mass 1) (a0 : a ≠ 0) (b0 : b ≠ 0) (w : ZMod p) :
    ((μ.prod μ).pr fun x => (a * x.1 + b * x.2 + w) ^ 2 = 1) ≤ 1 - μ.mass 1 ^ 2 := by
  obtain ⟨x, y, n⟩ : ∃ x y, (a * sign x + b * sign y + w) ^ 2 ≠ 1 := by
    by_contra! e
    have e1 := e false false; have e2 := e true false; have e3 := e false true; have e4 := e true true
    simp only [sign, Bool.false_eq_true, ite_true, ite_false] at e1 e2 e3 e4
    exact mul_ne_zero (pow_ne_zero 3 two_ne_zero) (mul_ne_zero a0 b0) (by linear_combination e1 - e2 - e3 + e4)
  have := (μ.prod μ).mass_le_pr (E := fun x => ¬(a * x.1 + b * x.2 + w) ^ 2 = 1) (a := (sign x, sign y)) n
  have signs (x) : μ.mass (sign x) = μ.mass 1 := by cases x <;> simp [sign, symm]
  rw [Law.pr_not, Law.mass_prod, signs, signs] at this; linarith

end EKEX.Ends
