import OneHardCode.Objects.Conditions
import OneHardCode.Rules.Draws

/-! # Polynomials and formulas

One notion of degree serves both for polynomials over a field and for functions of a few columns of a table. The coefficients lie in
any module, such as a space of messages, where those of an `MvPolynomial` must lie in a ring. -/

noncomputable section
namespace OneHardCode.Hinting
open Complexity

variable {X X' G G' R V W ι : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W] {d e m n : ℕ}

/-- `F x` is a polynomial of degree at most `d` in the quantities `v x i`. -/
inductive Deg [Module R V] (v : X → G → R) : ℕ → (X → V) → Prop
  | const {d : ℕ} (c : V) : Deg v d fun _ => c
  | add {d : ℕ} {F F' : X → V} : Deg v d F → Deg v d F' → Deg v d fun x => F x + F' x
  | step {d : ℕ} {F : X → V} (i : G) : Deg v d F → Deg v (d + 1) fun x => v x i • F x

/-- A polynomial function of degree at most `d`. -/
abbrev Poly [Module R V] (d : ℕ) (F : (G → R) → V) : Prop := Deg (fun x : G → R => x) d F

namespace Deg
variable [Module R V] {v : X → G → R} {F F' : X → V} {f g : X → R}

theorem congr (h : Deg v d F) (eq : ∀ x, F' x = F x) : Deg v d F' := funext eq ▸ h

theorem mono (h : Deg v d F) (le : d ≤ e) : Deg v e F := by
  induction h generalizing e with
  | const c => exact .const c
  | add _ _ ih ih' => exact (ih le).add (ih' le)
  | step i _ ih =>
    obtain ⟨e, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    exact (ih (by omega)).step i

theorem eq_const (h : Deg v d F) (zero : d = 0) (x y : X) : F x = F y := by
  induction h with
  | const c => rfl
  | add _ _ ih ih' => simp only [ih zero, ih' zero]
  | step => omega

theorem var (i : G) : Deg v 1 fun x => v x i := ((const (d := 0) (1 : R)).step i).congr (by simp)

theorem const_smul (c : R) (h : Deg v d F) : Deg v d fun x => c • F x := by
  induction h with
  | const _ => exact .const _
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ => smul_add _ _ _
  | step i _ ih => exact (ih.step i).congr fun _ => smul_comm _ _ _

theorem smul (hf : Deg v d f) (h : Deg v e F) : Deg v (e + d) fun x => f x • F x := by
  induction hf with
  | const c => exact (h.const_smul c).mono (by omega)
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ => add_smul _ _ _
  | step i _ ih => exact (ih.step i).congr fun _ => mul_smul _ _ _

theorem mul (hf : Deg v d f) (hg : Deg v e g) : Deg v (d + e) fun x => f x * g x := (hf.smul hg).mono (by omega)

theorem sum (s : Finset ι) {F : X → ι → V} (h : ∀ i, Deg v d fun x => F x i) : Deg v d fun x => ∑ i ∈ s, F x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .const 0
  | insert i s hi ih => exact ((h i).add ih).congr fun _ => Finset.sum_insert hi

theorem prod (s : Finset ι) {f : X → ι → R} (h : ∀ i, Deg v d fun x => f x i) :
    Deg v (s.card * d) fun x => ∏ i ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .const 1
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact ((h i).smul ih).congr fun _ => Finset.prod_insert hi

/-- Substituting quantities of degree one. -/
theorem comp {v' : X' → G' → R} (h : Deg v d F) (φ : X' → X) (one : ∀ i, Deg v' 1 fun x => v (φ x) i) :
    Deg v' d fun x => F (φ x) := by
  induction h with
  | const c => exact .const c
  | add _ _ ih ih' => exact ih.add ih'
  | step i _ ih => exact (one i).smul ih

theorem translate {F : (G → R) → V} (h : Poly d F) (c : G → R) : Poly d fun x => F (x + c) :=
  h.comp (· + c) fun i => (var i).add (.const (c i))

end Deg

variable [Module F2 V] [Module F2 W]

/-- The products of at most `d` of the bits `x i`. -/
def monomials (d : ℕ) (x : G → F2) (υ : Fin d → Option G) : F2 := ∏ t, (υ t).elim 1 x

/-- A polynomial is a combination of monomials. -/
theorem Deg.exists_coefficients [Fintype G] {v : X → G → F2} {F : X → V} (h : Deg v d F) :
    ∃ a : (Fin d → Option G) → V, ∀ x, F x = codeword a (monomials d (v x)) := by
  classical
  induction h with
  | const c => exact ⟨fun υ => if υ = fun _ => none then c else 0, fun x => by simp [codeword_def, monomials]⟩
  | add _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a + b, fun x => by simp only [codeword_add_left, ha, hb]⟩
  | @step d F i _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun υ' => ∑ υ : Fin d → Option G, if υ' = Fin.cons (some i) υ then a υ else 0, fun x => ?_⟩
    simp only [ha, codeword_def, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun υ _ => by simp [monomials, Fin.prod_univ_succ, mul_smul]

/-- Every function of one bit is affine. -/
theorem affine_of_bit (g : F2 → W) : Affine g :=
  ⟨.mk' (· • (g 1 - g 0)) fun _ _ => add_smul _ _ _, g 0, fun b => by rcases F2.eq_zero_or_one b with rfl | rfl <;> simp⟩

variable [AddCommGroup X] [AddCommGroup X']

/-- An affine map has degree one if the coordinates of its argument have. -/
theorem Deg.of_affine [Fintype ι] {v : X → G → F2} {bits : X → ι → F2} {F : X → V} (h : AffineIn bits F)
    (one : ∀ i, Deg v d fun x => bits x i) : Deg v d F := by
  classical
  obtain ⟨ℓ, c, h⟩ := h
  refine ((Deg.sum Finset.univ fun i => ((one i).smul (.const (d := 0) (ℓ (Pi.single i 1)))).mono (by omega)).add
    (.const c)).congr fun x => ?_
  simp only [h, ← ZMod.map_smul, ← map_sum, ← pi_eq_sum_univ']

/-- A bit chooses between two affine maps. -/
theorem ands_select [Finite V] (B : F2 → V → W) (s : X → F2) (f : X → V) (hB : ∀ b, Affine fun z => B b z := by affine)
    (hs : Affine s := by affine) (hf : Affine f := by affine) : Ands (fun x => B (s x) (f x)) (dim V) :=
  ((Ands.affine s hs).map₂ (.affine f hf) B (fun _ => affine_of_bit _) hB).mono (by simp)

/-! ## Formulas -/

variable {f g : X → F2}

theorem formula_congr (h : Formula f n) (eq : ∀ x, g x = f x) : Formula g n := funext eq ▸ h

/-- An affine map before a formula is free. -/
theorem formula_pre (h : Formula f n) (φ : X' → X) (hφ : Affine φ := by affine) : Formula (fun x => f (φ x)) n := by
  induction h with
  | leaf h => exact .leaf (AffineIn.map hφ h)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | mono _ le ih => exact ih.mono le

theorem formula_sum (s : Finset ι) {f : X → ι → F2} (h : ∀ i, Formula (fun x => f x i) n) :
    Formula (fun x => ∑ i ∈ s, f x i) (s.card * n + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Formula.leaf (.const 0)).mono (by omega)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact (formula_congr ((h i).add ih) fun _ => Finset.sum_insert hi).mono (by omega)

theorem formula_prod (s : Finset ι) {f : X → ι → F2} (h : ∀ i, Formula (fun x => f x i) n) :
    Formula (fun x => ∏ i ∈ s, f x i) (s.card * n + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Formula.leaf (.const 1)).mono (by omega)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact (formula_congr ((h i).mul ih) fun _ => Finset.prod_insert hi).mono (by omega)

/-- A formula is a circuit. -/
theorem formula_ands (h : Formula f n) : Ands f n := by
  suffices ∃ k < n, Ands f k from let ⟨_, lt, h⟩ := this; h.mono lt.le
  induction h with
  | leaf h => exact ⟨0, one_pos, .of_affine h⟩
  | add _ _ ih ih' => exact let ⟨_, _, h⟩ := ih; let ⟨_, _, h'⟩ := ih'; ⟨_, by omega, h.add h'⟩
  | mul _ _ ih ih' => exact let ⟨_, _, h⟩ := ih; let ⟨_, _, h'⟩ := ih'; ⟨_, by omega, h.mul h'⟩
  | mono _ le ih => exact ih.imp fun _ h => ⟨h.1.trans_le le, h.2⟩

end OneHardCode.Hinting
