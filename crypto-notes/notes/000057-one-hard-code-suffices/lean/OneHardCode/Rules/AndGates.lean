import OneHardCode.Rules.Tactics

/-!
# Counting only AND gates

Inside the proof, the size of a circuit is its number of AND gates, and XOR gates are free. This measure needs no coordinates,
and it is zero for affine maps. The file `Circuits` compares it with the usual size.
-/

noncomputable section
namespace OneHardCode
open Complexity

/-- A finite vector space over the field with two elements. -/
abbrev Space : Type 1 := FGModuleCat.{0} F2

instance (X : Space) : Finite X := Module.finite_of_finite F2

variable {X X' Y Z W : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W] {m n k : ℕ}

/-- The number of bits in an element of `X`. -/
def dim (X : Type) [AddCommGroup X] [Module F2 X] : ℕ := Module.finrank F2 X

section
variable [Module F2 X] [Finite X] [Module F2 Y] [Finite Y]

/-- A choice of coordinates. -/
def coords (X : Type) [AddCommGroup X] [Module F2 X] [Finite X] : X ≃ₗ[F2] (Fin (dim X) → F2) :=
  (Module.finBasis F2 X).equivFun

@[simp] theorem dim_F2 : dim F2 = 1 := Module.finrank_self F2
@[simp] theorem dim_prod : dim (X × Y) = dim X + dim Y := Module.finrank_prod
@[simp] theorem dim_fun {ι : Type} [Fintype ι] : dim (ι → X) = Fintype.card ι * dim X :=
  (Module.finrank_pi_fintype F2).trans (by simp [dim])
@[simp] theorem dim_matrix {ι κ : Type} [Fintype ι] [Fintype κ] : dim (Matrix ι κ F2) = Fintype.card ι * Fintype.card κ :=
  (dim_fun (X := κ → F2)).trans (by simp)

end

/-- A circuit with XOR gates and at most `n` AND gates computes `f`. -/
inductive Ands {Y : Type} [AddCommGroup Y] : ∀ {X : Type} [AddCommGroup X], (X → Y) → ℕ → Prop
  | of_affine {X : Type} [AddCommGroup X] {f : X → Y} {n : ℕ} : Affine f → Ands f n
  | gate {X : Type} [AddCommGroup X] {a b : X → F2} {g : X × F2 → Y} {n : ℕ} :
    Affine a → Affine b → Ands g n → Ands (fun x => g (x, a x * b x)) (n + 1)

/-- An affine map is determined by its values at zero and at the unit vectors. -/
theorem Affine.expand [Module F2 X] [Finite X] [Module F2 Z] {f : X → Z} (h : Affine f) (x : X) :
    f x = f 0 + ∑ i, coords X x i • (f ((coords X).symm (Pi.single i 1)) - f 0) := by
  obtain ⟨ℓ, c, h⟩ := h
  simp only [h, map_zero, zero_add, add_sub_cancel_right, ← ZMod.map_smul ℓ, ← map_sum, ← map_smul,
    ← pi_eq_sum_univ', LinearEquiv.symm_apply_apply, add_comm c]

namespace Ands

theorem affine (f : X → Y) (h : Affine f := by affine) : Ands f 0 := .of_affine h

theorem congr {f g : X → Y} (h : Ands f n) (e : ∀ x, g x = f x) : Ands g n := funext e ▸ h

theorem mono {f : X → Y} (h : Ands f n) (le : n ≤ m) : Ands f m := by
  induction h generalizing m with
  | of_affine h => exact .of_affine h
  | gate ha hb _ ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .gate ha hb (ih (by omega))

/-- An affine map before the circuit is free. -/
theorem pre {g : X → Y} (h : Ands g n) (f : X' → X) (hf : Affine f := by affine) : Ands (fun x => g (f x)) n := by
  replace hf : Affine f := hf
  induction h generalizing X' with
  | of_affine h => exact .of_affine (hf.map h)
  | gate ha hb _ ih =>
    exact .gate (hf.map ha) (hf.map hb) (ih (fun p : X' × F2 => (f p.1, p.2))
      (((AffineIn.refl fun p : X' × F2 => p).fst.map hf).pair (AffineIn.refl _).snd))

/-- The second circuit reads the input and the output of the first. -/
theorem share {f : X → Y} {g : X × Y → Z} (hf : Ands f n) (hg : Ands g m) : Ands (fun x => g (x, f x)) (m + n) := by
  induction hf with
  | of_affine h => exact (hg.pre _ ((AffineIn.refl _).pair h)).mono (by omega)
  | @gate X _ a b f n ha hb _ ih => exact .gate ha hb (ih (hg.pre fun p : (X × F2) × Y => (p.1.1, p.2)))

theorem comp {g : Y → Z} {f : X → Y} (hg : Ands g m) (hf : Ands f n) : Ands (fun x => g (f x)) (m + n) :=
  hf.share (hg.pre fun p : X × Y => p.2)

/-- An affine map after the circuit is free. -/
theorem post {f : X → Y} (h : Ands f n) (g : Y → Z) (hg : Affine g := by affine) : Ands (fun x => g (f x)) n :=
  ((affine g hg).comp h).mono (by omega)

theorem of_affineIn {f : X → Y} {g : X → Z} (h : Ands f n) (hg : AffineIn f g := by affine) : Ands g n := by
  obtain ⟨ℓ, c, e⟩ := hg
  exact (h.post (fun y => ℓ y + c) ⟨ℓ, c, fun _ => rfl⟩).congr e

theorem pair {f : X → Y} {g : X → Z} (hf : Ands f n) (hg : Ands g m) : Ands (fun x => (f x, g x)) (n + m) :=
  (hf.share ((hg.pre fun p : X × Y => p.1).share (affine fun p : (X × Y) × Z => (p.1.2, p.2)))).mono (by omega)

theorem add {f g : X → Y} (hf : Ands f n) (hg : Ands g m) : Ands (fun x => f x + g x) (n + m) :=
  (hf.pair hg).post fun p => p.1 + p.2

theorem sum {ι : Type} (s : Finset ι) {f : X → ι → Y} (h : ∀ i, Ands (fun x => f x i) n) :
    Ands (fun x => ∑ i ∈ s, f x i) (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_affine (.const 0)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact ((h i).add ih).congr fun _ => Finset.sum_insert hi

theorem pi {ι : Type} [Fintype ι] {f : X → ι → Y} (h : ∀ i, Ands (fun x => f x i) n) : Ands f (Fintype.card ι * n) := by
  classical
  exact (sum Finset.univ fun i => (h i).post fun y j => if j = i then y else 0).congr fun x => by
    funext j; simp [Finset.sum_apply]

theorem entries {ι κ : Type} [Fintype ι] [Fintype κ] {f : X → Matrix ι κ F2} (h : ∀ i j, Ands (fun x => f x i j) n) :
    Ands f (Fintype.card ι * (Fintype.card κ * n)) := pi (Y := κ → F2) fun i => pi (h i)

theorem mul {f g : X → F2} (hf : Ands f n) (hg : Ands g m) : Ands (fun x => f x * g x) (n + m + 1) :=
  ((gate (X := F2 × F2) (AffineIn.refl _).fst (AffineIn.refl _).snd (affine fun p => p.2)).comp (hf.pair hg)).mono (by omega)

theorem prod {ι : Type} (s : Finset ι) {f : X → ι → F2} (h : ∀ i, Ands (fun x => f x i) n) :
    Ands (fun x => ∏ i ∈ s, f x i) (s.card * (n + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_affine (.const 1)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact (((h i).mul ih).congr fun _ => Finset.prod_insert hi).mono (by omega)

variable [Module F2 Y] [Finite Y] [Module F2 Z] [Finite Z] [Module F2 W]

/-- A map that is affine in each of its two arguments needs one gate for each pair of their bits. -/
theorem biaffine (B : Y → Z → W) (left : ∀ z, Affine fun y => B y z := by affine) (right : ∀ y, Affine fun z => B y z := by affine) :
    Ands (fun p : Y × Z => B p.1 p.2) (dim Y * dim Z) := by
  have products : Ands (fun (p : Y × Z) i j => coords Y p.1 i * coords Z p.2 j) _ :=
    pi fun i => pi fun j => (affine fun p : Y × Z => coords Y p.1 i).mul (affine fun p : Y × Z => coords Z p.2 j)
  let d (i) (z : Z) : W := B ((coords Y).symm (Pi.single i 1)) z - B 0 z
  have zero : Affine fun z => B 0 z := right 0
  have rest : ∀ (c : _ → W) (c' : _ → _ → W), Affine fun q : (Y × Z) × (Fin (dim Y) → Fin (dim Z) → F2) =>
      B 0 q.1.2 + ∑ i, (coords Y q.1.1 i • c i + ∑ j, q.2 i j • c' i j) := fun c c' =>
    .add ((AffineIn.refl _).fst.snd.map zero) (by affine)
  refine ((products.share (affine _ (rest (d · 0) fun i j => d i ((coords Z).symm (Pi.single j 1)) - d i 0))).mono
    (by simp)).congr fun p => (Affine.expand (left p.2) p.1).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  refine (congrArg _ (Affine.expand (f := d i) ((right _).sub zero) p.2)).trans ?_
  simp only [smul_add, Finset.smul_sum, mul_smul]

/-- The same, applied to the outputs of two circuits. -/
theorem map₂ {f : X → Y} {g : X → Z} (hf : Ands f n) (hg : Ands g m) (B : Y → Z → W)
    (left : ∀ z, Affine fun y => B y z := by affine) (right : ∀ y, Affine fun z => B y z := by affine) :
    Ands (fun x => B (f x) (g x)) (dim Y * dim Z + (n + m)) := (biaffine B left right).comp (hf.pair hg)

end Ands
end OneHardCode
