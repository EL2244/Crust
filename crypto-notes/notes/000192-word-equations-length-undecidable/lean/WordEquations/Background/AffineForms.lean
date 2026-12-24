import WordEquations.Definitions

/-! # Operations on affine forms, and the functions that affine forms define -/

namespace WordEquations

variable {ι κ : Type}

namespace AffineForm

/-- The form `x i`. -/
def unknown (i : ι) : AffineForm ι := ⟨[(1, i)], 0⟩

/-- The difference of two forms. -/
def sub (f g : AffineForm ι) : AffineForm ι := ⟨f.terms ++ g.terms.map fun t => (-t.1, t.2), f.const - g.const⟩

/-- Puts the unknown `φ i` in place of the unknown `i`. -/
def rename (φ : ι → κ) (f : AffineForm ι) : AffineForm κ := ⟨f.terms.map fun t => (t.1, φ t.2), f.const⟩

@[simp] theorem eval_nil (c : ℤ) (x : ι → ℕ) : eval ⟨[], c⟩ x = c := by simp [eval]

@[simp] theorem eval_cons (t : ℤ × ι) (l : List (ℤ × ι)) (c : ℤ) (x : ι → ℕ) :
    eval ⟨t :: l, c⟩ x = t.1 * x t.2 + eval ⟨l, c⟩ x := by simp [eval, add_assoc]

@[simp] theorem eval_unknown (i : ι) (x : ι → ℕ) : (unknown i).eval x = x i := by simp [unknown]

@[simp] theorem eval_sub (f g : AffineForm ι) (x : ι → ℕ) : (f.sub g).eval x = f.eval x - g.eval x := by
  obtain ⟨l, c⟩ := g
  induction l <;> simp [sub, eval] at * <;> omega

@[simp] theorem eval_rename (φ : ι → κ) (f : AffineForm ι) (x : κ → ℕ) :
    (f.rename φ).eval x = f.eval fun i => x (φ i) := by simp [rename, eval, Function.comp_def]

/-- A form depends only on the unknowns that it mentions. -/
theorem eval_congr {f : AffineForm ι} {x y : ι → ℕ} (h : ∀ t ∈ f.terms, x t.2 = y t.2) : f.eval x = f.eval y := by
  unfold eval
  congr 2
  exact List.map_congr_left fun t ht => by simp only [h t ht]

end AffineForm

/-- The function `f` is given by an affine form with integer coefficients. -/
def Affine (f : (ι → ℕ) → ℤ) : Prop := ∃ F : AffineForm ι, ∀ x, F.eval x = f x

namespace Affine

variable {f g : (ι → ℕ) → ℤ}

theorem unknown (i : ι) : Affine fun x => x i := ⟨.unknown i, by simp⟩

theorem const (c : ℤ) : Affine fun _ : ι → ℕ => c := ⟨⟨[], c⟩, by simp⟩

theorem rename (hf : Affine f) (φ : ι → κ) : Affine fun x => f fun i => x (φ i) :=
  let ⟨F, hF⟩ := hf
  ⟨F.rename φ, by simp [hF]⟩

theorem sub : Affine f → Affine g → Affine fun x => f x - g x
  | ⟨F, hF⟩, ⟨G, hG⟩ => ⟨F.sub G, by simp [hF, hG]⟩

theorem add (hf : Affine f) (hg : Affine g) : Affine fun x => f x + g x := by
  simpa using hf.sub ((const 0).sub hg)

theorem const_mul (c : ℤ) (hf : Affine f) : Affine fun x => c * f x := by
  induction c using Int.induction_on with
  | zero => simpa using const 0
  | succ n ih => simpa [add_mul] using ih.add hf
  | pred n ih => simpa [sub_mul] using ih.sub hf

end Affine

/-- Proves that a function is affine from its shape, and from the given facts. -/
macro "affine" "[" hs:term,* "]" : tactic =>
  `(tactic| repeat' with_reducible first
    | exact Affine.unknown _ | exact Affine.const _ $[| exact $hs]* $[| exact Affine.rename $hs _]*
    | refine Affine.add ?_ ?_ | refine Affine.sub ?_ ?_ | refine Affine.const_mul _ ?_)

end WordEquations
