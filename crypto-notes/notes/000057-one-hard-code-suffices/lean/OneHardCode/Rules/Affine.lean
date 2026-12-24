import Mathlib
import Shared.LinearAlgebra.Definitions.Matrices
import Shared.Complexity.Math.F2

/-!
# Affine functions of a random variable

Nearly every reduction in the paper is an affine map of its challenge, once all independent coins are fixed.
-/

noncomputable section
namespace OneHardCode
open Complexity

variable {Ω Ω' A A' V W K K' : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup V] [AddCommGroup W]

/-- The random variable `f` is an affine function of the random variable `σ`. -/
def AffineIn (σ : Ω → A) (f : Ω → V) : Prop := ∃ (ℓ : A →+ V) (c : V), ∀ ω, f ω = ℓ (σ ω) + c

/-- An affine map. -/
abbrev Affine (f : A → V) : Prop := AffineIn (fun x : A => x) f

namespace AffineIn
variable {σ : Ω → A} {f g : Ω → V}

protected theorem refl (σ : Ω → A) : AffineIn σ σ := ⟨.id A, 0, fun _ => (add_zero _).symm⟩

theorem const (c : V) : AffineIn σ fun _ => c := ⟨0, c, fun _ => (zero_add c).symm⟩

theorem congr (hf : AffineIn σ f) (h : ∀ ω, g ω = f ω) : AffineIn σ g := funext h ▸ hf

theorem add (hf : AffineIn σ f) (hg : AffineIn σ g) : AffineIn σ fun ω => f ω + g ω := by
  obtain ⟨ℓ, c, hf⟩ := hf
  obtain ⟨ℓ', c', hg⟩ := hg
  exact ⟨ℓ + ℓ', c + c', fun ω => by simp only [hf, hg]; exact add_add_add_comm _ _ _ _⟩

theorem additive (hf : AffineIn σ f) (φ : V → W) (hφ : ∀ x y, φ (x + y) = φ x + φ y) : AffineIn σ fun ω => φ (f ω) := by
  obtain ⟨ℓ, c, hf⟩ := hf
  exact ⟨(AddMonoidHom.mk' φ hφ).comp ℓ, φ c, fun ω => by simp only [hf, hφ]; rfl⟩

theorem sub (hf : AffineIn σ f) (hg : AffineIn σ g) : AffineIn σ fun ω => f ω - g ω :=
  (hf.add (hg.additive Neg.neg neg_add)).congr fun _ => sub_eq_add_neg _ _

/-- An affine function of an affine function of `σ`. -/
theorem trans {h : Ω → W} (hf : AffineIn σ f) (hh : AffineIn f h) : AffineIn σ h := by
  obtain ⟨ℓ, c, hh⟩ := hh
  exact ((hf.additive ℓ (map_add ℓ)).add (const c)).congr hh

/-- Change of the sample space. -/
theorem comap (hf : AffineIn σ f) (e : Ω' → Ω) : AffineIn (fun ω => σ (e ω)) fun ω => f (e ω) :=
  hf.imp fun _ h => h.imp fun _ h _ => h _

theorem map {φ : V → W} (hf : AffineIn σ f) (hφ : Affine φ) : AffineIn σ fun ω => φ (f ω) := hf.trans (hφ.comap f)

/-- What is affine in a part `σ'` of `σ` is affine in `σ`. -/
theorem through {σ' : Ω' → A'} {f' : Ω' → V} (e : Ω → Ω') (hf : AffineIn σ' f') (hσ : AffineIn σ fun ω => σ' (e ω)) :
    AffineIn σ fun ω => f' (e ω) := hσ.trans (hf.comap e)

theorem sum {ι : Type} (s : Finset ι) {f : Ω → ι → V} (h : ∀ i, AffineIn σ fun ω => f ω i) :
    AffineIn σ fun ω => ∑ i ∈ s, f ω i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | insert i s hi ih => exact ((h i).add ih).congr fun _ => Finset.sum_insert hi

theorem pi {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] {f : Ω → ∀ i, V i} (h : ∀ i, AffineIn σ fun ω => f ω i) :
    AffineIn σ f := by
  choose ℓ c h using h
  exact ⟨AddMonoidHom.pi ℓ, c, fun ω => funext fun i => h i ω⟩

theorem entries {p m : Type} {f : Ω → Matrix p m F2} (h : ∀ i j, AffineIn σ fun ω => f ω i j) : AffineIn σ f :=
  pi (V := fun _ => m → F2) fun i => pi (h i)

theorem pair {g : Ω → W} (hf : AffineIn σ f) (hg : AffineIn σ g) : AffineIn σ fun ω => (f ω, g ω) :=
  ((hf.additive (fun x => ((x, 0) : V × W)) (by simp)).add (hg.additive (fun y => (0, y)) (by simp))).congr (by simp)

theorem fst {f : Ω → V × W} (h : AffineIn σ f) : AffineIn σ fun ω => (f ω).1 := h.additive Prod.fst fun _ _ => rfl

theorem snd {f : Ω → V × W} (h : AffineIn σ f) : AffineIn σ fun ω => (f ω).2 := h.additive Prod.snd fun _ _ => rfl

theorem ite (c : Prop) [Decidable c] (hf : c → AffineIn σ f) (hg : ¬c → AffineIn σ g) :
    AffineIn σ fun ω => if c then f ω else g ω := by
  by_cases h : c
  · exact (hf h).congr fun _ => ite_eq_left h
  · exact (hg h).congr fun _ => ite_eq_right h

theorem sumElim {f : Ω → K → V} {g : Ω → K' → V} (hf : AffineIn σ f) (hg : AffineIn σ g) :
    AffineIn σ fun ω => Sum.elim (f ω) (g ω) :=
  pi fun
    | .inl k => hf.additive (· k) fun _ _ => rfl
    | .inr k => hg.additive (· k) fun _ _ => rfl

theorem fromRows {p p' m : Type} {f : Ω → Matrix p m F2} {g : Ω → Matrix p' m F2} (hf : AffineIn σ f)
    (hg : AffineIn σ g) : AffineIn σ fun ω => (f ω).fromRows (g ω) := sumElim (V := m → F2) hf hg

theorem fromCols {p m m' : Type} {f : Ω → Matrix p m F2} {g : Ω → Matrix p m' F2} (hf : AffineIn σ f)
    (hg : AffineIn σ g) : AffineIn σ fun ω => (f ω).fromCols (g ω) :=
  entries fun i => fun
    | .inl k => hf.additive (· i k) fun _ _ => rfl
    | .inr k => hg.additive (· i k) fun _ _ => rfl

end AffineIn

/-! ## Codewords -/

/-- The paper's `A(s)`: the combination of the public elements `A k` with the secret coefficients `s k`. -/
def codeword [Module F2 V] [Fintype K] (A : K → V) (s : K → F2) : V := Fintype.linearCombination F2 A s

variable [Module F2 V] [Module F2 W] [Fintype K] [Fintype K']

theorem codeword_def (A : K → V) (s : K → F2) : codeword A s = ∑ k, s k • A k := rfl

theorem codeword_add_left (A B : K → V) (s : K → F2) : codeword (A + B) s = codeword A s + codeword B s :=
  (Fintype.bilinearCombination F2 F2).map_add₂ A B s

theorem codeword_add (A : K → V) (s s' : K → F2) : codeword A (s + s') = codeword A s + codeword A s' := map_add _ s s'

theorem codeword_smul (A : K → V) (c : F2) (s : K → F2) : codeword A (c • s) = c • codeword A s := map_smul _ c s

@[simp] theorem codeword_zero (A : K → V) : codeword A 0 = 0 := map_zero _

@[simp] theorem codeword_zero_left (s : K → F2) : codeword (0 : K → V) s = 0 := (Fintype.bilinearCombination F2 F2).map_zero₂ s

theorem codeword_sum {ι : Type} (A : K → V) (I : Finset ι) (s : ι → K → F2) :
    codeword A (∑ i ∈ I, s i) = ∑ i ∈ I, codeword A (s i) := map_sum _ s I

@[simp] theorem codeword_single [DecidableEq K] (A : K → V) (k : K) : codeword A (Pi.single k 1) = A k := by simp [codeword]

theorem codeword_sumElim (A : K → V) (B : K' → V) (s : K ⊕ K' → F2) :
    codeword (Sum.elim A B) s = codeword A (fun k => s (.inl k)) + codeword B fun k => s (.inr k) :=
  Fintype.sum_sum_type _

/-- Over the field with two elements, additive maps are linear. -/
theorem map_codeword (φ : V →+ W) (A : K → V) (s : K → F2) : φ (codeword A s) = codeword (fun k => φ (A k)) s := by
  simp only [codeword_def, map_sum, ZMod.map_smul]

/-- The code that the `A k` generate. -/
abbrev code {K : Type} (A : K → V) : Submodule F2 V := .span F2 (Set.range A)

theorem mem_code {A : K → V} {x : V} : x ∈ code A ↔ ∃ s, codeword A s = x := Submodule.mem_span_range_iff_exists_fun F2

theorem self_mem_code {K : Type} (A : K → V) (k : K) : A k ∈ code A := Submodule.subset_span ⟨k, rfl⟩

end OneHardCode
