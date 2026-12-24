import Shared.Complexity.Circuit.Boolean

/-!
# Circuits for linear algebra

The reductions between noisy linear equations work over any ring. Their size is measured in terms of the size `a` of one
ring operation, which is 1 for bits.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix
open Fintype (card)

/-- Addition, subtraction and multiplication in `R` have circuits with at most `a` gates. -/
structure RingCirc (R : Type) [Ring R] [Bits R] (a : ℕ) : Prop where
  add : HasCirc (fun p : R × R => p.1 + p.2) a
  sub : HasCirc (fun p : R × R => p.1 - p.2) a
  mul : HasCirc (fun p : R × R => p.1 * p.2) a

theorem ringCirc_F2 : RingCirc F2 1 :=
  have gate (op : F2 → F2 → F2) : HasCirc (fun p : F2 × F2 => op p.1 p.2) 1 := IsProj.op op (by fun_prop) (by fun_prop)
  ⟨gate _, gate _, gate _⟩

/-- In a small ring, the operations can be looked up in tables. -/
theorem ringCirc_table (R : Type) [Ring R] [Bits R] [Faithful R] [Fintype R] : RingCirc R (4 * card R ^ 2 * len R) :=
  have table (f : R × R → R) : HasCirc f (4 * card R ^ 2 * len R) :=
    (HasCirc.table f).mono (le_of_eq (by rw [Fintype.card_prod, len_prod]; ring))
  ⟨table _, table _, table _⟩

variable {X R ι κ μ : Type} [Bits X] [Bits R] [Fintype ι] [Fintype κ] [Fintype μ] {a n s t : ℕ}

theorem Noise.isProj_entry {f : X → Matrix ι κ R} (hf : IsProj f) (i : ι) (j : κ) : IsProj fun x => f x i j :=
  (IsProj.apply j).comp ((IsProj.apply (δ := fun _ : ι => κ → R) i).comp hf)

theorem Noise.isProj_matrix {f : X → Matrix ι κ R} (h : ∀ i j, IsProj fun x => f x i j) : IsProj f :=
  IsProj.pi (δ := fun _ : ι => κ → R) fun i => IsProj.pi (h i)

theorem Noise.hasCirc_matrix {f : X → Matrix ι κ R} (h : ∀ i j, HasCirc (fun x => f x i j) s) :
    HasCirc f (card ι * (card κ * s)) :=
  HasCirc.pi_const (δ := fun _ : ι => κ → R) fun i => HasCirc.pi_const (h i)

open Noise

/-- An operation applied to two matrices, entry by entry. -/
theorem Noise.hasCirc_entrywise {op : R → R → R} (h : HasCirc (fun p : R × R => op p.1 p.2) a) (hι : card ι ≤ n)
    (hκ : card κ ≤ n) {f g : X → Matrix ι κ R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => of fun i j => op (f x i j) (g x i j)) (s + t + 2 * a * n ^ 3) := by
  refine HasCirc.comp₂ (φ := fun A B : Matrix ι κ R => of fun i j => op (A i j) (B i j)) (HasCirc.mono (hasCirc_matrix
    fun i j => h.comp_proj ((isProj_entry IsProj.id.fst i j).prodMk (isProj_entry IsProj.id.snd i j))) ?_) hf hg
  calc card ι * (card κ * a) ≤ n * n * (n * (2 * a)) :=
        Nat.mul_le_mul (hι.trans (Nat.le_mul_self n)) (Nat.mul_le_mul hκ (by omega))
    _ = _ := by ring

namespace RingCirc
variable [Ring R] (h : RingCirc R a)
include h

theorem sum {J : Type} (T : Finset J) {f : J → X → R} (hf : ∀ i, HasCirc (f i) s) :
    HasCirc (fun x => ∑ i ∈ T, f i x) (T.card * (s + a)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (IsProj.const (0 : R)).hasCirc
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (h.add.comp₂ (hf i) ih).mono (le_of_eq (by ring))

theorem dotProduct {f g : X → κ → R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x ⬝ᵥ g x) (s + t + 2 * a * card κ) := by
  refine HasCirc.comp₂ (φ := fun u v : κ → R => u ⬝ᵥ v) (HasCirc.mono (h.sum Finset.univ fun i =>
    h.mul.comp_proj (f := fun p : (κ → R) × (κ → R) => (p.1 i, p.2 i)) (by fun_prop)) (le_of_eq ?_)) hf hg
  rw [Finset.card_univ]
  ring

theorem addVec {f g : X → ι → R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x + g x) (s + t + a * card ι) :=
  HasCirc.comp₂ (φ := fun u v : ι → R => u + v) (HasCirc.mono (HasCirc.pi_const fun i =>
    h.add.comp_proj (f := fun p : (ι → R) × (ι → R) => (p.1 i, p.2 i)) (by fun_prop)) (Nat.mul_comm _ _).le) hf hg

theorem subVec {f g : X → ι → R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x - g x) (s + t + a * card ι) :=
  HasCirc.comp₂ (φ := fun u v : ι → R => u - v) (HasCirc.mono (HasCirc.pi_const fun i =>
    h.sub.comp_proj (f := fun p : (ι → R) × (ι → R) => (p.1 i, p.2 i)) (by fun_prop)) (Nat.mul_comm _ _).le) hf hg

theorem mulVec {f : X → Matrix ι κ R} {g : X → κ → R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x *ᵥ g x) (s + t + 2 * a * card ι * card κ) := by
  refine HasCirc.comp₂ (φ := fun (A : Matrix ι κ R) v => A *ᵥ v) (HasCirc.mono (HasCirc.pi_const fun i =>
    h.dotProduct ((IsProj.pi (isProj_entry IsProj.id.fst i)).hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0)))
    (le_of_eq ?_)) hf hg
  ring

/-! Each operation on matrices with at most `n` rows and columns takes at most `2 a n³` gates. -/

theorem matrixAdd (hι : card ι ≤ n) (hκ : card κ ≤ n) {f g : X → Matrix ι κ R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x + g x) (s + t + 2 * a * n ^ 3) := hasCirc_entrywise h.add hι hκ hf hg

theorem matrixSub (hι : card ι ≤ n) (hκ : card κ ≤ n) {f g : X → Matrix ι κ R} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x - g x) (s + t + 2 * a * n ^ 3) := hasCirc_entrywise h.sub hι hκ hf hg

theorem matrixMul (hι : card ι ≤ n) (hκ : card κ ≤ n) (hμ : card μ ≤ n) {f : X → Matrix ι κ R} {g : X → Matrix κ μ R}
    (hf : HasCirc f s) (hg : HasCirc g t) : HasCirc (fun x => f x * g x) (s + t + 2 * a * n ^ 3) := by
  refine HasCirc.comp₂ (φ := fun (A : Matrix ι κ R) (B : Matrix κ μ R) => A * B) (HasCirc.mono (hasCirc_matrix fun i l =>
    h.dotProduct ((IsProj.pi (isProj_entry IsProj.id.fst i)).hasCirc (s := 0))
      ((IsProj.pi fun j => isProj_entry IsProj.id.snd j l).hasCirc (s := 0))) ?_) hf hg
  calc card ι * (card μ * (0 + 0 + 2 * a * card κ)) ≤ n * (n * (0 + 0 + 2 * a * n)) := by gcongr
    _ = _ := by ring

end RingCirc
end Cryptography
