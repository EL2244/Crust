import ShannonKEM.Definitions.Programs
import ShannonKEM.Specification.Equations
import Shared.Probability.Basic
/-!
# Matrices as families of columns

The solver selects, resamples and adds columns, so here a matrix is the family of its columns. This
file also has the rules by which uniform families are split and rearranged.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Sum Function
variable {α β ρ ρ' J J' : Type}

theorem bit_cases : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

variable [Fintype α] [Fintype J] [Fintype J']

/-- The sum of the columns that `z` selects. -/
def combine (z : Bits J) (C : J → Bits ρ) : Bits ρ := ∑ j, if z j = 1 then C j else 0

theorem map_combine (φ : Bits ρ →+ Bits ρ') (z : Bits J) (C : J → Bits ρ) :
    φ (combine z C) = combine z fun j => φ (C j) := by
  simp only [combine, map_sum, apply_ite φ, map_zero]

theorem combine_zero (C : J → Bits ρ) : combine 0 C = 0 := by simp [combine]

theorem combine_sum (z : Bits (J ⊕ J')) (C : J ⊕ J' → Bits ρ) :
    combine z C = combine (z ∘ inl) (C ∘ inl) + combine (z ∘ inr) (C ∘ inr) :=
  Fintype.sum_sum_type _

theorem combine_apply (z : Bits J) (C : J → Bits ρ) (i : ρ) : combine z C i = (C · i) ⬝ᵥ z := by
  rw [combine, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rcases bit_cases (z j) with h | h <;> simp [h]

theorem combine_add (z z' : Bits J) (C : J → Bits ρ) :
    combine (z + z') C = combine z C + combine z' C :=
  funext fun i => by simp [combine_apply]

theorem combine_single [DecidableEq J] (j : J) (C : J → Bits ρ) : combine (Pi.single j 1) C = C j :=
  funext fun i => by simp [combine_apply]

/-- The syndrome `(u, 0) + C v` of `e = (u, v)`. -/
def syn (C : J → Bits (α ⊕ β)) (e : Bits (α ⊕ J)) : Bits (α ⊕ β) :=
  (e ∘ inl ⧺ (0 : Bits β)) + combine (e ∘ inr) C

/-- The positions of the ones. -/
abbrev ones (e : Bits J) : Finset J := univ.filter (e · = 1)

theorem ones_injective : Injective (ones : Bits J → Finset J) := fun e e' h => funext fun j =>
  (by decide : ∀ a b : Bit, (a = 1 ↔ b = 1) → a = b) _ _ (by simpa using Finset.ext_iff.1 h j)

/-- The vectors of weight `t`. -/
abbrev Sparse (J : Type) [Fintype J] (t : ℕ) : Type := {e : Bits J // (ones e).card = t}

theorem card_sparse [DecidableEq J] (t : ℕ) : Fintype.card (Sparse J t) = (Fintype.card J).choose t := by
  rw [← card_univ (α := J), ← card_powersetCard, ← card_univ]
  refine Finset.card_bij (fun e _ => ones e.1) (fun e _ => mem_powersetCard.2 ⟨subset_univ _, e.2⟩)
    (fun _ _ _ _ h => Subtype.ext (ones_injective h)) fun s hs => ?_
  have : ones (fun j => if j ∈ s then 1 else 0) = s := by ext j; by_cases h : j ∈ s <;> simp [h]
  exact ⟨⟨_, (congrArg _ this).trans (mem_powersetCard.1 hs).2⟩, mem_univ _, this⟩

/-! ## Uniform families -/

section
variable {Ω Ω' ι κ : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite ι] [Finite κ]

theorem ex_of_inverse (f : Ω' → Ω) (g : Ω → Ω') (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y)
    (φ : Ω → ℝ) : (unif Ω).ex φ = (unif Ω').ex fun x => φ (f x) :=
  (ex_unif_equiv ⟨f, g, left, right⟩ φ).symm

theorem ex_append (φ : (ι ⊕ κ → Ω) → ℝ) :
    (unif (ι ⊕ κ → Ω)).ex φ = (unif (ι → Ω)).ex fun x => (unif (κ → Ω)).ex fun y => φ (x ⧺ y) :=
  (ex_of_inverse (fun p : (ι → Ω) × (κ → Ω) => p.1 ⧺ p.2) (fun z => (z ∘ inl, z ∘ inr))
    (fun _ => rfl) (fun z => by funext i; cases i <;> rfl) φ).trans (ex_unif_pair _)

theorem ex_option [Finite (Option ι)] (φ : (Option ι → Ω) → ℝ) : (unif (Option ι → Ω)).ex φ =
    (unif (ι → Ω)).ex fun x => (unif Ω).ex fun a => φ fun o => o.elim a x :=
  (ex_of_inverse (fun (p : (ι → Ω) × Ω) (o : Option ι) => o.elim p.2 p.1)
    (fun z => (z ∘ some, z none)) (fun _ => rfl) (fun z => by funext i; cases i <;> rfl) φ).trans
    (ex_unif_pair _)

theorem ex_select {σ : κ → ι} (h : Injective σ) (φ : (κ → Ω) → ℝ) :
    (unif (ι → Ω)).ex (fun x => φ (x ∘ σ)) = (unif (κ → Ω)).ex φ := by
  rw [unif_pi fun _ : ι => Ω, unif_pi fun _ : κ => Ω]
  exact congrArg (Law.ex · φ) (Law.pi_map_comp (fun _ : ι => unif Ω) h)

theorem ex_update [DecidableEq ι] (i : ι) (φ : (ι → Ω) → ℝ) :
    (unif (ι → Ω)).ex (fun x => (unif Ω).ex fun a => φ (update x i a)) = (unif (ι → Ω)).ex φ := by
  rw [unif_pi fun _ : ι => Ω]
  exact (Law.ex_pi_update (fun _ : ι => unif Ω) i φ).symm

theorem ex_overwrite [DecidableEq ι] (s : Finset ι) (φ : (ι → Ω) → ℝ) :
    (unif (ι → Ω)).ex (fun x => (unif (s → Ω)).ex fun y =>
      φ fun i => if h : i ∈ s then y ⟨i, h⟩ else x i) = (unif (ι → Ω)).ex φ := by
  simp only [← ex_select (Subtype.val_injective (p := (· ∈ s))), comp_apply, dite_eq_ite]
  rw [unif_pi fun _ : ι => Ω]
  exact congrArg (Law.ex · φ) (Law.pi_resample (fun _ : ι => unif Ω) (· ∈ s))

theorem ex_mem {A : Type} (μ : Law A) {φ : A → ℝ} (h : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) :
    0 ≤ μ.ex φ ∧ μ.ex φ ≤ 1 := ⟨μ.const_le_ex (h · |>.1), μ.ex_le_const (h · |>.2)⟩

end
end ShannonKEM.KEM.Solver
