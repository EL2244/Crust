import RigidMatrices.Claims.NumberedField
import RigidMatrices.Checking

/-! # Arithmetic in a field that is given by tables

Sums, powers and products of matrices are checked at polynomial cost, by looking up each step. -/

noncomputable section

namespace RigidMatrices.Claims

open Finset

instance {size : ℕ} : Data (FieldTables size) := .comap fun F => (F.zero, F.one, F.add, F.mul, F.neg, F.inv)

instance {size : ℕ} (F : NumberedField size) : Data (Element F) := .comap fun a : Fin size => a.val

instance {size : ℕ} (F : NumberedField size) : Word (Element F) := Word.comap (α := ℕ) Fin.val_injective

namespace Element

variable {Γ : Type} [Context Γ] {size n k : Γ → ℕ} {F : ∀ γ, NumberedField (size γ)} {a b : ∀ γ, Element (F γ)}

@[checkable] theorem guessable (h : PolyAccessible size) : Guessable .poly fun γ => Element (F γ) :=
  show Guessable .poly fun γ => Fin (size γ) by checkable

@[checkable] theorem enumerated (h : PolyAccessible size) : Enumerated .poly size fun γ => Element (F γ) :=
  Enumerated.fin h

/-- An operation is looked up in its table. -/
theorem lookup {D : Γ → Type} [∀ γ, Data (D γ)] (table : ∀ γ, Fin (size γ) → D γ) (ha : PolyAccessible a)
    (h : PolyAccessible table := by checkable) : PolyAccessible fun γ => table γ (a γ) :=
  Reads.app (ι := fun γ => Fin (size γ)) table a h ha

variable (hF : PolyAccessible F)
include hF

@[checkable] theorem zero : PolyAccessible fun γ => (0 : Element (F γ)) :=
  show PolyAccessible fun γ => (F γ).1.zero by checkable

@[checkable] theorem one : PolyAccessible fun γ => (1 : Element (F γ)) :=
  show PolyAccessible fun γ => (F γ).1.one by checkable

@[checkable] theorem add (ha : PolyAccessible a) (hb : PolyAccessible b) : PolyAccessible fun γ => a γ + b γ :=
  lookup (fun γ => (F γ).1.add (a γ)) hb (lookup (fun γ => (F γ).1.add) ha)

@[checkable] theorem mul (ha : PolyAccessible a) (hb : PolyAccessible b) : PolyAccessible fun γ => a γ * b γ :=
  lookup (fun γ => (F γ).1.mul (a γ)) hb (lookup (fun γ => (F γ).1.mul) ha)

@[checkable] theorem neg (ha : PolyAccessible a) : PolyAccessible fun γ => -a γ := lookup (fun γ => (F γ).1.neg) ha

@[checkable] theorem inv (ha : PolyAccessible a) : PolyAccessible fun γ => (a γ)⁻¹ := lookup (fun γ => (F γ).1.inv) ha

@[checkable] theorem sub (ha : PolyAccessible a) (hb : PolyAccessible b) : PolyAccessible fun γ => a γ - b γ :=
  (add hF ha (neg hF hb)).congr fun _ => sub_eq_add_neg _ _

/-- A sum of polynomially many terms. -/
@[checkable] theorem sum {ι : Γ → Type} [∀ γ, Data (ι γ)] [∀ γ, Fintype (ι γ)] {f : ∀ γ, ι γ → Element (F γ)}
    (hsize : PolyAccessible size) (hι : Enumerated .poly n ι) (few : PolySize n)
    (hf : PolyAccessible fun x : Σ γ, ι γ => f x.1 x.2) : PolyAccessible fun γ => ∑ i, f γ i := by
  obtain ⟨hn, nth, onto, hnth⟩ := hι
  exact ((Reads.sum_of_add (T := fun _ => 0) (f := fun γ i => f γ (nth γ i)) (guessable hsize) (zero hF)
    (by checkable) hn (by checkable)).mono few.loop).congr fun γ => ((Equiv.ofBijective _ (onto γ)).sum_comp _).symm

/-- An exponent matters only modulo the order of the multiplicative group. -/
@[checkable] theorem pow (hsize : PolyAccessible size) (small : PolySize size) (ha : PolyAccessible a)
    (hk : PolyAccessible k) : PolyAccessible fun γ => a γ ^ k γ := by
  have two (γ) : 1 < size γ := card_element (F γ) ▸ Fintype.one_lt_card
  have few : PolySize fun γ => (k γ - 1) % (size γ - 1) :=
    small.of_le _ fun γ => (Nat.mod_lt _ (Nat.sub_pos_of_lt (two γ))).le.trans (Nat.sub_le _ _)
  have reduced := (Reads.recursion (T := fun _ => 0) (n := fun γ => (k γ - 1) % (size γ - 1)) (fun γ i => a γ ^ i)
    (fun γ _ x => x * a γ) (fun _ _ => pow_succ _ _) (guessable hsize) (by checkable)
    ((one hF).congr fun _ => pow_zero _) (by checkable)).mono few.loop
  refine Reads.congr (f := fun γ => if k γ = 0 then 1 else a γ ^ ((k γ - 1) % (size γ - 1)) * a γ)
    (by checkable) fun γ => ?_
  obtain zero | ne := eq_or_ne (k γ) 0
  · rw [ite_eq_left zero, zero, pow_zero]
  rw [ite_eq_right ne, ← pow_sub_one_mul ne]
  obtain zero | ne := eq_or_ne (a γ) 0
  · rw [zero, mul_zero, mul_zero]
  · have := FiniteField.pow_card_sub_one_eq_one _ ne
    rw [card_element] at this
    rw [← pow_eq_pow_mod _ this]

/-- A product of a fixed number of matrices. -/
@[checkable] theorem matrix_prod {d : ℕ} {M : ∀ γ, Fin d → Square (n γ) (Element (F γ))} (hn : PolyAccessible n)
    (small : PolySize n) (hsize : PolyAccessible size) (hM : ∀ i, PolyAccessible fun γ => M γ i) :
    PolyAccessible fun γ => (List.ofFn (M γ)).prod := by
  induction d with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; checkable
  | succ d ih =>
    replace ih := ih fun i => hM i.succ
    simp only [List.ofFn_succ, List.prod_cons]
    checkable

/-- A sum of a fixed number of matrices. -/
@[checkable] theorem matrix_sum {ι : Type} {I : Finset ι} {M : ∀ γ, ι → Square (n γ) (Element (F γ))}
    (hn : PolyAccessible n) (hM : ∀ i, PolyAccessible fun γ => M γ i) : PolyAccessible fun γ => ∑ i ∈ I, M γ i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; checkable
  | insert i I new ih => simp only [sum_insert new]; checkable

end Element

end RigidMatrices.Claims
