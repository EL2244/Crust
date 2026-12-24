import PlantedXor.Factoring.Products
import PlantedXor.Factoring.Shifts
import PlantedXor.Lookup.Field

/-!
# Shifting in stages

A shift can be done one digit at a time. A stage touches only that digit and the number of the block, so a sum of lookups
is a product whose secret factors touch four digits.
-/

noncomputable section
namespace PlantedXor.Factoring
open Complexity Cryptography Filter
open scoped Kronecker

set_option synthInstance.maxSize 2048

variable {D : ℕ} {α : Type} [Setting D α] {P S T A B I : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)] [∀ a, Coded (T a)]
  [∀ a, Fintype (T a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)] [∀ a, Coded (I a)]
  [∀ a, Fintype (I a)] {Λ σ ι h : ℕ}

/-- There are `q` lookups and `q² - 1` scalars, which leaves room for the public block. -/
theorem sized_blocks : Sized (fun a : α => Option (Fin (q a) × Scalar a)) 3 := by
  have scalars := (Sized.scalar (α := α)).listed
  refine ⟨by fast, .of_forall fun a => ?_⟩
  rw [Finite.card_option, Nat.card_prod, Nat.card_fin, pow_succ' (q a) 2]
  exact Nat.mul_lt_mul_of_pos_left (card_scalar_lt a) (q_pos a)

/-- A shift by an address of `h` digits has `h` stages. -/
theorem IsWord.shifted {M : ∀ a, P a → S a → Matrix (T a × A a × Address h a × Address h a) (B a) F2} (hM : IsWord Λ 4 ι M)
    (hT : Sized T 3) (hY : Sized (fun a => A a × Address h a × Address h a) ι) (π : ∀ a, S a → T a → Address h a)
    (hπ : Fast₂ π := by fast) : IsWord (Λ + 2 * h) 4 ι fun a p s => (M a p s).submatrix (shift (π a s)) id := by
  have stages (E : Finset (Fin h)) : IsWord (Λ + 2 * E.card) 4 ι fun a p s =>
      (M a p s).submatrix (shift fun t e => if e ∈ E then π a s t e else 0) id := by
    induction E using Finset.induction_on with
    | empty =>
      refine hM.congr rfl (.of_forall fun a p s => congrArg ((M a p s).submatrix · id) (funext fun x => ?_))
      exact congrArg (fun v => (x.1, x.2.1, v, x.2.2.2)) (funext fun e => by simp)
    | insert e E new ih =>
      refine (ih.secret_rows (hT.prod .digit) hY (fun _ x => ((x.1, x.2.2.1 e), x.2))
        (fun _ y => (y.1.1, y.2.1, fun e' => if e' = e then y.1.2 else y.2.2.1 e', y.2.2.2))
        (fun a s y => (y.1, π a s y.1 e + y.2)) (hT.prod hY).listed).congr (by rw [Finset.card_insert_of_notMem new]; rfl)
        (.of_forall fun a p s => congrArg ((M a p s).submatrix · id) (funext fun x => ?_))
      refine congrArg (fun v => (x.1, x.2.1, v, x.2.2.2)) (funext fun e' => ?_)
      by_cases eq : e' = e <;> simp [eq, new]
  exact (stages .univ).congr (by simp) (.of_forall fun a p s => by simp only [Finset.mem_univ, ite_true])

variable [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (I a)]

/-- Multiplying by a public matrix plus `q` lookups, on exactly the spare digits that they need. -/
theorem IsWord.lookups_mul {M : ∀ a, P a → S a → Matrix (A a × Address h a × Address h a) (B a) F2} (hM : IsWord Λ 4 ι M)
    (hY : Sized (fun a => A a × Address h a × Address h a) ι)
    (summand : ∀ a, P a → Matrix (A a × Address h a × Address h a) (A a × Address h a × Address h a) F2)
    (f : ∀ a, P a → Address h a → Matrix (A a) (A a) F2) (π : ∀ a, S a → Fin (q a) → Address h a)
    (hsummand : Fast summand := by fast) (hf : Fast₂ f := by fast) (hπ : Fast₂ π := by fast) :
    IsWord (Λ + 4 * h) 4 ι fun a p s =>
      (summand a p + (∑ i, f a p (π a s i)) ⊗ₖ (1 : Matrix (Address h a × Address h a) (Address h a × Address h a) F2)) *
        M a p s := by
  obtain ⟨scale, extension, hscale, hextension, corrects⟩ := exists_selfCorrects α h
  have addresses := (Sized.address (α := α) h).listed
  have indices := hY.listed
  have allIndices := (sized_blocks.prod hY).listed
  have hspread : PTime code fun a => spread (A := A a) (scale a) (Fin (q a)) := by fast
  have first := (hM.public_mul (fun a _ => spread (A := A a) (scale a) (Fin (q a))) hspread.weaken).shifted sized_blocks hY
    fun a s t => -blockAddress (π a s) t
  have second := (first.public_mul fun a p => tables (extension a) (Fin (q a)) (Scalar a) (summand a p) (f a p)).shifted
    sized_blocks hY fun a s t => blockAddress (π a s) t
  refine (second.public_mul (fun a _ => (spread (A := A a) (scale a) (Fin (q a))).transpose)
    (PTime.transpose indices hspread).weaken).congr (by omega) (corrects.mono fun a corrects p s => ?_)
  rw [sum_lookups_eq corrects]
  simp only [← pickRows_mul, Matrix.mul_assoc]

/-- The same with any `ι ≥ 2 h` spare digits. -/
theorem IsWord.spare_lookups_mul {M : ∀ a, P a → S a → Matrix (A a × I a) (B a) F2} (hM : IsWord Λ 4 (σ + ι) M)
    (hA : Sized A σ) (hI : Sized I ι) (spare : 2 * h ≤ ι) (summand : ∀ a, P a → Matrix (A a × I a) (A a × I a) F2)
    (f : ∀ a, P a → Address h a → Matrix (A a) (A a) F2) (π : ∀ a, S a → Fin (q a) → Address h a)
    (hsummand : Fast summand := by fast) (hf : Fast₂ f := by fast) (hπ : Fast₂ π := by fast) :
    IsWord (Λ + 4 * h) 4 (σ + ι) fun a p s =>
      (summand a p + (∑ i, f a p (π a s i)) ⊗ₖ (1 : Matrix (I a) (I a) F2)) * M a p s := by
  obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le spare
  have small := hA.listed
  have others := hI.listed
  have addresses := (Sized.address (α := α) h).listed
  obtain ⟨ψ, hψ, inj⟩ : Embeds I fun a => Fin (q a ^ rest) × Address h a × Address h a :=
    embeds_of_le hI (fun a => (⟨0, Nat.pow_pos (q_pos a)⟩, 0, 0)) fun a => by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, card_address, ← pow_add, ← pow_add]
      exact q_pow_le a (by omega)
  obtain ⟨χ, hχ, eq⟩ : ∃ χ : ∀ a, A a × I a → (A a × Fin (q a ^ rest)) × Address h a × Address h a, Fast χ ∧
      ∀ a x, χ a x = ((x.1, (ψ a x.2).1), (ψ a x.2).2) :=
    ⟨fun a x => ((x.1, (ψ a x.2).1), (ψ a x.2).2), by fast, fun _ _ => rfl⟩
  have inner := (hM.public_mul fun a _ => pickCols (χ a)).lookups_mul
    (((hA.prod (.digits rest)).prod ((Sized.address h).prod (.address h))).mono (by omega))
    (fun a p => extend (χ a) (χ a) (summand a p))
    (fun a p k => f a p k ⊗ₖ (1 : Matrix (Fin (q a ^ rest)) (Fin (q a ^ rest)) F2)) π
  refine (inner.rows χ).congr rfl (inj.mono fun a inj p s => ?_)
  have injective : Function.Injective (χ a) := fun x y same => by
    simp only [eq, Prod.mk.injEq] at same
    exact Prod.ext same.1.1 (inj (Prod.ext same.1.2 same.2))
  rw [← pickRows_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← submatrix_eq_mul]
  refine congrArg (· * M a p s) (Matrix.ext fun x y => ?_)
  rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply, extend_apply injective injective]
  have split : x.2 = y.2 ↔ (ψ a x.2).1 = (ψ a y.2).1 ∧ (ψ a x.2).2 = (ψ a y.2).2 := inj.eq_iff.symm.trans Prod.ext_iff
  by_cases first : (ψ a x.2).1 = (ψ a y.2).1 <;> simp [eq, Matrix.sum_apply, Matrix.one_apply, split, first]

end PlantedXor.Factoring
