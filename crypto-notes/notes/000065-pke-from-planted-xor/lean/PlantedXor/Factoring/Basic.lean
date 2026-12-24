import PlantedXor.Factoring.Words
import PlantedXor.Masking.Procedures

/-! # Factorization procedures, and the start of the induction -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter
open scoped Kronecker

variable {D : ℕ} {α : Type} [Setting D α]

/-- A masking procedure writes every matrix with rows `A` and columns `B` exactly as a product of `Λ` factors. In each of
them the secret touches only the digits of `R`, and those of `I` are spare. -/
def Factorization (A B R I : α → Type) [∀ a, Coded (A a)] [∀ a, Finite (A a)] [∀ a, Coded (B a)] [∀ a, Finite (B a)]
    [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]
    [∀ a, DecidableEq (I a)] (Λ : ℕ) : Prop :=
  Masking fun a (_ : Unit) (M : Matrix (A a) (B a) F2) (w : Word (A a) (B a) (R a × I a) Λ)
    (Z : Fin Λ → Matrix (R a) (R a) F2) => M = wordValue w Z

namespace Factoring
universe v
variable {β : Type v} {e : β → Tree} {A B I : β → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)]
  [∀ a, Fintype (B a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]

@[ptime] theorem ptime_withSecrets {R : β → Type} [∀ a, Coded (R a)] [∀ a, Fintype (R a)] {Λ : ℕ}
    {w : ∀ a, Word (A a) (B a) (R a × I a) Λ} {Z : ∀ a, Fin Λ → Matrix (R a) (R a) F2} (hR : Listed e R) (hI : Listed e I)
    (hw : PTime e w) (hZ : PTime e Z) : PTime e fun a => withSecrets (w a) (Z a) := by
  unfold withSecrets
  polytime

@[ptime] theorem ptime_product {Λ : ℕ} {w : ∀ a, Word (A a) (B a) (I a) Λ} (hB : Listed e B) (hw : PTime e w) :
    PTime e fun a => product (w a) := by
  have hI := hw.snd.snd.rows.listed
  have middle (l : List (Fin Λ)) : PTime e fun a => (l.map (w a).2.1).prod := by
    induction l with
    | nil => exact PTime.matrixOne (.const F2) (.const F2) hI
    | cons i l ih => exact PTime.matrixMul (.const F2) (.const F2) hI (.app _ _ hw.snd.fst (.const i)) ih
  refine (PTime.matrixMul (.const F2) (.const F2) hB
    (.matrixMul (.const F2) (.const F2) hI hw.fst (middle (List.ofFn id))) hw.snd.snd).congr fun a => ?_
  rw [List.map_ofFn]
  rfl

end Factoring

open Factoring

variable {A B A' B' R I : α → Type} [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
  [∀ a, Coded (A' a)] [∀ a, Fintype (A' a)] [∀ a, Coded (B' a)] [∀ a, Fintype (B' a)] [∀ a, Coded (R a)]
  [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] {Λ m : ℕ}

/-- For large `q`, the index set `A` can be identified with a subset of `B`. -/
def Factoring.Embeds (A B : α → Type) [∀ a, Coded (A a)] [∀ a, Coded (B a)] : Prop :=
  ∃ φ : ∀ a, A a → B a, Fast φ ∧ ∀ᶠ a in large α, Function.Injective (φ a)

theorem Factoring.embeds_of_le (hA : Sized A m) (blank : ∀ a, B a) (many : ∀ a, q a ^ m ≤ Nat.card (B a))
    (hB : Listed code B := by fast) (hblank : PTime code blank := by fast) : Embeds A B :=
  let ⟨φ, hφ, inj⟩ := hA.listed.exists_injective_of_le hB hblank
  ⟨φ, hφ.unlam, hA.card_le.mono fun a le => inj a (le.trans (many a))⟩

/-- A matrix that is as small as the secrets needs one factor, and nothing is masked. -/
theorem Factorization.small (corner : ∀ a, I a) (hR : Listed code R := by fast) (hI : Listed code I := by fast)
    (hcorner : PTime code corner := by fast) : Factorization R R R I 1 := by
  refine Masking.compute (fun a _ => (pickRows fun x => (x, corner a), fun _ => 0, pickCols fun x => (x, corner a)))
    (fun _ _ M _ => M) (.of_forall fun a _ M => ?_)
  ext x y
  simp [wordValue, pickRows_mul, mul_pickCols]

/-- Smaller matrices are extended by zeros. -/
theorem Factorization.smaller (h : Factorization A' B' R I Λ) (rows : Embeds A A') (cols : Embeds B B')
    (hA : Listed code A := by fast) (hB : Listed code B := by fast) (hA' : Listed code A' := by fast)
    (hB' : Listed code B' := by fast) (hX : Listed code fun a => R a × I a := by fast) : Factorization A B R I Λ := by
  classical
  obtain ⟨φ, hφ, inj⟩ := rows
  obtain ⟨ψ, hψ, inj'⟩ := cols
  refine Masking.call h (fun _ p => p) (fun a _ M => extend (φ a) (ψ a) M)
    (fun a _ w => (w.1.submatrix (φ a) id, w.2.1, w.2.2.submatrix id (ψ a))) (fun _ _ _ _ Z => Z) ?_
  filter_upwards [inj, inj'] with a inj inj' _ M w Z eq
  ext x y
  rw [← extend_apply inj inj' M, eq]
  rfl

end PlantedXor
