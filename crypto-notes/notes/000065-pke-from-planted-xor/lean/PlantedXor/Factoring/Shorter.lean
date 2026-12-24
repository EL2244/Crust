import PlantedXor.Factoring.Stages
import PlantedXor.Masking.Pad

/-!
# Exact shortening of the coefficient vector (Lemma 12.2)

Once the coefficient vector is masked, the secret enters only through lookups. So in place of one secret factor we can
put a product of several that touch four digits each. These depend on the addresses alone, and are therefore the same
for all members of a family.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter
open scoped Kronecker

set_option synthInstance.maxSize 2048

namespace Factoring
variable {A B R I K N L : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Fintype K] {Λ : ℕ}

/-- After the coefficient vector has been replaced by the ciphertext `c`: a word, and a table for each of its factors. -/
def masked (w : Word A B (R × I) Λ) (Γ : Fin Λ → K → Matrix R R F2) (c : (N → K → F2) × (K → F2)) :
    Word A B (R × I) Λ × (Fin Λ → N → Matrix R R F2) :=
  (withSecrets w fun i => ∑ k, c.2 k • Γ i k, fun i n => ∑ k, c.1 n k • Γ i k)

/-- Equation (11.1), in every factor. -/
theorem wordValue_masked [Fintype L] (w : Word A B (R × I) Λ) (Γ : Fin Λ → K → Matrix R R F2) (c : (N → K → F2) × (K → F2))
    (π : L → N) : (wordValue w fun i => ∑ k, (c.2 + ∑ l, c.1 (π l)) k • Γ i k) =
      wordValue (masked w Γ c).1 fun i => ∑ l, (masked w Γ c).2 i (π l) := by
  simp only [wordValue, masked, withSecrets, Pi.add_apply, Finset.sum_apply, add_smul, Finset.sum_smul,
    Finset.sum_add_distrib, Matrix.add_kronecker, add_assoc,
    Finset.sum_comm (s := (.univ : Finset K)) (t := (.univ : Finset L))]

end Factoring

open Factoring

@[ptime] theorem Factoring.ptime_masked.{v} {β : Type v} {e : β → Tree} {A B R I K N : β → Type} [∀ a, Coded (A a)]
    [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)] [∀ a, Coded (R a)] [∀ a, Fintype (R a)] [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (N a)]
    [∀ a, Finite (N a)] {Λ : ℕ} {w : ∀ a, Word (A a) (B a) (R a × I a) Λ} {Γ : ∀ a, Fin Λ → K a → Matrix (R a) (R a) F2}
    {c : ∀ a, (N a → K a → F2) × (K a → F2)} (hR : Listed e R) (hI : Listed e I) (hw : PTime e w) (hΓ : PTime e Γ)
    (hc : PTime e c) : PTime e fun a => masked (w a) (Γ a) (c a) := by
  have addresses := hc.fst.listed
  have keys := hc.snd.listed
  unfold masked
  polytime

variable {D : ℕ} {α : Type} [Setting D α] {J K A B R I : α → Type} [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (K a)]
  [∀ a, Fintype (K a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)] [∀ a, Coded (R a)]
  [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  {Λ Λ' σ ι h w : ℕ}

/-- A product in which each secret is a sum of lookups can be refined to one whose secrets touch four digits. -/
theorem Factoring.isWord_lookups (hB : Listed code B) (hR : Sized R σ) (hI : Sized I ι) (spare : 2 * h ≤ ι)
    (long : 4 * h * Λ ≤ Λ') :
    IsWord Λ' 4 (σ + ι) fun a (p : Word (A a) (B a) (R a × I a) Λ × (Fin Λ → Address h a → Matrix (R a) (R a) F2))
      (π : Fin (q a) → Address h a) => wordValue p.1 fun i => ∑ l, p.2 i (π l) := by
  have factors (l : List (Fin Λ)) : IsWord (Λ' - 4 * h * Λ + 4 * h * l.length) 4 (σ + ι)
      fun a (p : Word (A a) (B a) (R a × I a) Λ × (Fin Λ → Address h a → Matrix (R a) (R a) F2))
        (π : Fin (q a) → Address h a) =>
        (l.map fun i => p.1.2.1 i + (∑ l, p.2 i (π l)) ⊗ₖ (1 : Matrix (I a) (I a) F2)).prod * p.1.2.2 := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.one_mul]
      exact .of_public _ 4 (hR.prod hI) hB _ PTime.var.fst.snd.snd
    | cons i l ih =>
      exact (ih.spare_lookups_mul hR hI spare (fun _ p => p.1.2.1 i) (fun _ p k => p.2 i k) fun _ π l => π l).congr
        (by rw [List.length_cons, Nat.mul_succ, Nat.add_assoc]) (.of_forall fun _ _ _ => Matrix.mul_assoc _ _ _)
  refine ((factors (List.ofFn id)).public_mul (fun _ p => p.1.1) PTime.var.fst.fst).congr (by rw [List.length_ofFn]; omega)
    (.of_forall fun _ _ _ => ?_)
  rw [List.map_ofFn]
  exact Matrix.mul_assoc _ _ _

/-- **Lemma 12.2,** for all the factors of a family of products. Their secrets are linear in one vector of `q ^ w` bits and
have `2 D w` spare digits. After masking this vector, each factor becomes `4 D w` factors whose secrets touch four digits
and do not depend on the member. -/
theorem exact_shortening (hJ : Listed code J) (hB : Listed code B) (hK : Sized K w) (hR : Sized R σ) (hI : Sized I ι)
    (hw : Admissible α w) (spare : 2 * (D * w) ≤ ι) (long : 4 * (D * w) * Λ ≤ Λ') :
    Masking fun a (p : J a → Word (A a) (B a) (R a × I a) Λ × (Fin Λ → K a → Matrix (R a) (R a) F2)) (key : K a → F2)
      (words : J a → Word (A a) (B a) (Fin (q a ^ 4) × Fin (q a ^ (σ + ι))) Λ')
      (Z : Fin Λ' → Matrix (Fin (q a ^ 4)) (Fin (q a ^ 4)) F2) =>
      ∀ j, (wordValue (p j).1 fun i => ∑ k, key k • (p j).2 i k) = wordValue (words j) Z := by
  obtain ⟨word, secrets, hword, hsecrets, value⟩ := isWord_lookups (A := A) hB hR hI spare long
  have keys := hK.listed
  have small := hR.listed
  have others := hI.listed
  have addresses := (Sized.address (α := α) (D * w)).listed
  have pad := Masking.pad (N := fun a => Address (D * w) a) hK hw (fun _ => 0) (.of_forall fun a => (card_address _ a).ge)
  refine pad.call (fun _ _ => ()) (fun _ _ key => key) (fun a p c j => word a (masked (p j).1 (p j).2 c))
    (fun a _ _ _ π => secrets a π) (value.mono fun a value p key c π eq j => ?_)
  rw [eq, wordValue_masked]
  exact value _ π

/-- The secrets of a factorization can be made small again, if they have enough spare digits. -/
theorem Factorization.shorter (first : Factorization A B R I Λ) (hR : Sized R σ) (hI : Sized I ι)
    (spare : 2 * (D * (2 * σ + 1)) ≤ ι) (long : 4 * (D * (2 * σ + 1)) * Λ ≤ Λ') (admissible : 2 * σ + 1 ≤ longest α)
    (hB : Listed code B := by fast) : Factorization A B (fun a => Fin (q a ^ 4)) (fun a => Fin (q a ^ (σ + ι))) Λ' := by
  have small := hR.listed
  -- The coefficient vector is the list of all the entries of all the secrets.
  have second := exact_shortening (J := fun _ => Unit) (A := A) (.const Unit) hB
    (((Sized.const (Fin Λ)).prod (hR.prod hR)).mono (n := 2 * σ + 1) (by omega)) hR hI ⟨by omega, admissible⟩ spare long
  refine Masking.andThen first (fun _ p => p) (fun _ _ M => M) (second.call
    (fun _ p _ => (p.2, fun i k => .of fun x y => if k = (i, x, y) then 1 else 0)) (fun _ _ s k => s.2 k.1 k.2.1 k.2.2)
    (fun _ _ words => words ()) (fun _ _ _ _ Z => Z) (.of_forall fun a p s words Z eq factored => ?_))
  refine factored.trans (Eq.trans (congrArg _ (funext fun i => Matrix.ext fun x y => ?_)) (eq ()))
  simp [Matrix.sum_apply]

end PlantedXor
