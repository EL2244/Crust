import Foundations.Bits.Strings
import Foundations.Prob.Hiding

/-! # Sums of products of lookups

A sum has one product for each `Term`, and a product has K factors. Each factor has a table of its own, with one entry for
each `Pointer`. -/

noncomputable section
namespace Mod2Mod3
open Pke Finset

variable {Term Pointer : Type} [Fintype Term] [Fintype Pointer] {K : ℕ}

/-- The sum of products of equation (2.1), for the tables T and the pointers p. -/
def lookups (T : Term × Fin K × Pointer → F2) (p : Term → Fin K → Pointer) : F2 := ∑ i, ∏ a, T (i, a, p i a)

/-- The same with an inner product of two tables in place of each lookup. -/
def pairing (A B : Term × Fin K × Pointer → F2) : F2 := ∑ i, ∏ a, ∑ π, A (i, a, π) * B (i, a, π)

/-- The pointers, written as unit vectors. -/
def unitVectors [DecidableEq Pointer] (p : Term → Fin K → Pointer) : Term × Fin K × Pointer → F2 :=
  fun t => if t.2.2 = p t.1 t.2.1 then 1 else 0

/-- A lookup is the inner product of a table with a unit vector. -/
theorem pairing_unitVectors [DecidableEq Pointer] (T : Term × Fin K × Pointer → F2) (p : Term → Fin K → Pointer) :
    pairing T (unitVectors p) = lookups T p := by
  simp [pairing, unitVectors, lookups]

/-- F has the form (2.1), with at most 2^b products of K lookups in tables of at most 2^b entries. The tables depend only on
the key and the pointers only on the input, and a lookup in a fixed table has a circuit of size 2^b. -/
def SumOfProducts {Key X : Type} [Bits X] (F : Key → X → F2) (K b : ℕ) : Prop :=
  ∃ (Term Pointer : Type) (_ : Fintype Term) (_ : Fintype Pointer)
    (table : Key → Term × Fin K × Pointer → F2) (pointer : X → Term → Fin K → Pointer),
    Fintype.card Term ≤ 2 ^ b ∧ Fintype.card Pointer ≤ 2 ^ b ∧
      (∀ i a (T : Pointer → F2), HasCirc (fun x => T (pointer x i a)) (2 ^ b)) ∧
      ∀ k x, F k x = lookups (table k) (pointer x)

theorem SumOfProducts.comp_key {Ω Key X : Type} [Bits X] {F : Key → X → F2} {K b : ℕ} (h : SumOfProducts F K b)
    (key : Ω → Key) : SumOfProducts (fun ω => F (key ω)) K b :=
  let ⟨Term, Pointer, _, _, table, pointer, terms, entries, cheap, form⟩ := h
  ⟨Term, Pointer, ‹_›, ‹_›, fun ω => table (key ω), pointer, terms, entries, cheap, fun ω => form (key ω)⟩

/-- Any 2^Λ uniform inputs and their values under a random key are pseudorandom at level Λ, that is, for circuits of size 2^Λ and
up to the advantage 2^-Λ. -/
def PseudorandomValues {Ω X : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Finite X] [Nonempty X] (F : Ω → X → F2) (Λ : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 ^ Λ →
    Pseudorandom (2 ^ Λ) (1 / 2 ^ Λ) fun ω : (I → X) × Ω => (ω.1, fun i => F ω.2 (ω.1 i))

/-- Definition 11.2, with products as the terms. Some random matrix with 4^N rows and 2^N columns is pseudorandom at level L,
although each entry is a sum of at most 2^b products of K lookups, whose tables depend only on the row and whose pointers
depend only on the column. The K tables of a product have at most 2^b entries together. -/
def LookupMatrix (N K b L : ℕ) : Prop :=
  ∃ (Ω Term Pointer : Type) (_ : Finite Ω) (_ : Nonempty Ω) (_ : Fintype Term) (_ : Fintype Pointer)
    (table : Ω → V N × V N → Term × Fin K × Pointer → F2) (pointer : Ω → V N → Term → Fin K → Pointer),
    Fintype.card Term ≤ 2 ^ b ∧ K * Fintype.card Pointer ≤ 2 ^ b ∧
      Pseudorandom (2 ^ L) (1 / 2 ^ L) fun ω row column => lookups (table ω row) (pointer ω column)

theorem LookupMatrix.mono {N b b' L L' : ℕ} (h : LookupMatrix N K b L) (hb : b ≤ b') (hL : L' ≤ L) :
    LookupMatrix N K b' L' := by
  obtain ⟨Ω, Term, Pointer, finite, nonempty, _, _, table, pointer, terms, entries, random⟩ := h
  have longer := Nat.pow_le_pow_right two_pos hb
  exact ⟨Ω, Term, Pointer, finite, nonempty, _, _, table, pointer, terms.trans longer, entries.trans longer,
    random.mono (Nat.pow_le_pow_right two_pos hL)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hL))⟩

end Mod2Mod3
