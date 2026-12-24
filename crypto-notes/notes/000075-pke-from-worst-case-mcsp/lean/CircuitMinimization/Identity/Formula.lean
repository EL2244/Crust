import CircuitMinimization.Basic
import CircuitMinimization.Definitions.Lookups

/-! # Universal formulas -/

noncomputable section
namespace CircuitMinimization.LookupFormula
open Pke Finset

variable {n v ν K g : ℕ} (F : LookupFormula n v ν K g)

/-- The formula has at most 2^g products, the entries of its tables have size 2^g, and every function of size s has a description. -/
structure IsUniversal (s : ℕ) : Prop where
  few : ν ≤ 2 ^ g
  cheap : ∀ i k p, HasCirc (F.entry i k p) (2 ^ g)
  covers : ∀ f : V n → F2, HasCirc f s → ∃ d, F.value d = f

/-- A sum of products in which each factor reads at most g bits of the description is a formula of this kind. We only have to number
the products I, the factors G and the positions P. -/
theorem exists_universal {I G P : Type} [Fintype I] [Fintype G] [Fintype P] {Read : I → G → Type} [∀ i k, Fintype (Read i k)]
    {s : ℕ} (read : ∀ i k, Read i k → P) (S : ∀ i k, (Read i k → F2) → V n → F2) (positions : Fintype.card P = v)
    (factors : Fintype.card G = K) (few : Fintype.card I ≤ 2 ^ g) (short : ∀ i k, Fintype.card (Read i k) ≤ g)
    (cheap : ∀ i k p, HasCirc (S i k p) (2 ^ g))
    (covers : ∀ f : V n → F2, HasCirc f s → ∃ d : P → F2, ∀ x, ∑ i, ∏ k, S i k (fun r => d (read i k r)) x = f x) :
    ∃ (ν : ℕ) (F : LookupFormula n v ν K g), F.IsUniversal s := by
  let eP := Fintype.equivFinOfCardEq positions
  let eG := (Fintype.equivFinOfCardEq factors).symm
  let eI := (Fintype.equivFin I).symm
  have slot (i k) : Read i k ↪ Fin g := (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact short i k)).some
  refine ⟨Fintype.card I, ⟨fun i k => Function.extend (slot (eI i) (eG k)) (fun r => some (eP (read _ _ r))) fun _ => none,
    fun i k (p : V g) => S (eI i) (eG k) fun r => p (slot _ _ r)⟩, few, fun i k p => cheap _ _ _, fun f small => ?_⟩
  obtain ⟨d, hd⟩ := covers f small
  refine ⟨fun j => d (eP.symm j), funext fun x => Eq.trans ?_ (hd x)⟩
  refine Fintype.sum_equiv eI _ _ fun i => Fintype.prod_equiv eG _ _ fun k => ?_
  refine congrArg (fun p => S (eI i) (eG k) p x) (funext fun r => ?_)
  simp only [pointer, (slot (eI i) (eG k)).injective.extend_apply, Option.elim_some, Equiv.symm_apply_apply]

end CircuitMinimization.LookupFormula
