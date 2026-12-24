import GraphIsomorphism.Configurations.Definitions
import GraphIsomorphism.Strings.Instances

/-!
# Queries (Definition 5.10)

Until Section 12.3, configuration isomorphism is left to an oracle. `Answers` says that such queries can be had at a
given price, and leaves open how they are answered.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity PermGroups

theorem isCoset_configIsos {V C : Type} (w : ℕ) (χ χ' : List V → C) : IsCoset (configIsos w χ χ') := by
  intro f hf g hg h hh u le
  rw [mul_assoc, Equiv.Perm.coe_mul, ← List.map_map, hf _ (by simpa using le), ← hg _ (by simpa using le), List.map_map,
    ← Equiv.Perm.coe_mul, mul_inv_cancel_left, hh u le]

variable {α α' : Type} {O O' : α → Oracle} {e : α → Tree} {e' : α' → Tree} {t t' price price' : α → ℕ}

/-- Queries on at most `t a` points can be answered at the price `price a`. A query may come up anywhere in a
computation that has the input `a` at hand, and its points and colors may be of any types. -/
def Answers (O : α → Oracle) (e : α → Tree) (t price : α → ℕ) : Prop :=
  ∀ ⦃α' : Type⦄ ⦃e' : α' → Tree⦄ (φ : α' → α), PTree e' (fun a => e (φ a)) →
    ∀ ⦃V C : α' → Type⦄ [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] [∀ a, Coded (C a)]
      (χ χ' : ∀ a, List (V a) → C a), Listed e' V →
      PTime (ext e' fun a => List (V a)) (fun p => χ p.1 p.2) →
      PTime (ext e' fun a => List (V a)) (fun p => χ' p.1 p.2) →
      (∀ a, IsQuery (χ a)) → (∀ a, Fintype.card (V a) ≤ t (φ a)) →
      Computes (fun a => O (φ a)) e' (fun a => price (φ a)) fun a => configIsos 7 (χ a) (χ' a)

theorem Answers.pull (h : Answers O e t price) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Answers (fun a => O (φ a)) e' (fun a => t (φ a)) fun a => price (φ a) :=
  fun _ _ ψ hψ => h (fun a => φ (ψ a)) (hφ.pull ψ hψ)

theorem Answers.mono (h : Answers O e t price) (fewer : ∀ a, t' a ≤ t a) (dearer : ∀ a, price a ≤ price' a) :
    Answers O e t' price' :=
  fun _ _ φ hφ _ _ _ _ _ _ χ χ' hV hχ hχ' query le =>
    (h φ hφ χ χ' hV hχ hχ' query fun a => (le a).trans (fewer _)).mono fun _ => dearer _

theorem Answers.extend (h : Answers O e t price) (ext : ∀ a, (O' a).Extends (O a)) : Answers O' e t price :=
  fun _ _ φ hφ _ _ _ _ _ _ χ χ' hV hχ hχ' query le => (h φ hφ χ χ' hV hχ hχ' query le).extend fun _ => ext _

end GraphIsomorphism
