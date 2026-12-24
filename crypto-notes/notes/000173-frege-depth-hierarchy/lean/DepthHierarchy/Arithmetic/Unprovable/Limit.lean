import DepthHierarchy.Arithmetic.Unprovable.Requests
/-!
# A structure in which every request is met

No list of gates meets all requests at once. But suppose we have many attempts, and each request is met in almost all of them, in
the sense of an ultrafilter. Each attempt gives ℕ an oracle, and the sequences of answers form a substructure of the ultraproduct.
By Łoś's theorem, an open formula is true there if it is true in almost all attempts.
-/
namespace DepthHierarchy.Arithmetic.Unprovable
open ProofSystems Filter FirstOrder Language

/-- Attempts indexed by `I`, with an ultrafilter `U` on them. Each attempt lists values of gates and gives a number to every name.
Every request is met in almost all attempts. -/
structure Limit (d : ℕ) where
  I : Type
  U : Ultrafilter I
  ℓ : I → ℕ
  L : I → Set (Literal Gate)
  val : I → Name → ℕ
  short (i a) : (val i a).size ≤ ℓ i
  met (a : Name) : ∀ᶠ i in U, a.Met d (ℓ i) (L i) (val i)

namespace Limit
variable {d n : ℕ} (W : Limit d)

theorem val_value (t : Term n) (v : Fin n → Name) : ∀ᶠ i in W.U, W.val i (.answer (.value t) v) = eval (W.val i ∘ v) t :=
  W.met (.answer (.value t) v)

/-- The oracle of an attempt. -/
def oracle (i : W.I) (x : ℕ) : Prop := (.bit x, true) ∈ W.L i

/-- The natural numbers with that oracle. -/
def Attempt (_ : W.I) := ℕ

instance (i : W.I) : language.Structure (W.Attempt i) := withOracle (M := ℕ) (W.oracle i)
instance (i : W.I) : Nonempty (W.Attempt i) := inferInstanceAs (Nonempty ℕ)

/-- The element of the ultraproduct that a name stands for. -/
def point (a : Name) : (W.U : Filter W.I).Product W.Attempt := ⟦fun i => W.val i a⟧

theorem realize_point (t : Term n) (v : Fin n → Name) :
    t.realize (Sum.elim Empty.elim (W.point ∘ v)) = W.point (.answer (.value t) v) := by
  have := Ultraproduct.term_realize_cast (u := W.U) (M := W.Attempt) (fun k i => Sum.elim Empty.elim (W.val i ∘ v) k) t
  refine .trans (congrArg t.realize (funext (Sum.rec nofun fun _ => rfl))) (this.trans (Quotient.sound ?_))
  exact (W.val_value t v).mono fun i e => (realize_eq_eval (M := ℕ) (α := W.oracle i)).trans e.symm

/-- The elements that have names. -/
def model : language.Substructure ((W.U : Filter W.I).Product W.Attempt) where
  carrier := Set.range W.point
  fun_mem f x named := by
    choose v e using named
    obtain rfl : W.point ∘ v = x := funext e
    exact ⟨_, (W.realize_point (.func f fun k => &k) v).symm⟩

/-- The element of the model that a name stands for. -/
def elem (a : Name) : W.model := ⟨W.point a, a, rfl⟩

theorem elem_surjective : W.elem.Surjective := Set.rangeFactorization_surjective

theorem elem_eq_iff {a b : Name} : W.elem a = W.elem b ↔ ∀ᶠ i in W.U, W.val i a = W.val i b := Subtype.ext_iff.trans Quotient.eq

theorem realize_elem (t : Term n) (v : Fin n → Name) :
    t.realize (Sum.elim Empty.elim (W.elem ∘ v)) = W.elem (.answer (.value t) v) := by
  refine Subtype.ext (.trans ?_ (W.realize_point t v))
  rw [← Substructure.coe_subtype, ← HomClass.realize_term]
  exact congrArg t.realize (funext (Sum.rec nofun fun _ => rfl))

/-- **Łoś's theorem** holds in the model for open formulas. -/
theorem realize_open {φ : Formula n} (h : φ.IsQF) (v : Fin n → Name) :
    φ.Realize Empty.elim (W.elem ∘ v) ↔ ∀ᶠ i in W.U, Sat (W.oracle i) φ (W.val i ∘ v) := by
  rw [← h.realize_embedding W.model.subtype]
  have := Ultraproduct.boundedFormula_realize_cast (u := W.U) (M := W.Attempt) φ (fun k _ => k.elim) fun k i => W.val i (v k)
  exact .trans (iff_of_eq (congrArg (φ.Realize · _) (Subsingleton.elim _ _))) this

theorem elem_le_iff {a b : Name} :
    Structure.RelMap (L := language) .le ![W.elem a, W.elem b] ↔ ∀ᶠ i in W.U, W.val i a ≤ W.val i b :=
  BoundedFormula.realize_rel₂.symm.trans (W.realize_open (φ := (&0).le &1) (Relations.isQF _ _) ![a, b])

end Limit
end DepthHierarchy.Arithmetic.Unprovable
