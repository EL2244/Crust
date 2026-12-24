import CollisionNP.Definitions
import Shared.Complexity.Classes.Witness
import Shared.Complexity.Classes.RecognizedNumbers

/-!
# What Merlin can prove

The paper describes each of Merlin's proofs by a circuit that checks it. Here we only record that a claim has short proofs,
that is, that it is an NP predicate, and build larger proofs from smaller ones by the closure rules of NP.

As everywhere in the library's calculus of polynomial time, `a : α` ranges over what Arthur knows, `e a` is its code, and
`ext e β` is the code of `a` together with one more variable of type `β a`.
-/

noncomputable section

namespace CollisionNP

open Complexity

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {p q : α → Prop} {β : α → Type} [∀ a, Coded (β a)]

/-- The claim `p a` has short proofs that can be checked in polynomial time. -/
def Provable (e : α → Tree) (p : α → Prop) : Prop := PIn e p NP

namespace Provable

theorem pull (h : Provable e p) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Provable e' fun a => p (φ a) :=
  PIn.pull h φ hφ

theorem congr (h : Provable e p) (eq : ∀ a, q a ↔ p a) : Provable e q := PIn.congr h eq

@[ptime] protected theorem and (hp : Provable e p) (hq : Provable e q) : Provable e fun a => p a ∧ q a := PIn.and hp hq

@[ptime] protected theorem or (hp : Provable e p) (hq : Provable e q) : Provable e fun a => p a ∨ q a := PIn.or hp hq

@[ptime] protected theorem imp (hp : PDec e p) (hq : Provable e q) : Provable e fun a => p a → q a :=
  (PIn.or hp.not.pIn hq).congr fun _ => imp_iff_not_or

/-- Merlin proves each of polynomially many claims. -/
@[ptime] protected theorem all [∀ a, Finite (β a)] {r : ∀ a, β a → Prop} (hβ : Listed e β)
    (h : Provable (ext e β) fun x => r x.1 x.2) : Provable e fun a => ∀ b, r a b := PIn.all hβ h

/-- Merlin sends something short, and proves a claim about it. -/
@[ptime] protected theorem ex {r : ∀ a, β a → Prop} (short : Bounded e β) (hβ : Recognized e β)
    (h : Provable (ext e β) fun x => r x.1 x.2) : Provable e fun a => ∃ b, r a b :=
  (PIn.exists_bounded h hβ short).mono (withWitness_withWitness (C := P)).le

@[ptime] theorem of_pdec (h : PDec e p) : Provable e p := h.pIn

end Provable

/-! ## Certificates -/

/-- **Definition 7.1.** `K a` is the largest number that Merlin can prove to be a lower bound. -/
def LowerCertified (e : α → Tree) (K : α → ℕ) : Prop := Provable (ext e fun _ => ℕ) fun x => x.2 ≤ K x.1

/-- `u a` is the least number that Merlin can prove to be an upper bound. -/
def UpperCertified (e : α → Tree) (u : α → ℕ) : Prop := Provable (ext e fun _ => ℕ) fun x => u x.1 ≤ x.2

variable {K : α → ℕ} {k : α' → ℕ}

theorem LowerCertified.le (h : LowerCertified e K) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) (hk : PTime e' k) :
    Provable e' fun a => k a ≤ K (φ a) := Provable.pull h (fun a => ⟨φ a, k a⟩) (hφ.node hk)

theorem UpperCertified.le (h : UpperCertified e K) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) (hk : PTime e' k) :
    Provable e' fun a => K (φ a) ≤ k a := Provable.pull h (fun a => ⟨φ a, k a⟩) (hφ.node hk)

theorem LowerCertified.pull (h : LowerCertified e K) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    LowerCertified e' fun a => K (φ a) := h.le _ (hφ.pull _ ptree_ext) .var

theorem UpperCertified.pull (h : UpperCertified e K) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UpperCertified e' fun a => K (φ a) := h.le _ (hφ.pull _ ptree_ext) .var

/-! ## Short data -/

/-- Arthur can compute a length into which all the codes fit. -/
theorem exists_padding (short : Bounded e β) : ∃ ℓ : α → ℕ, PTime e ℓ ∧ ∀ a (b : β a), codeLength b ≤ ℓ a :=
  let ⟨_, bound, le⟩ := short
  let ⟨ℓ, hℓ, le'⟩ := bound.exists_ptime
  ⟨ℓ, hℓ, fun a b => (codeLength_eq b).trans_le ((le a b).trans (le' a))⟩

/-- Arthur can compute one bound that holds for all short values of a variable. -/
theorem exists_uniform_bound {m : (Σ a, β a) → ℕ} (h : PBound (ext e β) m) (short : Bounded e β) :
    ∃ B : α → ℕ, PTime e B ∧ ∀ x, m x ≤ B x.1 :=
  let ⟨_, bound, le⟩ := h.exists_forall_le short
  let ⟨B, hB, le'⟩ := bound.exists_ptime
  ⟨B, hB, fun x => (le x).trans (le' x.1)⟩

/-- A dependent pair of short things is short. -/
theorem bounded_sigma {δ : ∀ a, β a → Type} [∀ a b, Coded (δ a b)] (h : Bounded e β)
    (h' : Bounded (ext e β) fun x => δ x.1 x.2) : Bounded e fun a => Σ b, δ a b := by
  obtain ⟨c, hc, le⟩ := h'
  obtain ⟨c', hc', le'⟩ := hc.exists_forall_le h
  obtain ⟨b, hb, le''⟩ := h
  exact ⟨_, (hb.add hc').add (.const 1), fun a x =>
    Nat.succ_le_succ (Nat.add_le_add (le'' a x.1) ((le ⟨a, x.1⟩ x.2).trans (le' _)))⟩

/-- A finite set of short strings that Arthur can recognize, and whose size he knows. -/
structure Domain (e : α → Tree) (X : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)] : Prop where
  short : Bounded e X
  read : Recognized e X
  card : BTime e fun a => Fintype.card (X a)

variable [∀ a, Fintype (β a)]

theorem Domain.pull (h : Domain e β) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Domain e' fun a => β (φ a) :=
  ⟨h.short.pull φ hφ, h.read.pull φ hφ, h.card.pull φ hφ⟩

theorem Domain.prod_fin {n : α → ℕ} (h : Domain e β) (hn : PTime e n) : Domain e fun a => β a × Fin (n a) :=
  ⟨h.short.prod (by ptime), h.read.prod (by ptime), (h.card.mulNat hn.btime).congr fun _ => by simp⟩

/-- The strings of length `n` over a fixed alphabet. -/
theorem Domain.strings (I : Type) [Coded I] [Fintype I] {n : α → ℕ} (hn : PTime e n) : Domain e fun a => Fin (n a) → I :=
  ⟨.pi (.fin hn) (.const I), .pi (.fin hn) (.of_listed (.const I)),
    (BTime.powNat (.const (Fintype.card I)) hn).congr fun _ => by simp⟩

end CollisionNP
