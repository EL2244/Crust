import NoAdvice.Tools.Masks

/-! # Families of pads

The tools ask for one pad, or one array of pads, for each member of a family of windows and cuts. The factors are
computed from the key, since the request is computed and rows and columns can be numbered. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X F A B : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (F a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)]
  [∀ a, Coded (B a)] [∀ a, Fintype (B a)] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {idx Z : α → ℕ}

/-- Every map on strings has some circuit. Three XORs asks for one, and here its size does not matter. -/
theorem exists_hasCirc_all (n : ℕ) (β : Type) [Bits β] : ∃ s, ∀ f : V n → β, HasCirc f s :=
  ⟨_, fun f => HasCirc.cases (α := V n) (a := fun x => x) (f := fun v _ => f v) (IsProj.id.hasCirc (s := 0))
    fun _ => (IsProj.const _).hasCirc (s := 0)⟩

section Computed
variable {D : ∀ a, F a → Finset (X a)} {S : ∀ a, F a → (T a).Node → Finset (X a)}

/-- The factors of a family of pads are computed from the key. -/
structure UPads (e : α → Unif.Tree) (p : ∀ a, Pads (T a) (D a) (S a) (A a) (B a) (Z a) 0 1) : Prop where
  lefts : PTime (ext (ext e F) fun x => (T x.1).Key) fun q => (p q.1.1).P q.1.2 q.2
  rights : PTime (ext (ext e F) fun x => (T x.1).Key) fun q => (p q.1.1).Q q.1.2 q.2

namespace UPads
variable {p : ∀ a, Pads (T a) (D a) (S a) (A a) (B a) (Z a) 0 1} {x : ∀ a, F a} {k : ∀ a, (T a).Key}
theorem pull (h : UPads e p) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UPads e' fun a => p (φ a) :=
  have two := (hφ.ext_map F).ext_map fun x => (T x.1).Key
  ⟨h.lefts.pull _ two, h.rights.pull _ two⟩
@[ptime] theorem left (h : UPads e p) (hx : PTime e x) (hk : PTime e k) : PTime e fun a => (p a).P (x a) (k a) :=
  h.lefts.pull (fun a => ⟨⟨a, x a⟩, k a⟩) (hx.ptree_ext.node hk)
@[ptime] theorem right (h : UPads e p) (hx : PTime e x) (hk : PTime e k) : PTime e fun a => (p a).Q (x a) (k a) :=
  h.rights.pull (fun a => ⟨⟨a, x a⟩, k a⟩) (hx.ptree_ext.node hk)
@[ptime] theorem diag {i : ∀ a, A a} {j : ∀ a, B a} (h : UPads e p) (hZ : Unif.Listed e fun a => X a → F2)
    (hx : PTime e x) (hk : PTime e k) (hi : PTime e i) (hj : PTime e j) :
    PTime e fun a => (p a).diag (x a) (k a) (i a) (j a) := by
  have := (h.left hx hk).listed
  unfold Pads.diag
  ptime
end UPads
end Computed

variable [HasInput α] [HasInput α']

theorem SecurePads.along (h : SecurePads e T idx) {φ : α' → α} (hφ : Extends e' e φ) :
    SecurePads e' (fun a => T (φ a)) fun a => idx (φ a) := by
  obtain ⟨P, Q, hP, hQ, memP, memQ, hides⟩ := h
  have one := hφ.code.ext_map fun a => PadRequest (T a)
  have two := one.ext_map fun p => (T p.1).Key
  exact ⟨fun a => P (φ a), fun a => Q (φ a), (hP.pull _ two :),
    (hQ.pull _ two :), fun a => memP (φ a), fun a => memQ (φ a),
    hides.pull (fun p : Σ a, PadRequest (T (φ a)) => ⟨φ p.1, p.2⟩) one fun p => hφ.same p.1⟩

namespace PadsOn

theorem pull (h : PadsOn e T idx) {φ : α' → α} (hφ : Extends e' e φ) :
    PadsOn e' (fun a => T (φ a)) fun a => idx (φ a) :=
  ⟨h.points.pull φ hφ.code, h.tree.pull φ hφ.code, h.keyLen.pull φ hφ.code, h.width.pull φ hφ.code, h.secure.along hφ⟩

variable (h : PadsOn e T idx) (D : ∀ a, F a → Finset (X a)) (S : ∀ a, F a → (T a).Node → Finset (X a))
  (hD : PTime (ext e F) fun x => D x.1 x.2) (hS : PTime (ext e F) fun x => S x.1 x.2)
include h hD hS

/-- Every member of a computed family gets an array of pads, with the rows A and the columns B, that looks uniform. -/
theorem array (hA : Unif.Listed e A) (hB : Unif.Listed e B) (fewA : ∀ a, Fintype.card (A a) ≤ 2 ^ idx a)
    (fewB : ∀ a, Fintype.card (B a) ≤ 2 ^ idx a) :
    ∃ (Z : α → ℕ) (p : ∀ a, Pads (T a) (D a) (S a) (A a) (B a) (Z a) 0 1), UPads e p ∧
      Secure (ext e F)
        (fun x => law fun (k : (T x.1).Key × (A x.1 × B x.1 → (T x.1).mask (D x.1 x.2))) (i : A x.1 × B x.1) =>
          (k.2 i : Table (X x.1)) + (p x.1).diag x.2 k.1 i.1 i.2)
        fun x => law fun (t : A x.1 × B x.1 → Bl (D x.1 x.2)) i => (t i : Table (X x.1)) := by
  obtain ⟨hZ, hT, -, width, P, Q, hP, hQ, memP, memQ, hides⟩ := h
  have cube : Unif.Listed e fun a => V (idx a) :=
    .cube (((PTime.const 2).log width).congr fun _ => (Nat.log_pow one_lt_two _).symm) width.pbound
  obtain ⟨row, hrow⟩ := hA.exists_embedding cube fun a => by simpa using fewA a
  obtain ⟨col, hcol⟩ := hB.exists_embedding cube fun a => by simpa using fewB a
  choose Z₁ circ₁ using fun a => exists_hasCirc_all (T a).keyLen ((T a).Node → A a → Table (X a))
  choose Z₂ circ₂ using fun a => exists_hasCirc_all (T a).keyLen ((T a).Node → B a → Table (X a))
  have request : PTree (ext e F) fun x => ext e (fun a => PadRequest (T a)) ⟨x.1, D x.1 x.2, S x.1 x.2⟩ :=
    ptree_ext.node (hD.pair hS)
  refine ⟨fun a => Z₁ a + Z₂ a, fun a => ⟨fun x k y i => P a (D a x, S a x) k y (row a i),
    fun x k y j => Q a (D a x, S a x) k y (col a j), fun x k y _ => memP a (D a x, S a x) k y _,
    fun x k y _ => memQ a (D a x, S a x) k y _,
    fun _ => (circ₁ a _).mono (Nat.le_add_right ..), fun _ => (circ₂ a _).mono (Nat.le_add_left ..),
    fun _ => indist_one⟩, ⟨by dsimp only; ptime, by dsimp only; ptime⟩, ?_⟩
  have inj (a) : Function.Injective fun i : A a × B a => (row a i.1, col a i.2) := ((row a).prodMap (col a)).injective
  refine ((hides.pull _ request).map fun x t (i : A x.1 × B x.1) => t (row x.1 i.1, col x.1 i.2)).congr
    (fun x => ?_) fun x => (law_comp (law_restrict (inj x.1)) _).symm
  exact (law_comp_snd (fun _ => law_restrict (inj x.1)) _).symm

/-- One pad for every member of a family. -/
theorem single : ∃ (Z : α → ℕ) (p : ∀ a, Pads (T a) (D a) (S a) Unit Unit (Z a) 0 1), UPads e p ∧
    Secure (ext e F)
      (fun x => law fun k : (T x.1).Key × (T x.1).mask (D x.1 x.2) =>
        (k.2 : Table (X x.1)) + (p x.1).diag x.2 k.1 () ())
      fun x => law fun t : Bl (D x.1 x.2) => (t : Table (X x.1)) := by
  have few (a) : Fintype.card Unit ≤ 2 ^ idx a := Fintype.card_unit_le Nat.one_le_two_pow
  obtain ⟨Z, p, hp, hides⟩ := h.array D S hD hS (.const Unit) (.const Unit) few few
  exact ⟨Z, p, hp, (hides.map fun _ t => t ((), ())).congr
    (fun x => (law_comp_snd
      (fun _ => law_apply (K := fun _ : Unit × Unit => (T x.1).mask (D x.1 x.2)) ((), ())) _).symm)
    fun x => (law_comp (law_apply (K := fun _ : Unit × Unit => Bl (D x.1 x.2)) ((), ())) _).symm⟩

end PadsOn
end NoAdvice
