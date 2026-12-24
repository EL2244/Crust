import Shared.Complexity.Computability.Loops

/-! # Sums, products, powers, finite sets and matrices are computable -/

noncomputable section

namespace Complexity

universe u

variable {α : Type u} {e : α → Tree} {β γ ι κ μ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Coded (μ a)] {n : α → ℕ} {l : ∀ a, List (β a)} {s : ∀ a, Finset (ι a)}

@[computable] theorem CTime.listSum [∀ a, Add (β a)] [∀ a, Zero (β a)] (hl : CTime e l) (zero : CTime e fun a => (0 : β a))
    (add : CTime (ext e fun a => β a × β a) fun p => p.2.1 + p.2.2) : CTime e fun a => (l a).sum :=
  CTime.foldr (f := fun _ x y => x + y) hl zero add
@[computable] theorem CTime.listProd [∀ a, Monoid (β a)] (hl : CTime e l) (one : CTime e fun a => (1 : β a))
    (mul : CTime (ext e fun a => β a × β a) fun p => p.2.1 * p.2.2) : CTime e fun a => (l a).prod :=
  CTime.foldr (f := fun _ x y => x * y) hl one mul
@[computable] theorem CTime.powNat {m : α → ℕ} (hm : CTime e m) (hn : CTime e n) : CTime e fun a => m a ^ n a :=
  CTime.congr (f := fun a => (List.replicate (n a) (m a)).prod) (by computable) fun _ => (List.prod_replicate ..).symm
@[computable] theorem CTime.pow [∀ a, Monoid (β a)] {x : ∀ a, β a} (hx : CTime e x) (hn : CTime e n)
    (one : CTime e fun a => (1 : β a)) (mul : CTime (ext e fun a => β a × β a) fun p => p.2.1 * p.2.2) :
    CTime e fun a => x a ^ n a :=
  (CTime.listProd (l := fun a => List.replicate (n a) (x a)) (by computable) one mul).congr fun _ =>
    (List.prod_replicate ..).symm
@[computable] theorem CTime.factorial (hn : CTime e n) : CTime e fun a => (n a).factorial :=
  CTime.natRec (F := fun _ i => i.factorial) (fun _ i y => (i + 1) * y) (fun _ _ => rfl) hn (.const _) (by computable)
@[computable] theorem CTime.sum [∀ a, AddCommMonoid (β a)] {f : ∀ a, ι a → β a} (hs : CTime e s)
    (hf : CTime (ext e ι) fun p => f p.1 p.2) (zero : CTime e fun a => (0 : β a))
    (add : CTime (ext e fun a => β a × β a) fun p => p.2.1 + p.2.2) : CTime e fun a => ∑ i ∈ s a, f a i :=
  (CTime.listSum (l := fun a => (sorted (s a)).map (f a)) (by computable) zero add).congr fun _ => (sum_map_sorted ..).symm
@[computable] theorem CTime.prod [∀ a, CommMonoid (β a)] {f : ∀ a, ι a → β a} (hs : CTime e s)
    (hf : CTime (ext e ι) fun p => f p.1 p.2) (one : CTime e fun a => (1 : β a))
    (mul : CTime (ext e fun a => β a × β a) fun p => p.2.1 * p.2.2) : CTime e fun a => ∏ i ∈ s a, f a i :=
  (CTime.listProd (l := fun a => (sorted (s a)).map (f a)) (by computable) one mul).congr fun _ =>
    (prod_map_sorted ..).symm

/-! ## Finite sets -/

@[computable] theorem CDec.ball {q : ∀ a, ι a → Prop} (hs : CTime e s) (hq : CDec (ext e ι) fun p => q p.1 p.2) :
    CDec e fun a => ∀ i ∈ s a, q a i := CDec.congr (p := fun a => ∀ i ∈ sorted (s a), q a i) (by computable) (by simp)
@[computable] theorem CDec.bex {q : ∀ a, ι a → Prop} (hs : CTime e s) (hq : CDec (ext e ι) fun p => q p.1 p.2) :
    CDec e fun a => ∃ i ∈ s a, q a i := CDec.congr (p := fun a => ∃ i ∈ sorted (s a), q a i) (by computable) (by simp)
@[computable] theorem CTime.finsetFilter {q : ∀ a, ι a → Prop} [∀ a, DecidablePred (q a)] (hs : CTime e s)
    (hq : CDec (ext e ι) fun p => q p.1 p.2) : CTime e fun a => (s a).filter (q a) := by
  classical
  exact CTime.congr (f := fun a => ((sorted (s a)).filter fun i => decide (q a i)).toFinset) (by computable)
    fun a => by ext; simp
@[computable] theorem CTime.image [∀ a, DecidableEq (β a)] {f : ∀ a, ι a → β a} (hs : CTime e s)
    (hf : CTime (ext e ι) fun p => f p.1 p.2) : CTime e fun a => (s a).image (f a) :=
  CTime.congr (f := fun a => ((sorted (s a)).map (f a)).toFinset) (by computable) fun a => by ext; simp

variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] [∀ a, Fintype (μ a)]

@[computable] theorem CListed.fun (h : CListed e ι) (h' : CListed e κ) : CListed e fun a => ι a → κ a := by
  have card : CTime e fun a => Nat.card (ι a → κ a) :=
    CTime.congr (f := fun a => Nat.card (κ a) ^ Nat.card (ι a)) (by computable) fun _ => Nat.card_fun
  have bounded {e : α → Tree} (h : Listed e ι) (h' : Listed e κ) (card : PTime e fun a => Nat.card (ι a → κ a)) :
      Listed e fun a => ι a → κ a := .pi h (h'.pull _ ptree_ext) card.pbound
  have all := PTree.self (e := fun a => enc (allOf (ι a), allOf (κ a), Nat.card (ι a → κ a)))
  exact (CTree.node h (CTree.node h' card)).lift (bounded all.fst all.snd.fst all.snd.snd)

/-! ## Matrices -/

@[computable] theorem CTime.matrixOf {f : ∀ a, ι a → κ a → β a} (hf : CTime e f) : CTime e fun a => Matrix.of (f a) := hf

section
variable {A A' : ∀ a, Matrix (ι a) (κ a) (β a)} {B : ∀ a, Matrix (κ a) (μ a) (β a)}

/-- A matrix is the table of its entries. -/
theorem CTime.entries (h : CTime e A) : CTime e fun a i j => A a i j := h

@[computable] theorem CTime.matrixTranspose (hι : CListed e ι) (hκ : CListed e κ) (hA : CTime e A) :
    CTime e fun a => (A a).transpose := .matrixOf (f := fun a j i => A a i j) (by computable)
@[computable] theorem CTime.matrixZero [∀ a, Zero (β a)] (hι : CListed e ι) (hκ : CListed e κ)
    (zero : CTime e fun a => (0 : β a)) : CTime e fun a => (0 : Matrix (ι a) (κ a) (β a)) :=
  .matrixOf (f := fun _ _ _ => 0) (by computable)
@[computable] theorem CTime.matrixOne [∀ a, Zero (β a)] [∀ a, One (β a)] [∀ a, DecidableEq (ι a)] (hι : CListed e ι)
    (zero : CTime e fun a => (0 : β a)) (one : CTime e fun a => (1 : β a)) :
    CTime e fun a => (1 : Matrix (ι a) (ι a) (β a)) := .matrixOf (f := fun _ i j => if i = j then 1 else 0) (by computable)
@[computable] theorem CTime.matrixAdd [∀ a, Add (β a)] (hι : CListed e ι) (hκ : CListed e κ) (hA : CTime e A)
    (hA' : CTime e A') (add : CTime (ext e fun a => β a × β a) fun p => p.2.1 + p.2.2) : CTime e fun a => A a + A' a :=
  .matrixOf (f := fun a i j => A a i j + A' a i j) (by computable)
@[computable] theorem CTime.matrixSub [∀ a, Sub (β a)] (hι : CListed e ι) (hκ : CListed e κ) (hA : CTime e A)
    (hA' : CTime e A') (sub : CTime (ext e fun a => β a × β a) fun p => p.2.1 - p.2.2) : CTime e fun a => A a - A' a :=
  .matrixOf (f := fun a i j => A a i j - A' a i j) (by computable)
@[computable] theorem CTime.matrixMul [∀ a, Semiring (β a)] (hι : CListed e ι) (hκ : CListed e κ) (hμ : CListed e μ)
    (hA : CTime e A) (hB : CTime e B) (zero : CTime e fun a => (0 : β a))
    (add : CTime (ext e fun a => β a × β a) fun p => p.2.1 + p.2.2)
    (mul : CTime (ext e fun a => β a × β a) fun p => p.2.1 * p.2.2) : CTime e fun a => A a * B a :=
  .matrixOf (f := fun a i k => ∑ j, A a i j * B a j k) (by computable)

end

end Complexity
