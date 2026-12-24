import NoAdvice.Method.FastTime
import NoAdvice.Tools.SinglePads

/-! # Rows whose common factors are all products

In a sharing, the uniform common factors of the rows are replaced by pads, one at a time. All common factors are then
computed from a key that an algorithm can draw. This is the first part of Proposition 17.9. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Fast
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Name Col Mask I : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Coded (Name a)] [∀ a, Fintype (Name a)] [∀ a, Coded (Col a)]
  [∀ a, Fintype (Col a)] {T : ∀ a, PadTree (X a)} [∀ a, (T a).IsCoded] {G : ∀ a, Rows (X a) (Name a) (Col a) (Mask a)}
  {S : ∀ a, Col a → (T a).Node → Finset (X a)}

/-- The key can be drawn, and the common factors and the factors of their pads are computed from it. -/
structure UFactors (e : α → Unif.Tree) (f : ∀ a, (G a).Factors (T a) (S a)) [∀ a, Coded (f a).K] : Prop where
  points : Unif.Listed e fun a => X a → F2
  nodes : Unif.Listed e fun a => (T a).Node
  coins : Coins e fun a => (f a).K
  tables : PTime (ext e fun a => (f a).K) fun k => ((f k.1).A k.2, (f k.1).W k.2, (f k.1).P k.2, (f k.1).Q k.2)

namespace UFactors
variable {f : ∀ a, (G a).Factors (T a) (S a)} [∀ a, Coded (f a).K] {k : ∀ a, (f a).K}

theorem pull (h : UFactors e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UFactors e' fun a => f (φ a) :=
  ⟨h.points.pull φ hφ, h.nodes.pull φ hφ, h.coins.pull φ hφ,
    (h.tables.pull _ (hφ.ext_map fun a => (f a).K) :)⟩

attribute [ptime] coins

@[ptime] theorem common (h : UFactors e f) (hk : PTime e k) : PTime e fun a => (f a).common (k a) := by
  have ⟨_, _, _, tables⟩ := h
  have all := tables.pull (fun a => ⟨a, k a⟩) hk.ptree_ext
  have : PTime e fun a => (f a).A (k a) := all.fst
  have W : PTime e fun a => (f a).W (k a) := all.snd.fst
  have : PTime e fun a => (f a).P (k a) := all.snd.snd.fst
  have : PTime e fun a => (f a).Q (k a) := all.snd.snd.snd
  have := W.listed
  unfold Rows.Factors.common
  ptime

@[ptime] theorem prods {B : ∀ a, Name a ⊕ Col a → Table (X a)} (h : UFactors e f) (hk : PTime e k) (hB : PTime e B) :
    PTime e fun a => (f a).prods (k a) (B a) := by
  have ⟨_, _, _, tables⟩ := h
  have all := tables.pull (fun a => ⟨a, k a⟩) hk.ptree_ext
  have A : PTime e fun a => (f a).A (k a) := all.fst
  have P : PTime e fun a => (f a).P (k a) := all.snd.snd.fst
  have : PTime e fun a => (f a).Q (k a) := all.snd.snd.snd
  have := A.listed
  have := P.listed
  exact PTime.congr (f := fun a => Sum.elim (fun y => ![B a (.inl y), (f a).A (k a) y])
    fun x : Col a × (T a).Node => ![B a (.inr x.1) * (f a).P (k a) x.1 x.2, (f a).Q (k a) x.1 x.2]) (by ptime)
    fun a => funext fun x => by cases x <;> rfl

@[ptime] theorem second (h : UFactors e f) (hk : PTime e k) : PTime e fun a => (f a).second (k a) :=
  have all := h.prods hk (h.common hk)
  PTime.congr (f := fun a x => (f a).prods (k a) ((f a).common (k a)) x 1)
    (.lam all.listed (all.unlam.app _ _ (.const 1))) fun a => funext fun x => by cases x <;> rfl

end UFactors

variable [HasInput α] [∀ a, Coded (Mask a)] [∀ a, Fintype (Mask a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)]

/-- With the common factors of f, and own factors on the windows R, the rows look uniform on the windows E. -/
def FactorsHide (e : α → Unif.Tree) (f : ∀ a, (G a).Factors (T a) (S a)) (E : ∀ a, I a → Finset (X a))
    (R : ∀ a, I a → Name a ⊕ Col a → Finset (X a)) : Prop :=
  Secure e (fun a => law fun (p : (f a).K × (∀ i m, Bl ((G a).mask m ∪ E a i)) × ∀ i y, Bl (R a i y)) i =>
      ∑ m, (p.2.1 i m : Table (X a)) + ∑ y, (p.2.2 i y : Table (X a)) * (f a).common p.1 y)
    fun a => law fun (t : ∀ i, Bl (E a i)) i => (t i : Table (X a))

/-- Secure rows stay secure when each uniform common factor is replaced by a pad with the cuts S. -/
theorem secure_factors {idx : α → ℕ} {E : ∀ a, I a → Finset (X a)} (rows : RowsHide e G E) (pads : PadsOn e T idx)
    (S : ∀ a, Col a → (T a).Node → Finset (X a)) (hG : PTime e G) (hS : PTime (ext e Col) fun w => S w.1 w.2)
    (hE : PTime e E) (base : ∀ a i, (G a).base ⊆ E a i) (R : ∀ a, I a → Name a ⊕ Col a → Finset (X a))
    (hR : ∀ a i y, R a i y = (G a).own y ∪ E a i) :
    ∃ (f : ∀ a, (G a).Factors (T a) (S a)) (_ : ∀ a, Coded (f a).K), UFactors e f ∧ FactorsHide e f E R := by
  obtain rfl : R = fun a i y => (G a).own y ∪ E a i := funext fun a => funext₂ (hR a)
  obtain ⟨Ω, _, _, _, A, hΩ, hA, mem, rows⟩ := rows
  have ⟨hZ, hT, hlen, _, _⟩ := pads
  have both := (ptime_rowsCommon hG).listed
  have := listed_sum_right both
  have := (ptime_rowsMask hG).listed
  have := hE.listed
  obtain ⟨Z, p, hp, hides⟩ := pads.single (fun a w => (G a).common (.inr w)) S (by ptime) hS
  refine ⟨fun a =>
    { K := Ω a × ∀ w, (T a).Key × (T a).mask ((G a).common (.inr w)), A k := A a k.1, W k w := (k.2 w).2
      P k w ν := (p a).P w (k.2 w).1 ν (), Q k w ν := (p a).Q w (k.2 w).1 ν (), A_mem k := mem a k.1
      W_mem k w := (k.2 w).2.2, P_mem k w ν := (p a).P_mem _ _ _ _, Q_mem k w ν := (p a).Q_mem _ _ _ _ },
    fun a => inferInstanceAs (Coded (Ω a × ∀ w, (T a).Key × (T a).mask ((G a).common (.inr w)))),
    mk% ⟨hZ, hT.nodes, by dsimp only; ptime, by dsimp only; ptime⟩,
    Secure.trans ?_ (rows.congr (fun _ => rfl) fun a => ?_)⟩
  · have all := Secure.pi (fun a w (k : (T a).Key × (T a).mask ((G a).common (.inr w))) =>
      (k.2 : Table (X a)) + (p a).diag w k.1 () ())
      (fun a w (t : Bl ((G a).common (.inr w))) => (t : Table (X a))) hides
    refine Secure.law_prod' (Secure.law_prod ?_)
    exact Secure.map
      (e := ext (ext e fun a => (∀ i m, Bl ((G a).mask m ∪ E a i)) × ∀ i y, Bl ((G a).own y ∪ E a i)) fun q => Ω q.1)
      all.weaken.weaken fun q z i => ∑ m, (q.1.2.1 i m : Table (X q.1.1)) +
        ∑ y, (q.1.2.2 i y : Table (X q.1.1)) * y.elim (A q.1.1 q.2) z
  · rw [unifOn_pi, unifOn_pi, funext fun i => congrArg Bl (Finset.union_eq_right.2 (base a i))]

end NoAdvice
