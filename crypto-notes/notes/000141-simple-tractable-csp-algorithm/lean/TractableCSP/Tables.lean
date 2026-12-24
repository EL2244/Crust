import Mathlib

/-!
# Tables whose mistakes cancel (Sections 2.1 and 4)

The variables form a type V, and the variable v has the domain A v. A tuple on a set T of variables is represented by any
full assignment that extends it.

By Lemma 4.2, every pseudodistribution modulo p consists of the counts of a table. We apply that lemma once, at the start
(`Algorithm.lean`), and work with tables from then on, as Part I of the paper does: conditioning discards rows, and an
image applies an operation to all choices of one row from each table.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {V V' X : Type} {A : V → Type} {A' : V' → Type} {p : ℕ} {T U : Finset V} {x y z : ∀ v, A v}

/-- The assignments x and y represent the same tuple on T. -/
def Agree (T : Finset V) (x y : ∀ v, A v) : Prop := ∀ v ∈ T, x v = y v

@[simp] theorem Agree.rfl : Agree T x x := fun _ _ => Eq.refl _
theorem Agree.symm (h : Agree T x y) : Agree T y x := fun v hv => (h v hv).symm
theorem Agree.trans (h : Agree T x y) (h' : Agree T y z) : Agree T x z := fun v hv => (h v hv).trans (h' v hv)
theorem Agree.mono (h : Agree U x y) (sub : T ⊆ U) : Agree T x y := fun v hv => h v (sub hv)
theorem Agree.congr_left (h : Agree T x y) : Agree T x z ↔ Agree T y z := ⟨h.symm.trans, h.trans⟩

/-- A table modulo p: finitely many full assignments, which may repeat, and whose number is 1 modulo p. -/
structure Table (p : ℕ) (A : V → Type) where
  Row : Type
  [fintype : Fintype Row]
  row : Row → ∀ v, A v
  total : (Fintype.card Row : ZMod p) = 1

attribute [instance] Table.fintype

namespace Table
variable {ν : Table p A} {S S' : Set (∀ v, A v)}

/-- The number of rows that contain the tuple y on U, modulo p. -/
def count (ν : Table p A) (U : Finset V) (y : ∀ v, A v) : ZMod p := ∑ i, if Agree U (ν.row i) y then 1 else 0

/-- On U, every tuple cancels except those that S represents. In particular, `ν.Supported T {z}` says that ν *fixes* z. -/
def Supported (ν : Table p A) (U : Finset V) (S : Set (∀ v, A v)) : Prop :=
  ∀ y, ν.count U y ≠ 0 → ∃ x ∈ S, Agree U x y

theorem Supported.mono (h : ν.Supported U S) (sub : S ⊆ S') : ν.Supported U S' :=
  fun y nonzero => (h y nonzero).imp fun _ hx => ⟨sub hx.1, hx.2⟩

/-- **Mistakes cancel.** A quantity that depends only on the variables in U, and vanishes unless they show a mistake, has
the sum zero over the table. -/
theorem Supported.sum_eq_zero (h : ν.Supported U S) (F : (∀ v, A v) → ZMod p)
    (depends : DependsOn F U) (vanishes : ∀ x ∈ S, F x = 0) : ∑ i, F (ν.row i) = 0 := by
  -- Group the rows by their tuple on U.
  let tuple (i : ν.Row) (v : U) := ν.row i v
  rw [← sum_fiberwise_of_maps_to fun i _ => mem_image_of_mem tuple (mem_univ i)]
  refine Finset.sum_eq_zero (forall_mem_image.2 fun j _ => ?_)
  calc _ = ν.count U (ν.row j) * F (ν.row j) := by
        rw [count, sum_mul, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        have : tuple i = tuple j ↔ Agree U (ν.row i) (ν.row j) := by simp [tuple, funext_iff, Agree]
        by_cases agree : Agree U (ν.row i) (ν.row j)
        · simp [this, agree, depends agree]
        · simp [this, agree]
    _ = 0 := by
        by_cases zero : ν.count U (ν.row j) = 0
        · rw [zero, zero_mul]
        · obtain ⟨x, mem, agree⟩ := h _ zero
          rw [← depends agree, vanishes x mem, mul_zero]

/-- The same for a property: if it depends only on U and fails on S, then the rows that have it cancel. -/
theorem Supported.cancel (h : ν.Supported U S) (Q : (∀ v, A v) → Prop) [DecidablePred Q]
    (depends : ∀ x y, Agree U x y → Q x → Q y) (fails : ∀ x ∈ S, ¬ Q x) :
    ∑ i, (if Q (ν.row i) then 1 else 0 : ZMod p) = 0 :=
  h.sum_eq_zero (fun x => if Q x then 1 else 0)
    (fun x y agree => if_congr ⟨depends x y agree, depends y x (Agree.symm agree)⟩ rfl rfl)
    fun x mem => ite_eq_right (fails x mem)

theorem Supported.restrict (h : ν.Supported U S) (sub : T ⊆ U) : ν.Supported T S := fun y nonzero => by
  by_contra! none
  exact nonzero (h.cancel (Agree T · y) (fun _ _ agree => (agree.mono sub).symm.trans) none)

/-- A fixed tuple has the count 1. -/
theorem Supported.count_eq_one (fixes : ν.Supported T {z}) : ν.count T z = 1 := by
  have others := fixes.cancel (¬ Agree T · z) (fun _ _ agree => mt agree.trans) (by simp)
  rw [← add_zero (ν.count T z), ← others, count, ← sum_add_distrib]
  exact (sum_congr rfl (g := fun _ => 1) fun i _ => by split_ifs <;> simp).trans (by simpa using ν.total)

/-! ## Three constructions -/

/-- Applies f to every row. -/
def map (ν : Table p A) (f : (∀ v, A v) → ∀ u, A' u) : Table p A' := ⟨ν.Row, fun i => f (ν.row i), ν.total⟩

theorem Supported.map {U' : Finset V'} (h : ν.Supported U S) {f : (∀ v, A v) → ∀ u, A' u}
    (depends : ∀ x y, Agree U x y → Agree U' (f x) (f y)) : (ν.map f).Supported U' (f '' S) := fun y nonzero => by
  by_contra! none
  exact nonzero (h.cancel (fun x => Agree U' (f x) y) (fun _ _ agree => (depends _ _ agree).symm.trans)
    fun x mem => none _ ⟨x, mem, rfl⟩)

/-- Keeps the rows that contain the fixed tuple z. -/
def keep (ν : Table p A) (fixes : ν.Supported T {z}) : Table p A where
  Row := {i // Agree T (ν.row i) z}
  row i := ν.row i
  total := by simpa [count, Fintype.card_subtype] using fixes.count_eq_one

theorem Supported.keep {W : Finset V} (h : ν.Supported W S) (fixes : ν.Supported T {z}) (hT : T ⊆ W) (hU : U ⊆ W) :
    (ν.keep fixes).Supported U {x ∈ S | Agree T x z} := fun y nonzero => by
  by_contra! none
  refine nonzero (Eq.trans ?_ (h.cancel (fun x => Agree T x z ∧ Agree U x y)
    (fun _ _ agree => And.imp (agree.mono hT).symm.trans (agree.mono hU).symm.trans)
    fun x mem both => none x ⟨mem, both.1⟩ both.2))
  simp only [ite_and]
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) fun i => if Agree U (ν.row i) y then (1 : ZMod p) else 0).symm

/-- The table of all choices of one row from each of several tables. -/
def pi [Fintype X] (ν : X → Table p A) : Table p fun v => X → A v where
  Row := ∀ i, (ν i).Row
  row choice v i := (ν i).row (choice i) v
  total := by simp [Fintype.card_pi, total]

/-- Its counts are products of counts. So if one factor cancels, then the product cancels. -/
theorem count_pi [Fintype X] (ν : X → Table p A) (y : ∀ v, X → A v) :
    (pi ν).count U y = ∏ i, (ν i).count U fun v => y v i := by
  simp only [count]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun choice _ => ?_
  rw [prod_boole]
  congr 1
  exact propext ⟨fun h i _ v hv => congrFun (h v hv) i, fun h v hv => funext fun i => h i (mem_univ i) v hv⟩

theorem Supported.pi [Fintype X] {ν : X → Table p A} {S : X → Set (∀ v, A v)} (h : ∀ i, (ν i).Supported U (S i)) :
    (pi ν).Supported U {x | ∀ i, (fun v => x v i) ∈ S i} := fun y nonzero => by
  rw [count_pi] at nonzero
  choose x mem agree using fun i => h i (fun v => y v i) fun zero => nonzero (prod_eq_zero (mem_univ i) zero)
  exact ⟨fun v i => x i v, mem, fun v hv => funext fun i => agree i v hv⟩

end Table
end TractableCSP
