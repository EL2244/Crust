import CliqueToHypergraph.Ladder.Inner
import CliqueToHypergraph.Forgery.Construction
import CliqueToHypergraph.Table.Guessing

/-!
# The parts of the graph

The vertices are grouped into parts of size `n`, so that the steps of the reduction read disjoint sets of pairs. The
scores are built inside the parts `A`. The forgery reads the pairs from `A` and from `C` to the parts `B`. One of the
parts `C`, which we call `R`, indexes the solver's table, and the top of the ladder scores the rows of `R` on `A`.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

/-- The parts `A`, the parts `B`, and the parts `C`, of which `none` is `R`. -/
abbrev Part (h t d : ℕ) := Fin h ⊕ Fin t ⊕ Option (Fin (extra d))

/-- The vertices of the parts `C`. -/
abbrev Outer (d n : ℕ) := Option (Fin (extra d)) × Fin n

/-- Where the clique lies in each part. -/
def Trace (h t d n : ℕ) := Part h t d → Finset (Fin n)

/-- The pairs that are read before a rich set is known: inside `A`, from `A` to `B`, from `C` to `B`, and from `R` to
`A`. -/
abbrev Pair (h t d n : ℕ) :=
  InnerPair h n ⊕ (Fin t × Inner h n) × Fin n ⊕ (Fin t × Outer d n) × Fin n ⊕ Fin n × Inner h n

/-- The signs of these pairs. -/
abbrev View (h t d n : ℕ) := Pair h t d n → Bool

variable {h t d n : ℕ}

def View.inner (G : View h t d n) : InnerGraph h n := fun e => G (.inl e)
def View.ab (G : View h t d n) : CrossEdges t n (Inner h n) := fun e => G (.inr (.inl e))
def View.cb (G : View h t d n) : CrossEdges t n (Outer d n) := fun e => G (.inr (.inr (.inl e)))
def View.ra (G : View h t d n) : Fin n × Inner h n → Bool := fun e => G (.inr (.inr (.inr e)))

/-- The two vertices of a pair. -/
def ends : Pair h t d n → (Part h t d × Fin n) × (Part h t d × Fin n)
  | .inl e => ((.inl e.1.1.1, e.1.1.2), (.inl e.1.2.1, e.1.2.2))
  | .inr (.inl ((i, v), q)) => ((.inl v.1, v.2), (.inr (.inl i), q))
  | .inr (.inr (.inl ((i, c), q))) => ((.inr (.inr c.1), c.2), (.inr (.inl i), q))
  | .inr (.inr (.inr (r, v))) => ((.inr (.inr none), r), (.inl v.1, v.2))

theorem ends_injective : Function.Injective (ends : Pair h t d n → _) := by
  rintro (e | e | e | e) (e' | e' | e' | e') <;> simp +contextual [ends, Prod.ext_iff, Subtype.ext_iff]

theorem ends_ne_swap (e e' : Pair h t d n) : ends e ≠ (ends e').swap := by
  rcases e with ⟨e, he⟩ | e | e | e <;> rcases e' with ⟨e', he'⟩ | e' | e' | e' <;> simp [ends]
  omega

namespace Trace

variable (Y : Trace h t d n)

def inA : Finset (Inner h n) := univ.filter fun v => v.2 ∈ Y (.inl v.1)
def inB (i : Fin t) : Finset (Fin n) := Y (.inr (.inl i))
def inC : Finset (Outer d n) := univ.filter fun c => c.2 ∈ Y (.inr (.inr c.1))
def inR : Finset (Fin n) := Y (.inr (.inr none))

/-- The clique has between `α √n` and `2 √n` vertices in each part. -/
def Typical (α : ℝ) : Prop := ∀ part, α * √n ≤ (Y part).card ∧ (Y part).card ≤ 2 * √n

/-- The law of the signs, given the clique. -/
def view : Law (View h t d n) := planted 1 fun e => (ends e).1.2 ∈ Y (ends e).1.1 ∧ (ends e).2.2 ∈ Y (ends e).2.1

@[simp] theorem inPart_inA (b : Fin h) : inPart Y.inA b = Y (.inl b) := by ext; simp [inPart, inA]

theorem card_inA : Y.inA.card = ∑ b, (Y (.inl b)).card := by
  simp only [inA, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => by rw [← card_filter]; congr 1; ext; simp

/-- The law of the signs, given the clique and the inner graph. -/
def viewGiven (H : InnerGraph h n) : Law (View h t d n) :=
  (crossEdges Y.inA Y.inB).bind fun ab => (crossEdges Y.inC Y.inB).bind fun cb =>
    (planted 1 fun e : Fin n × Inner h n => e.1 ∈ Y.inR ∧ e.2 ∈ Y.inA).map fun ra =>
      Sum.elim H (Sum.elim ab (Sum.elim cb ra))

/-- The four groups of pairs are independent. -/
theorem view_eq : Y.view = (innerGraph Y.inA).bind Y.viewGiven := by
  have split {ι κ : Type} [Fintype ι] [Fintype κ] (E : ι ⊕ κ → Prop) (φ : (ι ⊕ κ → Bool) → ℝ) : (planted 1 E).ex φ =
      (planted 1 fun i => E (.inl i)).ex fun x => (planted 1 fun k => E (.inr k)).ex fun y => φ (Sum.elim x y) := by
    rw [planted, signs, Law.pi_sumElim]; rfl
  refine Law.ext' fun φ => ?_
  simp only [view, viewGiven, Law.ex_bind, Law.ex_map, split, innerGraph, crossEdges, inA, inB, inC, inR, ends,
    mem_filter, mem_univ, true_and]

end Trace

/-! ## The vertices of an entry of the table -/

/-- The vertices whose rows are multiplied for the entry `J`. -/
def verts (J : Entry d n) : Finset (Outer d n) := J.1.1.image (none, ·) ∪ univ.image fun b => (some b, J.2 b)

theorem verts_nonempty (J : Entry d n) : (verts J).Nonempty := ⟨(some 0, J.2 0), by simp [verts]⟩

theorem verts_injective : Function.Injective (verts : Entry d n → _) := fun J J' same =>
  Prod.ext (Subtype.ext (ext fun v => by simpa [verts] using Finset.ext_iff.1 same (none, v)))
    (funext fun b => by simpa [verts] using Finset.ext_iff.1 same (some b, J'.2 b))

theorem verts_subset (Y : Trace h t d n) (J : Entry d n) :
    verts J ⊆ Y.inC ↔ J.1.1 ⊆ Y.inR ∧ ∀ b, J.2 b ∈ Y (.inr (.inr (some b))) := by
  rw [verts, union_subset_iff, image_subset_iff, image_subset_iff]
  simp [Trace.inC, Trace.inR, subset_iff]

theorem card_entry_le : Fintype.card (Entry d n) ≤ n ^ (d + extra d) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul Support.card_le (by simp)

/-! ## Placing the parts in the graph -/

variable {N : ℕ} (place : Part h t d × Fin n ↪ Fin N)

/-- A pair of the reduction as a pair of vertices of the graph. -/
def edgeOf (e : Pair h t d n) : Edge 2 N :=
  ⟨{place (ends e).1, place (ends e).2}, card_pair fun same =>
    ends_ne_swap e e (Prod.ext (place.injective same) (place.injective same.symm))⟩

/-- The trace of a set of vertices. -/
def traceOf (X : Finset (Fin N)) : Trace h t d n := fun part => univ.filter fun v => place (part, v) ∈ X

/-- The vertices of the graph that make up a part. -/
def placed (part : Part h t d) : Finset (Fin N) := univ.image fun v => place (part, v)

theorem place_injective (part : Part h t d) : Function.Injective fun v => place (part, v) :=
  place.injective.comp (Prod.mk_right_injective part)

theorem card_placed (part : Part h t d) : (placed place part).card = n := by
  rw [placed, card_image_of_injective _ (place_injective place part), card_univ, Fintype.card_fin]

theorem card_traceOf (X : Finset (Fin N)) (part : Part h t d) :
    (traceOf place X part).card = (X ∩ placed place part).card := by
  rw [← card_image_of_injective _ (place_injective place part), inter_comm, ← filter_mem_eq_inter, placed, filter_image]
  rfl

theorem edgeOf_subset (e : Pair h t d n) : (edgeOf place e).1 ⊆ univ.map place :=
  insert_subset (mem_map_of_mem _ (mem_univ _)) (singleton_subset_iff.2 (mem_map_of_mem _ (mem_univ _)))

theorem edgeOf_injective : Function.Injective (edgeOf place) := by
  intro e e' same
  simp only [edgeOf, Subtype.ext_iff, ← coe_inj, coe_pair, Set.pair_eq_pair_iff, place.injective.eq_iff] at same
  exact ends_injective (Prod.ext_iff.2 (same.resolve_right fun swapped => ends_ne_swap e e' (Prod.ext_iff.2 swapped)))

theorem withClique_map_edgeOf (X : Finset (Fin N)) :
    ((withClique X).map fun G e => G (edgeOf place e)) = (traceOf place X).view := by
  rw [withClique_eq, planted_map_comp _ _ (edgeOf_injective place)]
  simp [Trace.view, traceOf, edgeOf, insert_subset_iff]

end CliqueToHypergraph
