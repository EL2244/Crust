import LinearLength.Background.Codes
import Shared.Complexity.PolyTime

/-!
# Hypergraphs that an algorithm knows

The algorithms of the scheme need the hypergraph and its multipliers, and it is all the same to them whether these are
computed from the security parameter or given as advice. So we let `e a` stand for whatever the algorithms receive at
the index `a`. In the library's words, `PTime e f` says that `f a` is computed from `e a` in polynomial time, and
`Listed e ι` says the same of the list of all elements of `ι a`.
-/

noncomputable section

namespace LinearLength
open Complexity

universe u v

variable {α : Type u} {α' : Type v} {F : Type} [Field F] [Coded F] {k : ℕ}

/-- The hypergraph, and a square matrix whose rows span the code `T`, are computed in polynomial time. -/
structure Computed (e : α → Tree) (H : α → Hypergraph k) [∀ a, Coded (H a).Edge] [∀ a, Coded (H a).Unknown]
    (T : ∀ a, LinearCode F (H a).Edge) : Prop where
  unknowns : Listed e fun a => (H a).Unknown
  table : PTime e fun a => (H a).unknown
  generators : ∃ G : ∀ a, (H a).Edge → (H a).Edge → F, PTime e G ∧ ∀ a, Submodule.span F (Set.range (G a)) = T a

namespace Computed
variable {e : α → Tree} {H : α → Hypergraph k} [∀ a, Coded (H a).Edge] [∀ a, Coded (H a).Unknown]
  {T : ∀ a, LinearCode F (H a).Edge}

theorem edges (computed : Computed e H T) : Listed e fun a => (H a).Edge := computed.table.listed

/-- An input from which `e` can be computed serves just as well. -/
theorem pull (computed : Computed e H T) {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Computed e' (fun a => H (φ a)) fun a => T (φ a) :=
  let ⟨_, ptime, spans⟩ := computed.generators
  ⟨computed.unknowns.pull φ hφ, computed.table.pull φ hφ, _, ptime.pull φ hφ, fun a => spans (φ a)⟩

end Computed

/-- Whatever has a short code can be added to the input as advice. -/
theorem exists_advised {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} (short : PSize e f) :
    ∃ e' : α → Tree, PTree e' e ∧ (PBound e fun a => (e' a).size) ∧ PTime e' f :=
  ⟨fun a => .node (e a) (enc (f a)), PTree.self.fst, (PBound.size.add short).add (.const 1), PTree.self.snd⟩

/-- If the elements of a finite type are named by numbers, then it is enough to know how many there are. -/
theorem listed_ofFinite {e : α → Tree} {ι : α → Type} [∀ a, Fintype (ι a)]
    (size : PTime e fun a => Fintype.card (ι a)) :
    let (a : α) : Coded (ι a) := .ofFinite _
    Listed e ι := by
  intro _
  have numbers : Listed e fun a => Fin (Nat.card (ι a)) := .fin (size.congr fun _ => Nat.card_eq_fintype_card)
  exact .of_range (φ := fun a => Finite.equivFin (ι a)) (fun _ _ => rfl) numbers fun a i =>
    iff_of_true (mem_allOf i) ((Finite.equivFin (ι a)).surjective i)

/-- **Any hypergraph of polynomial size can be given as advice,** along with any code. The input `e'` consists of `e`
and the advice, and its length is polynomial in that of `e`. -/
theorem exists_computed_from_advice [Finite F] {e : α → Tree} (H : α → Hypergraph k)
    (T : ∀ a, LinearCode F (H a).Edge) (few_edges : PBound e fun a => (H a).M)
    (few_unknowns : PBound e fun a => Fintype.card (H a).Unknown) :
    ∃ (_ : ∀ a, Coded (H a).Edge) (_ : ∀ a, Coded (H a).Unknown) (e' : α → Tree),
      PTree e' e ∧ (PBound e fun a => (e' a).size) ∧ Computed e' H T := by
  let (a : α) : Coded (H a).Edge := .ofFinite _
  let (a : α) : Coded (H a).Unknown := .ofFinite _
  choose G spans using fun a => exists_generators (T a)
  -- The first piece of advice is the numbers of edges and of unknowns. The second is the two tables.
  obtain ⟨e₁, input₁, short₁, sizes⟩ := exists_advised (few_edges.size_enc_nat.pair few_unknowns.size_enc_nat)
  have edges : Listed e₁ fun a => (H a).Edge := listed_ofFinite sizes.fst
  have unknowns : Listed e₁ fun a => (H a).Unknown := listed_ofFinite sizes.snd
  obtain ⟨e₂, input₂, short₂, tables⟩ :=
    exists_advised (Bounded.psize (e := e₁) (by ptime) fun a => ((H a).unknown, G a))
  exact ⟨_, _, e₂, input₁.pull id input₂, short₂.pull_of_size id short₁,
    unknowns.pull id input₂, tables.fst, G, tables.snd, spans⟩

/-- A bound that is polynomial in the length of the number `M`, written in unary, is at most a power of `M + 2`. -/
theorem exists_le_pow_of_pbound {M size : α → ℕ} (polynomial : PBound (fun a => enc (M a)) size) :
    ∃ c, ∀ a, size a ≤ (M a + 2) ^ c := by
  obtain ⟨c, small⟩ := polynomial
  refine ⟨2 * c, fun a => (small a).trans ?_⟩
  rw [pow_mul, size_enc_nat, add_sq]
  exact Nat.pow_le_pow_left (by omega) c

end LinearLength
