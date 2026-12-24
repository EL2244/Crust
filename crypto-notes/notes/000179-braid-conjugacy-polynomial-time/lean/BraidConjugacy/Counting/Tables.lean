import BraidConjugacy.Counting.NorthWest
import BraidConjugacy.Counting.Stirring
import BraidConjugacy.Counting.Forks
import Shared.Complexity.Definitions.Encoding

/-!
# Tables of frequencies

A table lists the itineraries of one length with their frequencies, in binary. Three operations on tables suffice to
follow a loop through a braid word without writing the loop out: counting the turns of a short word, passing to
itineraries with one more letter, and applying a generator.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Finset Complexity

/-- Itineraries with their frequencies. -/
abbrev Table : Type := Finset (Itinerary × Binary ℕ)

/-- The table of those members of `S` at which `N` is not zero. -/
def tabulate (S : Finset Itinerary) (N : ℕ → Word → ℕ → ℕ) : Table :=
  {e ∈ S | N e.1 e.2.1 e.2.2 ≠ 0}.image fun e => (e, ⟨N e.1 e.2.1 e.2.2⟩)

/-- The table of the itineraries of `x` with `m` letters. -/
def table (x : F) (m : ℕ) : Table := (itineraries x m).image fun e => (e, ⟨frequency x e.1 e.2.1 e.2.2⟩)

/-- The frequency that a table gives to an itinerary. -/
def Table.lookup (T : Table) (a : ℕ) (v : Word) (b : ℕ) : ℕ := ∑ e ∈ T, if e.1 = (a, v, b) then e.2.val else 0

/-- The itineraries without letters. -/
def turns (n : ℕ) : Finset Itinerary := sides n ×ˢ {[]} ×ˢ sides n

/-- The table of the turns of a reduced word. -/
def Table.ofWord (n : ℕ) (w : Word) : Table :=
  tabulate (turns n) fun a _ b =>
    #{p ∈ (range (w.length + 1)).biUnion fun t => {(invRev (w.take t), w.drop t), (w.drop t, invRev (w.take t))} |
      headSide p.1 ≠ headSide p.2 ∧ headSide p.1 = a ∧ headSide p.2 = b}

/-- The table of the itineraries with one more letter. -/
def Table.extend (n : ℕ) (T : Table) : Table :=
  tabulate ((T ×ˢ sides n ×ˢ range n ×ˢ (univ : Finset Bool)).image fun p => (p.2.1, p.2.2 :: p.1.1.2.1, p.1.1.2.2))
    (longerFrequency n T.lookup)

/-- The table of the turns after the generator `g` has acted. -/
def Table.stir (n : ℕ) (g : Letter) (T : Table) : Table :=
  tabulate (turns n) fun a _ b => stirredFrequency n (fun a v b => T.lookup a v b + (T.extend n).lookup a v b) g a b

variable {x : F} {m n : ℕ}

theorem lookup_table (a : ℕ) (v : Word) (b : ℕ) :
    (table x m).lookup a v b = if v.length = m then frequency x a v b else 0 := by
  rw [Table.lookup, table, sum_image fun _ _ _ _ h => (Prod.mk.inj h).1]
  simp only [sum_ite_eq', mem_itineraries]
  grind

theorem tabulate_eq_table {S : Finset Itinerary} {N : ℕ → Word → ℕ → ℕ} (all : itineraries x m ⊆ S)
    (h : ∀ a v b, (a, v, b) ∈ S → v.length = m ∧ N a v b = frequency x a v b) : tabulate S N = table x m := by
  have support : {e ∈ S | N e.1 e.2.1 e.2.2 ≠ 0} = itineraries x m := by
    ext ⟨a, v, b⟩
    refine mem_filter.trans ⟨fun ⟨mem, ne⟩ => mem_itineraries.2 ⟨(h a v b mem).1, (h a v b mem).2 ▸ ne⟩, fun mem => ?_⟩
    exact ⟨all mem, (h a v b (all mem)).2.symm ▸ (mem_itineraries.1 mem).2⟩
  rw [tabulate, support]
  exact image_congr fun e he => by rw [(h e.1 e.2.1 e.2.2 (all he)).2]

theorem tabulate_turns {N : ℕ → Word → ℕ → ℕ} (hx : x ∈ Fr 0 n) (h : ∀ a b, N a [] b = frequency x a [] b) :
    tabulate (turns n) N = table x 0 := by
  refine tabulate_eq_table (fun ⟨a, v, b⟩ mem => ?_) fun a v b mem => ?_
  · rw [mem_itineraries, List.length_eq_zero_iff] at mem
    have := sides_of_frequency hx mem.2
    exact mem_product.2 ⟨this.1, mem_product.2 ⟨mem_singleton.2 mem.1, this.2.1⟩⟩
  · obtain rfl : v = [] := mem_singleton.1 (mem_product.1 (mem_product.1 mem).2).1
    exact ⟨rfl, h a b⟩

theorem ofWord_eq_table (hx : x ∈ Fr 0 n) : Table.ofWord n x.toWord = table x 0 := by
  classical
  refine tabulate_turns hx fun a b => ?_
  have cut (t : ℕ) := toWord_of_eq_append (List.take_append_drop t x.toWord).symm
  have words (S : Finset (F × F)) (P : Word × Word → Prop) [DecidablePred P] :
      #{p ∈ S.image (Prod.map toWord toWord) | P p} = #{p ∈ S | P (Prod.map toWord toWord p)} := by
    rw [filter_image, card_image_of_injective _ (toWord_injective.prodMap toWord_injective)]
  rw [frequency, liftCount_eq_card (R := fun p => dir p.1 = a ∧ dir p.2 = b) (by simp), through, filter_filter]
  refine Eq.trans ?_ (words _ fun p => headSide p.1 ≠ headSide p.2 ∧ headSide p.1 = a ∧ headSide p.2 = b)
  simp only [biUnion_image, image_insert, image_singleton, Prod.map, toWord_inv, cut, FreeGroup.norm]

theorem extend_table (hx : IsLoop n x) : (table x m).extend n = table x (m + 1) := by
  refine tabulate_eq_table (fun ⟨a, w, b⟩ mem => ?_) fun a w b mem => ?_
  · obtain ⟨length, ne⟩ := mem_itineraries.1 mem
    obtain ⟨l, v, rfl⟩ := List.exists_cons_of_length_eq_add_one length
    have bounds := sides_of_frequency hx.mem ne
    exact mem_image.2 ⟨(_, a, l), mem_product.2
      ⟨mem_image_of_mem _ (mem_itineraries.2 ⟨Nat.succ_inj.1 length, frequency_tail_ne_zero ne⟩),
        mem_product.2 ⟨bounds.1, mem_product.2 ⟨mem_range.2 (bounds.2.2 l List.mem_cons_self), mem_univ _⟩⟩⟩, rfl⟩
  · obtain ⟨⟨_, _, l⟩, hp, same⟩ := mem_image.1 mem
    obtain ⟨⟨_, v, _⟩, old, rfl⟩ := mem_image.1 (mem_product.1 hp).1
    cases same
    have length := (mem_itineraries.1 old).1
    rw [frequency_eq_longerFrequency hx (List.cons_ne_nil _ _)]
    simp only [longerFrequency, lookup_table, List.length_dropLast, List.length_cons, List.tail_cons, length,
      Nat.add_sub_cancel, ite_true, and_self]

theorem stir_table {g : Letter} (hx : IsLoop n x) (hg : g.1 + 1 < n) :
    (table x 0).stir n g = table (braid [g] • x) 0 := by
  refine tabulate_turns (smul_mem_Fr (OnStrands.mem (by simpa [OnStrands] using hg)) hx.mem) fun a b => ?_
  rw [frequency_stirred hx.mem hg, extend_table hx]
  simp [stirredFrequency, exitFrequency, lookup_table]

end BraidConjugacy
