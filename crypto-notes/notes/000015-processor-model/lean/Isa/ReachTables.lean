import Isa.Reach
/-!
# The places of a contract by tables

`Contract.inPlaces`, `outPlaces` and `tidy` search the lists of a contract once for each entry.  Here each list is read once
into a table; the results are the same, and the kernel evaluates them for contracts with thousands of entries.
-/
namespace Isa
open Core X86 Sym

def Val.out? : Val → Option Nat
  | .out j => some j
  | _ => none

/-- Adds to the table the place of the first entry for each number that it lacks. -/
def firsts (key : Val → Option Nat) : List (Place × Val) → Trie Place → Trie Place
  | [], t => t
  | e :: r, t =>
    match key e.2 with
    | none => firsts key r t
    | some i =>
      match t.get i with
      | some _ => firsts key r t
      | none => firsts key r (t.set i e.1)

theorem get_firsts {key : Val → Option Nat} {i : Nat} : ∀ (l : List (Place × Val)) (t : Trie Place),
    (firsts key l t).get i = (t.get i).or ((l.find? (key ·.2 == some i)).map (·.1))
  | [], t => by simp [firsts]
  | e :: r, t => by
    rw [firsts, List.find?_cons]
    split
    · next h => simp [get_firsts r, h]
    · next j h =>
      by_cases c : j = i
      · subst c; split <;> simp [get_firsts r, *]
      · have d : (some j == some i) = false := by simpa using c
        split <;> simp [get_firsts r, h, d, Ne.symm c]

def placesOf (t : Trie Place) (n : Nat) : List Place := (List.range n).map fun i => (t.get i).getD (.reg 0)

def Contract.inTable (c : Contract) : Trie Place := firsts Val.inp? c.pre .nil
def Contract.outTable (c : Contract) : Trie Place := firsts Val.out? c.post .nil
def Contract.inCount (c : Contract) : Nat := (c.pre.filterMap (·.2.inp?)).length

theorem Contract.get_inTable (c : Contract) (i : Nat) : c.inTable.get i = c.placeOf i := by
  rw [inTable, get_firsts, placeOf, Trie.get_nil, Option.none_or]
  congr 2; funext e; rw [Bool.eq_iff_iff]; cases e.2 <;> simp [Val.inp?]

theorem Contract.get_outTable (c : Contract) (j : Nat) : c.outTable.get j = (c.post.find? (·.2 == .out j)).map (·.1) := by
  rw [outTable, get_firsts, Trie.get_nil, Option.none_or]
  congr 2; funext e; rw [Bool.eq_iff_iff]; cases e.2 <;> simp [Val.out?]

theorem Contract.inPlaces_eq (c : Contract) : c.inPlaces = placesOf c.inTable c.inCount := by
  simp only [inPlaces, placesOf, inCount, get_inTable]

theorem Contract.outPlaces_eq (c : Contract) (n : Nat) : c.outPlaces n = placesOf c.outTable n := by
  simp only [outPlaces, placesOf, get_outTable]

/-- `Contract.tidy` with the tables of the inputs, of which there are `k`, and of the results. -/
def Contract.tidyBy (c : Contract) (ins outs : Trie Place) (k nD n : Nat) : Bool :=
  c.pre.all (fun e => match e.2 with
    | .inp i => Nat.blt i k && (ins.get i).getD (.reg 0) == e.1
    | _ => true) &&
  (List.range n).all (fun j => (outs.get j).isSome) &&
  c.pre.all (fun | (.cell b _, _) => c.regions.any (·.base == b) | _ => true) &&
  c.post.all (fun | (.cell b k, v) => v == .any || accOk c.regions b (8 * k) 8 false | _ => true) &&
  (c.regions.all (nD ≤ ·.base) && c.clobbered.all (· < Loc.count))

theorem Contract.tidy_eq (c : Contract) (nD n : Nat) : c.tidy nD n = c.tidyBy c.inTable c.outTable c.inCount nD n := by
  have a : ∀ i p, (c.inPlaces[i]? == some p) = (Nat.blt i c.inCount && (c.inTable.get i).getD (.reg 0) == p) := fun i p => by
    rw [inPlaces_eq, placesOf]
    by_cases h : i < c.inCount
    · simp [h, Nat.blt_eq.mpr h]
    · have : Nat.blt i c.inCount = false := Bool.eq_false_iff.2 fun k => h (Nat.blt_eq.mp k)
      simp [this, List.getElem?_eq_none, Nat.le_of_not_lt h]
  have b : ∀ j, c.post.any (·.2 == .out j) = (c.outTable.get j).isSome := fun j => by
    rw [get_outTable, Option.isSome_map, List.isSome_find?]
  simp only [tidy, tidyBy, a, b]; rfl

/-! ## Lists in which no key is repeated -/

/-- No key is listed twice, and none is among the bits of `seen`. -/
def unseen {α : Type} : List (Nat × α) → Nat → Bool
  | [], _ => true
  | e :: r, seen => !seen.testBit e.1 && unseen r (seen ||| 1 <<< e.1)

theorem unseen_lookup {α : Type} : ∀ {l : List (Nat × α)} {seen}, unseen l seen = true →
    ∀ e ∈ l, l.lookup e.1 = some e.2 ∧ seen.testBit e.1 = false
  | a :: r, seen, h, e, he => by
    simp only [unseen, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨by simp [List.lookup], h.1⟩
    · have k := unseen_lookup h.2 e he
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.one_shiftLeft, Nat.testBit_two_pow] at k
      have : (e.1 == a.1) = false := beq_false_of_ne fun z => of_decide_eq_false k.2.2 z.symm
      exact ⟨by rw [List.lookup, this]; exact k.1, k.2.1⟩

end Isa
