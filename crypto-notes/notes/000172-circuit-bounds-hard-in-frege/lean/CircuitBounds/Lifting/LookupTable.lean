import CircuitBounds.Basics.Strategies
import CircuitBounds.Seeded.Realization
/-!
# The lookup table

The seed has `m` slots, each of which may hold an input, and the circuit outputs 1 on the inputs held there. The function `f`
may have far more than `m` ones. But when the examiner asks about one of them, we put it in a slot of which she remembers
nothing. Against `t` answers we take `m = 2t + 1` slots, where the paper has `t`.
-/
noncomputable section
namespace CircuitBounds
open ProofSystems

/-- The seed of the lookup table. -/
abbrev Slots (m n : ℕ) := Fin m → Option (Input n)

namespace Slots
variable {m n : ℕ} {f : Input n → Bool}

def output : Wire (Slots m n) n := fun x α => ∃ j, x j = some α

/-- All that a wire of the slot `j` depends on: that slot, the input, and which slots hold the input. -/
def view (j : Fin m) (x : Slots m n) (α : Input n) := (x j, α, fun l => decide (x l = some α))

def design (m n : ℕ) : Design (Slots m n) n where
  Allowed w := ∃ j, ∀ α, Function.FactorsThrough (w · α) (view j · α)
  assumptions := ∅

theorem allows (j : Fin m) : (design m n).AllowsFunctionsOf (view j) := fun φ => ⟨j, fun _ _ _ => congrArg φ⟩

/-! ## The circuit -/

/-- A slot is compared with the input bit by bit. -/
theorem builds_comparison (j : Fin m) : Builds (design m n).Step ∅ (42 * n + 3) {fun x α => decide (x j = some α)} := by
  let bit (slot : Option (Input n)) (i : Fin n) := slot.any (· i)
  have agree (i : Fin n) : Builds (design m n).Step ∅ 22 {fun x α => bit (x j) i == α i} :=
    (Builds.seed (allows j fun v => bit v.1 i) fun _ _ _ => rfl).bind (b := 21) fun _ _ stored =>
      (Builds.input i (allows j fun v => v.2.1 i)).bind (b := 20) fun _ old given =>
        .binary (old (stored rfl)) (given rfl) ((allows j).comp (fun v => (bit v.1 i, v.2.1 i)) fun _ _ => rfl) (· == ·)
  have allAgree := (Builds.range agree).bind fun _ _ known =>
    Builds.all (w := fun x α => ∀ i, bit (x j) i = α i) _ (fun i => known ⟨i, rfl⟩)
      ((allows j).comp (fun v i => bit v.1 i == v.2.1 i) fun _ _ => rfl) (by simp)
  refine (allAgree.bind (b := 1 + 1) fun _ _ same => ?_).le (by simp; omega)
  refine (Builds.seed (allows j (·.1.isSome)) fun _ _ _ => rfl).bind fun _ old full => ?_
  refine .gate .and (full rfl) (old (same rfl)) (allows j (·.2.2 j)) fun x α => ?_
  cases e : x j <;> simp [view, bit, e, funext_iff]

theorem builds_output (j : Fin m) : Builds (design m n).Step ∅ (m * (42 * n + 23) + 1) {output} :=
  ((Builds.range builds_comparison).bind fun _ _ known =>
    Builds.any _ (fun l => known ⟨l, rfl⟩) ((allows j).comp (·.2.2) fun _ _ => rfl) (by simp [output])).le <| by
      rw [Fintype.card_fin]; linarith

/-! ## The bluff -/

/-- The table is a partial matching between the slots and the ones of `f`. -/
structure IsMatching (x : Slots m n) (f : Input n → Bool) : Prop where
  one : ∀ j α, x j = some α → f α = true
  once : ∀ j l α, x j = some α → x l = some α → j = l

/-- The examiner remembers a few wires, each on its input. The table can be made right on a further input `α` without
changing any of them, because each concerns only two slots: its own, and the one that holds its input. -/
theorem IsMatching.extend {x : Slots m n} (matching : x.IsMatching f) (seen : Finset (Fin m × Input n))
    (few : 2 * seen.card < m) (right : ∀ p ∈ seen, output x p.2 = f p.2) (α : Input n) :
    ∃ x' : Slots m n, x'.IsMatching f ∧ output x' α = f α ∧ ∀ p ∈ seen, view p.1 x' p.2 = view p.1 x p.2 := by
  by_cases already : output x α = f α
  · exact ⟨x, matching, already, fun _ _ => rfl⟩
  have absent (j) : x j ≠ some α := fun e => already ((decide_eq_true ⟨j, e⟩).trans (matching.one j α e).symm)
  have one : f α = true := by simpa [output, absent] using already
  let concerns (p : Fin m × Input n) : Finset (Fin m) := insert p.1 (Finset.univ.filter fun l => x l = some p.2)
  have two (p) : (concerns p).card ≤ 2 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    Finset.card_le_one.2 fun j hj l hl => matching.once j l p.2 (by simpa using hj) (by simpa using hl)
  obtain ⟨j, -, free⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := seen.biUnion concerns) (t := Finset.univ) <|
    (Finset.card_biUnion_le_card_mul _ _ 2 fun p _ => two p).trans_lt (by simpa [mul_comm] using few)
  refine ⟨fun l => if l = j then some α else x l, ⟨by grind [matching.one], by grind [matching.once]⟩,
    one ▸ decide_eq_true ⟨j, ite_eq_left rfl⟩, fun p mem => ?_⟩
  have unseen : j ≠ p.1 ∧ x j ≠ some p.2 := by simpa [concerns] using fun h => free (Finset.mem_biUnion.2 ⟨p, mem, h⟩)
  have other : α ≠ p.2 := fun e => already (e ▸ right p mem)
  simp only [view, Prod.mk.injEq, funext_iff]
  grind

theorem output_eq_of_view_eq {j : Fin m} {x x' : Slots m n} {α : Input n} (same : view j x' α = view j x α) :
    output x' α = output x α := by
  simpa [view, output] using congrArg (fun v => decide (∃ l, v.2.2 l = true)) same

section
variable {t : ℕ} {U : SeededCircuit n} {wire : Fin U.size → Wire (Slots (2 * t + 1) n) n} {π : PartialAssignment U.Var}

/-- The answers `π` come from a matching that is right on all the inputs that they mention. -/
def Explains (wire : Fin U.size → Wire (Slots m n) n) (f : Input n → Bool) (x : Slots m n) (π : PartialAssignment U.Var) :=
  x.IsMatching f ∧ ∀ l ∈ π, output x l.1.1 = f l.1.1 ∧ wire l.1.2 x l.1.1 = l.2

theorem Explains.extend (realizes : U.Realizes (design _ n) wire) {x} (explains : Explains wire f x π)
    (few : π.toFinset.card ≤ t) (α : Input n) : ∃ x', Explains wire f x' π ∧ output x' α = f α := by
  choose slot depends using fun a => (realizes a).1
  let seen := π.toFinset.image fun l => (slot l.1.2, l.1.1)
  have : seen.card ≤ t := Finset.card_image_le.trans few
  obtain ⟨x', matching, right, same⟩ := explains.1.extend seen (by omega)
    (Finset.forall_mem_image.2 fun l hl => (explains.2 l (List.mem_toFinset.1 hl)).1) α
  refine ⟨x', ⟨matching, fun l hl => ?_⟩, right⟩
  have same := same _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hl))
  rw [output_eq_of_view_eq same, show wire l.1.2 x' l.1.1 = wire l.1.2 x l.1.1 from depends _ _ same]
  exact explains.2 l hl

theorem strategy (realizes : U.Realizes (design _ n) wire) (last : wire U.output = output) :
    (U.tau f).Strategy t fun π => π.toFinset.card ≤ t ∧ ∃ x, Explains wire f x π where
  empty := ⟨by simp, fun _ => none, ⟨nofun, nofun⟩, by simp⟩
  forget := fun ⟨few, x, matching, answers⟩ fewer =>
    ⟨(Finset.card_le_card fun l => by simpa using @fewer l).trans few, x, matching, fun l hl => answers l (fewer hl)⟩
  extend := by
    rintro π ⟨few, x, explains⟩ room ⟨α, a⟩
    obtain ⟨x', ⟨matching, answers⟩, right⟩ := explains.extend realizes few α
    exact ⟨wire a x' α, (List.toFinset_card_le _).trans room, x', matching, List.forall_mem_cons.2 ⟨⟨right, rfl⟩, answers⟩⟩
  safe := by
    rintro π P ⟨few, x, explains⟩ (always | ⟨_, ⟨α, g, rfl⟩, implies⟩)
    · exact ⟨fun v => wire v.2 x v.1, fun l hl => (explains.2 l hl).2, always _⟩
    obtain ⟨x', ⟨-, answers⟩, right⟩ := explains.extend realizes few α
    obtain holds | ⟨_, ⟨⟩, _⟩ := realizes.constraint g
    exact ⟨fun v => wire v.2 x' v.1, fun l hl => (answers l hl).2, implies _ (holds x' α f (last ▸ right))⟩

end

end Slots

/-- **Lemma 10.4.** For a circuit of size O(tn), the formula τ_f(U) is `t`-consistent for every `f`. -/
theorem lookup_table (n t : ℕ) :
    ∃ U : SeededCircuit n, U.size ≤ 84 * (t + 1) * (n + 1) ∧ ∀ f, (U.tau f).Consistent t := by
  obtain ⟨U, wire, size, realizes, last⟩ := (Slots.builds_output (m := 2 * t + 1) (n := n) 0).toCircuit
  exact ⟨U, by nlinarith, fun _ => ⟨_, Slots.strategy realizes last⟩⟩

end CircuitBounds
