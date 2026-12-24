import ArbitraryGates.Moves.Tools
import ArbitraryGates.Sums.Compaction

/-! # Paying only for the flagged items

Compaction lets a program run an expensive tool on a few flagged items alone: it gathers them in a short list of slots,
runs the tool there, and moves the results back. Below, there are at most `m` items and `n ≤ m` slots, and `u` bounds
both the length of an item and the price of a guessed bit. -/

noncomputable section
namespace ArbitraryGates.Solves
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ι α β γ : Type} [Fintype ι] [Strings α] [Strings β] [Strings γ] {N c k m n u : ℕ}

/-- The flagged items are gathered in the slots. -/
theorem gather (large : 4 ≤ n) (slots : n ≤ m) (items : Fintype.card ι ≤ m) (short : len α < u)
    (guesses : O.guessPrice ≤ u) :
    Solves O N (fun x : ι → Bool × α => sparsity * flagged x ≤ n)
      (fun x (y : Fin n → Bool × α) => ∀ a, (∃ r, y r = (true, a)) ↔ ∃ i, x i = (true, a)) (2 ^ 25 * (m * u)) := by
  obtain ⟨size, small, ⟨S⟩⟩ := exists_compaction ι large (Nat.mul_div_le n sparsity)
  have wiring := S.gather (false, blank α)
  refine ((select S).start fun (x : ι → Bool × α) i => (x i).1).output
    (fun p r => (S.source p.2 r).elim (false, blank α) p.1) (fun x guess valid a => ⟨?_, ?_⟩)
    fun x few => (Nat.le_div_iff_mul_le sparsity_pos).2 ((mul_comm _ _).trans_le few)
  · rintro ⟨r, holds⟩
    cases source : S.source guess r <;> simp only [source, Option.elim] at holds
    exacts [by simp at holds, ⟨_, holds⟩]
  · rintro ⟨i, holds⟩
    exact ⟨S.slot guess i, by simp only [(valid _ i).2 ⟨congrArg Prod.fst holds, rfl⟩, Option.elim, holds]⟩

/-- A tool that answers one question at each slot answers the questions of all flagged items. The questions may be about
some common data, of the type `γ`. -/
theorem sparsely {Answers : γ → α → β → Prop}
    (tool : Solves O N (fun _ => True) (fun (x : γ × (Fin n → α)) (z : Fin n → β) => ∀ r, Answers x.1 (x.2 r) (z r)) c)
    (large : 4 ≤ n) (slots : n ≤ m) (items : Fintype.card ι ≤ m) (questions : len α < u) (answers : len β < u)
    (guesses : O.guessPrice ≤ u) :
    Solves O N (fun x : γ × (ι → Bool × α) => sparsity * flagged x.2 ≤ n)
      (fun x (z : ι → β) => ∀ i, (x.2 i).1 → Answers x.1 (x.2 i).2 (z i)) (c + 2 ^ 26 * (m * u)) := by
  obtain ⟨size, small, ⟨S⟩⟩ := exists_compaction ι large (Nat.mul_div_le n sparsity)
  have there := S.gather (blank α)
  have back := S.scatter β
  have selected := (select (O := O) (N := N) S).start fun (x : γ × (ι → Bool × α)) i => (x.2 i).1
  have answered := selected.also tool fun p => (p.1.1, fun r => (S.source p.2 r).elim (blank α) fun i => (p.1.2 i).2)
  refine answered.output (fun p i => p.2.2 (S.slot p.2.1 i)) ?_
    (fun x few => ⟨(Nat.le_div_iff_mul_le sparsity_pos).2 ((mul_comm _ _).trans_le few), by simp⟩) (by gates) ?_
  · rintro x ⟨guess, z⟩ ⟨valid, right⟩ i flag
    simpa only [(valid _ i).2 ⟨flag, rfl⟩, Option.elim] using right (S.slot guess i)
  · have overhead : size * (7 + O.guessPrice + len α + len β) + 3 * ((n + Fintype.card ι) * len β) + 12 ≤
      2 ^ 26 * (m * u) := by cost
    lengths
    linarith [S.short]

open Classical in
/-- **Light and heavy inputs.** A task costs `c` on a light input and `k` times as much on any input. If only a small
fraction of many inputs are heavy, all of them are done at O(c) each. -/
theorem light_and_heavy {Light : α → Prop} {R : α → β → Prop} (test : HasCirc Light c) (idle : ∃ x, Light x)
    (light : Solves O (k * n) Light R c) (any : Solves O n (fun _ => True) R (k * c)) (inputs : Fintype.card ι = k * n)
    (pos : 0 < k) (large : 4 ≤ n) (short : len α + len β < u) (guesses : O.guessPrice ≤ u) (price : 2 ^ 26 * u ≤ c) :
    Solves O 1 (fun x : ι → α => sparsity * (univ.filter fun i => ¬Light (x i)).card ≤ n)
      (fun x (z : ι → β) => ∀ i, R (x i) (z i)) (10 * (Fintype.card ι * c)) := by
  obtain ⟨idle, isLight⟩ := idle
  have slots : n ≤ Fintype.card ι := inputs ▸ Nat.le_mul_of_pos_left n pos
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- The cheap program runs everywhere, with the heavy inputs replaced. The other one runs on the heavy inputs alone.
  have first := (light.each (N' := 1) ι (by simp [inputs])).start fun (x : ι → α) i => if Light (x i) then x i else idle
  have atSlots := ((any.each (N' := 1) (Fin n) (by simp)).start (s := 0) fun x : Unit × (Fin n → α) => x.2).weaken
    (P' := fun _ => True) (fun _ _ h => h) (by simp)
  have heavy := sparsely (Answers := fun _ => R) atSlots large slots le_rfl (by omega) (by omega) guesses
  refine (first.also heavy fun p => ((), fun i => (decide ¬Light (p.1 i), p.1 i))).output
    (fun p i => if Light (p.1 i) then p.2.1 i else p.2.2 i) ?_ (fun x few => ⟨fun i => ?_, ?_⟩) (by gates) ?_
  · rintro x z ⟨ifLight, ifHeavy⟩ i
    by_cases h : Light (x i)
    · simpa [h] using ifLight i
    · simpa [h] using ifHeavy i
  · by_cases h : Light (x i) <;> simp [h, isLight]
  · exact fun _ _ => by simpa [flagged] using few
  · have data : Fintype.card ι * (20 * (len α + len β + 1)) ≤ Fintype.card ι * c := by gcongr; omega
    lengths
    linarith [Nat.mul_le_mul_left (Fintype.card ι) price, congrArg (· * c) inputs,
      Nat.zero_le (Fintype.card ι * len α), Nat.zero_le (Fintype.card ι * len β)]

end ArbitraryGates.Solves
