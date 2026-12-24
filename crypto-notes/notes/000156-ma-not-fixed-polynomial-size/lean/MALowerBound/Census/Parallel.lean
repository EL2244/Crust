import MALowerBound.Census
import MALowerBound.Background.MerlinArthur
import MALowerBound.Definitions.Classes

/-!
# Census is one round of nonadaptive queries

The functions that are computed by census are exactly those that are computed in polynomial time with one round of
nonadaptive queries to NP. With `ByCensus.bind` this gives the known theorem that two rounds are no better
than one. The main proof does not use this file.
-/

noncomputable section

namespace MALowerBound

open Complexity

variable {α β X : Type} [Coded α] [Coded β] [Coded X] {f : α → β}

theorem ParallelNP.byCensus (h : ParallelNP f) : ByCensus ∅ enc f := by
  classical
  obtain ⟨L, hL, queries, output, fast, fast', eq⟩ := h
  have answers := ByCensus.map (O := ∅) (g := fun _ q => decide (q ∈ L)) fast.ptime
    (.ask (.of_mem (NPWith_empty ▸ hL) PTime.var))
  exact (answers.apply fun a l => output (a, l)).congr eq

open Classical in
/-- Ask about every member of a list, and compute from those for which the answer is yes. -/
theorem parallelNP_filter {p : α × X → Prop} (hp : PIn enc p NP) (l : α → List X) (g : α × List X → β)
    (hl : PolyTime l) (hg : PolyTime g) : ParallelNP fun a => g (a, (l a).filter fun x => p (a, x)) := by
  obtain ⟨L, hL, iff⟩ := hp.exists_lang
  replace iff : ∀ q, encode q ∈ L ↔ p q := fun q => (iff q).symm
  refine ⟨L, hL, fun a => (l a).map fun x => encode (a, x),
    fun q => g (q.1, (((l q.1).zip q.2).filter (·.2)).map (·.1)), by polytime, by polytime, fun a => ?_⟩
  refine congrArg (fun l => g (a, l)) ?_
  dsimp only
  induction l a with
  | nil => rfl
  | cons x l ih => by_cases h : p (a, x) <;> simp [h, iff, ih]

/-- For every count `N`, ask whether there is a run with that count, and which bits are 1 in the result of some such
run. The answers for the largest count spell the result. -/
theorem ByCensus.parallelNP [Inhabited β] (h : ByCensus ∅ enc f)
    (hβ : Recognized (enc : Unit → Tree) fun _ => β := by ptime) : ParallelNP f := by
  classical
  obtain ⟨Run, count, inNP, few, small, run, sound⟩ := h
  obtain ⟨B, hB, large⟩ : ∃ B : α → ℕ, PolyTime B ∧ ∀ a, count a < B a ∧ codeLength (f a) < B a := by
    obtain ⟨c, hc⟩ := (few.add small).le_poly_size
    refine ⟨fun a => poly c (codeLength a), by polytime, fun a => ?_⟩
    have : (enc (count a)).size + (enc (f a)).size ≤ poly c (codeLength a) := hc a
    simp only [size_enc_nat, codeLength_eq (f a)] at this ⊢
    omega
  let Yes (q : α × ℕ × ℕ) := ∃ y : Tree, codeLength y ≤ B q.1 ∧
    (true :: encode y).getD q.2.2 false = true ∧ (enc q.1, q.2.1, y) ∈ Run
  have yes : PIn enc Yes NP := NPWith_empty ▸
    guess (by polytime) (.guard (by ptime) (inNP.pull _ (show PTime _ _ by ptime)))
  have := hβ.pull (e' := (enc : α × List (ℕ × ℕ) → Tree)) (fun _ => ()) (.const _)
  refine (funext fun a => ?_ : _ = f) ▸ parallelNP_filter yes
    (fun a => (List.range (B a)).flatMap fun N => (List.range (B a + 1)).map fun j => (N, j))
    (fun q => (ofPrefix β ((List.range (B q.1)).map fun j =>
      decide (∃ N < B q.1, (N, j + 1) ∈ q.2 ∧ ∀ r ∈ q.2, r.1 ≤ N))).getD default) (by polytime) (by polytime)
  have short : codeLength (enc (f a)) ≤ B a := (large a).2.le
  have most (N j : ℕ) : Yes (a, N, j) → N ≤ count a := fun ⟨y, _, _, h⟩ => by have := sound a N y h; grind
  have spelled : (List.range (B a)).map ((encode (f a)).getD · false) =
      encode (f a) ++ List.replicate (B a - (encode (f a)).length) false := by
    have : (encode (f a)).length ≤ B a := short
    exact List.ext_getElem (by simp; omega) (by grind)
  dsimp only
  rw [List.map_congr_left (g := ((encode (f a)).getD · false)), spelled, ofPrefix_append, Option.getD_some]
  intro j hj
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨N, -, ⟨-, y, -, bit, h⟩, largest⟩
    obtain ⟨-, rfl⟩ := sound a N y h (largest (count a, 0) ⟨by simp [large], _, short, rfl, run a⟩)
    exact bit
  · exact fun bit => ⟨count a, (large a).1, ⟨by simpa [large] using hj, _, short, bit, run a⟩, fun r h => most _ _ h.2⟩

end MALowerBound
