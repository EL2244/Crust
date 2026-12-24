import BraidConjugacy.Leaf.Survey
import BraidConjugacy.Loops.Veering

/-!
# The next loop that a braid fixes

Let a braid move all loops to one side, and fix some. Stirring any other loop backwards drives it towards the next fixed
loop, which soon shows up among the closest returns of the stirred loop to the original one. The picture is that of the
paper's Section 5.1, where an arc winds around the wall of a tube a little further in each round.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n : ℕ} {g : Word} {c d : LoopCode} {L : List LoopCode} {β φ : Braid} {x y y' : F}

/-- `y` is the first simple loop after `x` that the braid `β` fixes. -/
structure IsNext (n : ℕ) (β : Braid) (x y : F) : Prop where
  essential : Essential n y
  fixed : β • y = y
  lt : x < y
  le : ∀ z, Simple z → β • z = z → x < z → y ≤ z

/-- `φ` takes the simple loops that `β` fixes to those that `β'` fixes. -/
def TakesFixed (n : ℕ) (φ β β' : Braid) : Prop := ∀ x, IsLoop n x → (β' • φ • x = φ • x ↔ β • x = x)

/-- Such a braid takes the next fixed loop to the next fixed loop. -/
theorem IsNext.smul_eq {β' : Braid} (h : IsNext n β x y) (h' : IsNext n β' (φ • x) y') (hφ : φ ∈ Br 0 n)
    (takes : TakesFixed n φ β β') : φ • y = y' := by
  obtain ⟨z, rfl⟩ : ∃ z, φ • z = y' := ⟨_, smul_inv_smul ..⟩
  have hz : IsLoop n z := by simpa using h'.essential.toIsLoop.smul (inv_mem hφ)
  exact le_antisymm (φ.smul_le_smul.2 (h.le z hz.simple ((takes z hz).1 h'.fixed) (φ.smul_lt_smul.1 h'.lt)))
    (h'.le _ (h.essential.smul hφ).simple ((takes y h.essential.toIsLoop).2 h.fixed) (φ.smul_lt_smul.2 h.lt))

/-- The braid moves all loops to one side, and fixes an essential one. -/
structure Sweeps (n : ℕ) (g : Word) : Prop where
  onStrands : OnStrands 0 n g
  veering : Veering (braid g)
  fixes : ∃ x, Essential n x ∧ braid g • x = x

/-- The fixed loops after `c` that show up as closest returns of its iterates. -/
def fixedAfter (n : ℕ) (g : Word) (c : LoopCode) : List LoopCode :=
  ((List.range (iterations n + 1)).flatMap fun k =>
    (listReturns n (c.moved (powWord (invRev g) k)) c).flatMap fun d => [d, d.inv]).filter
      fun d => loopLT n c d && loopEq n (d.moved g) d

/-- The loop of a list that leaves the base point first. -/
def minLoop (n : ℕ) (L : List LoopCode) : Option LoopCode := L.find? fun d => L.all fun e => !loopLT n e d

/-- The first fixed loop after `c`. -/
def nextFixed (n : ℕ) (g : Word) (c : LoopCode) : LoopCode := normalise n ((minLoop n (fixedAfter n g c)).getD c)

@[polytime] theorem polyTime_fixedAfter :
    PolyTime fun p : ℕ × Word × LoopCode => fixedAfter p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_nextFixed :
    PolyTime fun p : ℕ × Word × LoopCode => nextFixed p.1 p.2.1 p.2.2 := by polytime

/-- How much larger the next fixed loop can be. -/
def nextGrowth (n : ℕ) (g : Word) : ℕ := 3 * (iterations n * g.length) + 2 * n + 1

theorem minLoop_eq (loops : ∀ e ∈ L, IsLoop n (loop e)) (hd : d ∈ L) (first : ∀ e ∈ L, loop d ≤ loop e) :
    ∃ e, minLoop n L = some e ∧ loop e = loop d := by
  have notLT {d e} (hd : d ∈ L) (he : e ∈ L) : (!loopLT n e d) ↔ loop d ≤ loop e := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, loopLT_iff (loops e he) (loops d hd), not_lt]
  unfold minLoop
  generalize found : List.find? _ L = result
  cases result with
  | none =>
    exact (List.find?_eq_none.1 found d hd (List.all_eq_true.2 fun e he => (notLT hd he).2 (first e he))).elim
  | some e =>
    have he := List.mem_of_find?_eq_some found
    have passes := List.find?_some found
    exact ⟨e, rfl, le_antisymm ((notLT he hd).1 (List.all_eq_true.1 passes d hd)) (first e he)⟩

theorem Sweeps.isLoop_iterate (h : Sweeps n g) (hc : IsLoop n (loop c)) (k : ℕ) :
    IsLoop n (loop (c.moved (powWord (invRev g) k))) :=
  loop_moved _ c ▸ hc.smul ((onStrands_invRev.2 h.onStrands).powWord k).mem

theorem Sweeps.test_iff (h : Sweeps n g) (hc : IsLoop n (loop c)) (hd : IsLoop n (loop d)) :
    (loopLT n c d && loopEq n (d.moved g) d) ↔ loop c < loop d ∧ braid g • loop d = loop d := by
  rw [Bool.and_eq_true, loopLT_iff hc hd, loopEq_iff (loop_moved g d ▸ hd.smul h.onStrands.mem) hd, loop_moved]

theorem Sweeps.of_mem_fixedAfter (h : Sweeps n g) (hc : IsLoop n (loop c)) (hd : d ∈ fixedAfter n g c) :
    IsLoop n (loop d) ∧ loop c < loop d ∧ braid g • loop d = loop d := by
  obtain ⟨mem, passes⟩ := List.mem_filter.1 hd
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨k, -, e, he, eq⟩ := mem
  have stirred := h.isLoop_iterate hc k
  have he := isLoop_of_return stirred hc ((mem_listReturns stirred hc).1 ⟨e, he, rfl⟩)
  have hd : IsLoop n (loop d) := by rcases eq with rfl | rfl; exacts [he, loop_inv e ▸ he.inv]
  exact ⟨hd, (h.test_iff hc hd).1 passes⟩

/-- The list contains the next fixed loop, which is only additively larger than `c`. -/
theorem Sweeps.exists_isNext (h : Sweeps n g) (hc : Essential n (loop c)) (moved : braid g • loop c ≠ loop c) :
    ∃ d ∈ fixedAfter n g c, IsNext n (braid g) (loop c) (loop d) ∧
      ∀ H, Small H (loop c) → Small (H + nextGrowth n g) (loop d) := by
  obtain ⟨x, hx, fixes⟩ := h.fixes
  obtain ⟨k, hk, y, ret, hy, fixed, below, above, least⟩ :=
    (steady_of_fixed h.onStrands.mem hx fixes).exists_brackets h.veering hc moved
  have stirred := h.isLoop_iterate hc.toIsLoop k
  rw [← braid_invRev, ← braid_powWord, ← loop_moved] at ret
  have next : IsNext n (braid g) (loop c) y⁻¹ :=
    ⟨hy.inv, by rw [smul_inv', fixed], above, fun z simple hz lt => least z simple hz (below.trans lt)⟩
  obtain ⟨d, hd, value⟩ : ∃ d ∈ fixedAfter n g c, loop d = y⁻¹ := by
    obtain ⟨e, he, d, hd, value⟩ :
        ∃ e ∈ listReturns n (c.moved (powWord (invRev g) k)) c, ∃ d ∈ [e, e.inv], loop d = y⁻¹ := by
      rcases ret with ret | ret <;> obtain ⟨e, he, eq⟩ := (mem_listReturns stirred hc.toIsLoop).2 ret
      exacts [⟨e, he, e.inv, by simp, by rw [loop_inv, eq]⟩, ⟨e, he, e, by simp, eq⟩]
    rw [← value] at next
    exact ⟨d, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨e, he, hd⟩⟩,
      (h.test_iff hc.toIsLoop next.essential.toIsLoop).2 ⟨next.lt, next.fixed⟩⟩, value⟩
  refine ⟨d, hd, value ▸ next, fun H small => ?_⟩
  have long : Small (H + 3 * (iterations n * g.length)) (loop (c.moved (powWord (invRev g) k))) :=
    loop_moved _ c ▸ (small.smul _).mono (by simpa [invRev] using Nat.mul_le_mul_right g.length hk)
  rw [value, nextGrowth]
  rcases ret with ret | ret
  · exact ((hy.toIsLoop.small_of_crossing long (small.mono (by omega)) ret.1).inv
      hy.toIsLoop.abs_wind_le).mono (by omega)
  · exact (hy.inv.toIsLoop.small_of_crossing long (small.mono (by omega)) ret.1).mono (by omega)

/-- **The algorithm finds the next fixed loop,** with a code whose length depends only on the size of `c`. -/
theorem Sweeps.nextFixed_spec (h : Sweeps n g) (hc : Essential n (loop c)) (moved : braid g • loop c ≠ loop c) :
    IsNext n (braid g) (loop c) (loop (nextFixed n g c)) ∧ ∀ H, Small H (loop c) →
      Small (H + nextGrowth n g) (loop (nextFixed n g c)) ∧
        codeLength (nextFixed n g c) ≤ codeBound n (H + nextGrowth n g) := by
  obtain ⟨d, hd, next, small⟩ := h.exists_isNext hc moved
  have sound (e) (he : e ∈ fixedAfter n g c) := h.of_mem_fixedAfter hc.toIsLoop he
  obtain ⟨e, found, same⟩ := minLoop_eq (fun e he => (sound e he).1) hd fun e he =>
    next.le _ (sound e he).1.simple (sound e he).2.2 (sound e he).2.1
  rw [← same] at next small
  have he := next.essential.toIsLoop
  rw [nextFixed, found, Option.getD_some, loop_normalise he]
  exact ⟨next, fun H h => ⟨small H h, codeLength_normalise_le he (small H h)⟩⟩

end BraidConjugacy
