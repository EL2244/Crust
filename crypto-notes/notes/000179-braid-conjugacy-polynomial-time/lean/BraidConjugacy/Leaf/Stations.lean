import BraidConjugacy.Leaf.Walk
import BraidConjugacy.Algorithms.Returns
import BraidConjugacy.Algorithms.Clock

/-!
# Computing the walk

We cannot test whether two basins are adjacent, since that is a statement about limits. But a loop in the next basin is
on a short list of returns, and among the listed loops that lie above the current one and move the other way, the least
is in that basin too. Starting from the loop around the first peg, this computes a walk in polynomial time.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n : ℕ} {g : Word} {c : LoopCode} {x : F}

/-- A code for the image of a loop under `k` iterations. -/
def iterateCode (g : Word) (k : ℕ) (c : LoopCode) : LoopCode := (powWord g k ++ c.1, c.2)

@[simp] theorem loop_iterateCode (g : Word) (k : ℕ) (c : LoopCode) :
    loop (iterateCode g k c) = braid g ^ (k : ℤ) • loop c := by
  simp [iterateCode, loop, mul_smul]

theorem IsLoop.iterateCode (hc : IsLoop n (loop c)) (hg : OnStrands 0 n g) (k : ℕ) :
    IsLoop n (loop (iterateCode g k c)) :=
  loop_iterateCode g k c ▸ hc.smul (zpow_mem hg.mem _)

/-- Whether `g` moves the loop down. -/
def falls (n : ℕ) (g : Word) (c : LoopCode) : Bool := loopLT n (iterateCode g 1 c) c

theorem falls_iff (hg : OnStrands 0 n g) (hc : IsLoop n (loop c)) : falls n g c ↔ braid g • loop c < loop c := by
  simp [falls, loopLT_iff (hc.iterateCode hg 1) hc]

/-- The loops near an iterate of `c` that lie above `c` and move down. -/
def beyond (n : ℕ) (g : Word) (c : LoopCode) : List LoopCode :=
  ((c :: listReturns n (iterateCode g (iterations n) c) c).flatMap
    (listReturns n (iterateCode g (iterations n) c))).filter fun d => loopLT n c d && falls n g d

theorem mem_beyond (hg : OnStrands 0 n g) (hc : IsLoop n (loop c)) : (∃ d ∈ beyond n g c, loop d = x) ↔
    x ∈ nearby (braid g ^ (iterations n : ℤ) • loop c) (loop c) ∧ loop c < x ∧ braid g • x < x := by
  have hr := hc.iterateCode hg (iterations n)
  rw [← loop_iterateCode, beyond]
  generalize iterateCode g (iterations n) c = r at hr
  have first {d : LoopCode} (h : d ∈ listReturns n r c) := (mem_listReturns hr hc).1 ⟨d, h, rfl⟩
  have near {x : F} : (∃ d ∈ (c :: listReturns n r c).flatMap (listReturns n r), loop d = x) ↔
      x ∈ nearby (loop r) (loop c) := by
    simp only [List.flatMap_cons, List.mem_append, List.mem_flatMap]
    constructor
    · rintro ⟨d, h | ⟨e, he, h⟩, rfl⟩
      exacts [.inl (first h),
        .inr ⟨_, first he, (mem_listReturns hr (isLoop_of_return hr hc (first he))).1 ⟨d, h, rfl⟩⟩]
    · rintro (h | ⟨u, hu, h⟩)
      · exact ((mem_listReturns hr hc).2 h).imp fun _ h => ⟨.inl h.1, h.2⟩
      · obtain ⟨e, he, rfl⟩ := (mem_listReturns hr hc).2 hu
        exact ((mem_listReturns hr (isLoop_of_return hr hc hu)).2 h).imp fun _ h => ⟨.inr ⟨e, he, h.1⟩, h.2⟩
  have test {d : LoopCode} (h : loop d ∈ nearby (loop r) (loop c)) :
      (loopLT n c d && falls n g d) ↔ loop c < loop d ∧ braid g • loop d < loop d := by
    rw [Bool.and_eq_true, loopLT_iff hc (isLoop_of_nearby hr hc h), falls_iff hg (isLoop_of_nearby hr hc h)]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨d, ⟨mem, h⟩, rfl⟩
    exact ⟨near.1 ⟨d, mem, rfl⟩, (test (near.1 ⟨d, mem, rfl⟩)).1 h⟩
  · rintro ⟨mem, h⟩
    obtain ⟨d, hd, rfl⟩ := near.2 mem
    exact ⟨d, ⟨hd, (test mem).2 h⟩, rfl⟩

/-- The least of these loops, or `c` if there is none. -/
def justBeyond (n : ℕ) (g : Word) (c : LoopCode) : LoopCode :=
  ((beyond n g c).find? fun d => (beyond n g c).all fun e => !loopLT n e d).getD c

theorem justBeyond_spec (hg : OnStrands 0 n g) (hc : IsLoop n (loop c)) : beyond n g c = [] ∧ justBeyond n g c = c ∨
    justBeyond n g c ∈ beyond n g c ∧ ∀ e ∈ beyond n g c, loop (justBeyond n g c) ≤ loop e := by
  have isLoop {d : LoopCode} (h : d ∈ beyond n g c) :=
    isLoop_of_nearby (hc.smul (zpow_mem hg.mem _)) hc ((mem_beyond hg hc).1 ⟨d, h, rfl⟩).1
  have test {d : LoopCode} (h : d ∈ beyond n g c) :
      ((beyond n g c).all fun e => !loopLT n e d) ↔ ∀ e ∈ beyond n g c, loop d ≤ loop e :=
    List.all_eq_true.trans <| forall₂_congr fun e he => by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, loopLT_iff (isLoop he) (isLoop h), not_lt]
  unfold justBeyond
  generalize found : List.find? _ _ = o
  cases o with
  | some d =>
    have mem := List.mem_of_find?_eq_some found
    exact .inr ⟨mem, (test mem).1 (by simpa only using List.find?_some found)⟩
  | none =>
    refine .inl ⟨List.eq_nil_iff_forall_not_mem.2 fun d hd => ?_, rfl⟩
    obtain ⟨d, hd, least⟩ := Set.exists_min_image {d | d ∈ beyond n g c} loop (List.finite_toSet _) ⟨d, hd⟩
    exact List.find?_eq_none.1 found d hd ((test hd).2 least)

/-- One step of the walk: over the attracting leaf if the loop moves up, and over the repelling leaf if it moves
down. -/
def nextBasin (n : ℕ) (g : Word) (c : LoopCode) : LoopCode :=
  normalise n (justBeyond n (if falls n g c then invRev g else g) c)

/-- The new loop is not much larger than the old one, and it is a step whenever there is one. -/
theorem nextBasin_spec (hg : OnStrands 0 n g) (hc : Essential n (loop c)) : ∃ d, nextBasin n g c = normalise n d ∧
    Essential n (loop d) ∧ (∀ H, Small H (loop c) → Small (H + stepGrowth n g.length) (loop d)) ∧
      ∀ b, Steps n (braid g) (loop c) b → Steps n (braid g) (loop c) (loop d) := by
  have key {h : Word} (hh : OnStrands 0 n h) (short : Short g.length (braid h)) :
      Essential n (loop (justBeyond n h c)) ∧
      (∀ H, Small H (loop c) → Small (H + stepGrowth n g.length) (loop (justBeyond n h c))) ∧
      ∀ b, StepsUp n (braid h) (loop c) b → StepsUp n (braid h) (loop c) (loop (justBeyond n h c)) := by
    have listed {b : F} (s : StepsUp n (braid h) (loop c) b) :=
      (mem_beyond hh hc.toIsLoop).2 ⟨s.near, s.adjacent.above.lt mem_basin_self, s.adjacent.smul_lt⟩
    obtain ⟨none, e⟩ | ⟨mem, least⟩ := justBeyond_spec hh hc.toIsLoop
    · rw [e]
      exact ⟨hc, fun _ h => h.mono (by omega), fun b s => by simpa [none] using listed s⟩
    obtain ⟨near, lt, down⟩ := (mem_beyond hh hc.toIsLoop).1 ⟨_, mem, rfl⟩
    have isLoop := isLoop_of_nearby (hc.smul (zpow_mem hh.mem _)).toIsLoop hc.toIsLoop near
    refine ⟨isLoop.essential_of_moved hh.mem down.ne,
      fun _ small => small_of_nearby_iterate hh.mem short hc.toIsLoop small near, fun b s => ⟨s.up, near, ?_⟩⟩
    -- The least listed loop is above the basin of `c` and not above `b`, so it lies in the basin of `b`.
    obtain ⟨e, he, rfl⟩ := listed s
    exact s.adjacent.of_mem_basin mem_basin_self (s.adjacent.mem_basin
      ((mem_basin_or_above mem_basin_self lt.le).resolve_left fun h => down.not_gt (lt_smul_of_mem_basin s.up h))
      (least e he))
  refine ⟨_, rfl, ?_⟩
  split_ifs with down <;> rw [falls_iff hg hc.toIsLoop] at down
  · have := key (onStrands_invRev.2 hg) (by simpa using (short_braid g).inv)
    rw [braid_invRev] at this
    exact ⟨this.1, this.2.1, fun b s => .inr (this.2.2 b (s.resolve_left (·.up.not_gt down)))⟩
  · have := key hg (short_braid g)
    exact ⟨this.1, this.2.1, fun b s => .inl (this.2.2 b (s.resolve_right fun s =>
      down (by simpa only [smul_inv_smul] using (act_lt_act (braid g)).2 s.up)))⟩

/-- The loop that the walk reaches after `k` steps. -/
def walk (n : ℕ) (g : Word) (k : ℕ) : LoopCode := (nextBasin n g)^[k] (normalise n ([], [(0, true)]))

theorem walk_spec (hn : 2 ≤ n) (hg : OnStrands 0 n g) (k : ℕ) :
    ∃ d, walk n g k = normalise n d ∧ Essential n (loop d) ∧ Small (1 + k * stepGrowth n g.length) (loop d) := by
  induction k with
  | zero =>
    exact ⟨([], [(0, true)]), rfl, (essential_first hn).smul (one_mem _), by simpa using small_loop ([], [(0, true)])⟩
  | succ k ih =>
    obtain ⟨c, e, hc, small⟩ := ih
    rw [← loop_normalise hc.toIsLoop, ← e] at small
    obtain ⟨d, e', hd, grows, -⟩ := nextBasin_spec (c := walk n g k) hg (by rwa [e, loop_normalise hc.toIsLoop])
    exact ⟨d, (Function.iterate_succ_apply' ..).trans e', hd, by rw [Nat.succ_mul, ← add_assoc]; exact grows _ small⟩

theorem essential_walk (hn : 2 ≤ n) (hg : OnStrands 0 n g) (k : ℕ) : Essential n (loop (walk n g k)) := by
  obtain ⟨d, e, hd, -⟩ := walk_spec hn hg k
  rwa [e, loop_normalise hd.toIsLoop]

@[polytime] theorem polyTime_beyond : PolyTime fun p : ℕ × Word × LoopCode => beyond p.1 p.2.1 p.2.2 := by polytime

@[polytime] theorem polyTime_justBeyond : PolyTime fun p : ℕ × Word × LoopCode => justBeyond p.1 p.2.1 p.2.2 := by
  polytime

/-- The loops of the walk are small, so their normalised codes stay short. -/
theorem polyTimeOn_walk :
    PolyTimeOn (fun p : ℕ × Word × ℕ => 2 ≤ p.1 ∧ OnStrands 0 p.1 p.2.1) fun p => walk p.1 p.2.1 p.2.2 := by
  obtain ⟨e, short⟩ := codeLength_normalise
  refine polyTimeOn_iterate (step := fun p : ℕ × Word × ℕ => nextBasin p.1 p.2.1)
    (bound := fun p => poly e (p.1 + (1 + p.2.2 * stepGrowth p.1 p.2.1.length)))
    (by polytime) (by polytime) (by polytime) (by polytime) fun p hp i hi => ?_
  obtain ⟨d, e, hd, small⟩ := walk_spec hp.1 hp.2 i
  rw [← walk, e]
  exact short _ _ _ hd.toIsLoop (small.mono (by gcongr))

/-- The loops of the walk. -/
def stations (n : ℕ) (g : Word) : List LoopCode := (List.range (iterations n + 1)).map fun k =>
  clocked (fun p : ℕ × Word × ℕ => 2 ≤ p.1 ∧ OnStrands 0 p.1 p.2.1) (fun p => walk p.1 p.2.1 p.2.2) (n, g, k)

theorem mem_stations (hn : 2 ≤ n) (hg : OnStrands 0 n g) : c ∈ stations n g ↔ ∃ k ≤ iterations n, walk n g k = c := by
  simp only [stations, fun k => polyTimeOn_walk.clocked_eq (a := (n, g, k)) ⟨hn, hg⟩, List.mem_map, List.mem_range,
    Nat.lt_succ_iff]

@[polytime] theorem polyTime_stations : PolyTime fun p : ℕ × Word => stations p.1 p.2 := by
  have := polyTime_clocked (fun p : ℕ × Word × ℕ => 2 ≤ p.1 ∧ OnStrands 0 p.1 p.2.1) fun p => walk p.1 p.2.1 p.2.2
  polytime

end BraidConjugacy
