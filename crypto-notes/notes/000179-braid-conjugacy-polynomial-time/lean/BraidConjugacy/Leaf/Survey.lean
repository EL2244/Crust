import BraidConjugacy.Leaf.Core
import BraidConjugacy.Leaf.Stations

/-!
# From a braid to a list of loops

The algorithm starts at the loop around the first peg and walks once around the circle. In each basin it iterates the
braid and lists the closest returns. If the braid fixes an essential loop, the list contains one. Otherwise it contains
a return of every attracting leaf, up to powers of the braid and full twists. So for conjugate braids, some conjugator
takes a member of one list to a member of the other, as in the paper's Lemma 13.4.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n : ℕ} {g g' : Word} {c : LoopCode} {a u x : F} {φ : Braid}

/-- **The list of a braid:** the essential loops among those of the walk and the returns of their iterates. A simple
loop is essential when the full twist moves it. -/
def survey (n : ℕ) (g : Word) : List LoopCode :=
  (stations n g ++ (stations n g).flatMap fun c => (stations n g).flatMap fun d =>
    (List.range (iterations n + 1)).flatMap fun k => listReturns n (iterateCode g k c) d).filter
      (falls n (fullTwistWord n))

@[polytime] theorem polyTime_survey : PolyTime fun p : ℕ × Word => survey p.1 p.2 := by polytime

theorem mem_survey (hn : 2 ≤ n) (hg : OnStrands 0 n g) : (∃ c ∈ survey n g, loop c = x) ↔ Essential n x ∧
    ∃ i ≤ iterations n, loop (walk n g i) = x ∨ ∃ j ≤ iterations n, ∃ k ≤ iterations n,
      x ∈ returns (braid g ^ (k : ℤ) • loop (walk n g i)) (loop (walk n g j)) := by
  have isLoop (i : ℕ) := (essential_walk hn hg i).toIsLoop
  have test {c : LoopCode} (hc : IsLoop n (loop c)) : falls n (fullTwistWord n) c ↔ Essential n (loop c) := by
    rw [falls_iff (onStrands_fullTwistWord n) hc]
    exact ⟨fun h => hc.essential_of_moved (fullTwist_mem n) h.ne,
      fun h => ((act_lt_act (fullTwist n)).2 h.lt_turn).trans_eq (smul_inv_smul ..)⟩
  simp only [survey, List.mem_filter, List.mem_append, List.mem_flatMap, mem_stations hn hg, List.mem_range,
    Nat.lt_succ_iff, ← loop_iterateCode]
  constructor
  · rintro ⟨c, ⟨⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, k, hk, mem⟩, passes⟩, rfl⟩
    · exact ⟨essential_walk hn hg i, i, hi, .inl rfl⟩
    · have := (mem_listReturns ((isLoop i).iterateCode hg k) (isLoop j)).1 ⟨c, mem, rfl⟩
      exact ⟨(test (isLoop_of_return ((isLoop i).iterateCode hg k) (isLoop j) this)).1 passes, i, hi,
        .inr ⟨j, hj, k, hk, this⟩⟩
  · rintro ⟨hx, i, hi, rfl | ⟨j, hj, k, hk, mem⟩⟩
    · exact ⟨_, ⟨.inl ⟨i, hi, rfl⟩, (test hx.toIsLoop).2 hx⟩, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := (mem_listReturns ((isLoop i).iterateCode hg k) (isLoop j)).2 mem
      exact ⟨c, ⟨.inr ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, k, hk, hc⟩, (test hx.toIsLoop).2 hx⟩, rfl⟩

theorem essential_of_mem_survey (hn : 2 ≤ n) (hg : OnStrands 0 n g) (hc : c ∈ survey n g) : Essential n (loop c) :=
  ((mem_survey hn hg).1 ⟨c, hc, rfl⟩).1

/-- If the list has no fixed loop, then the walk has visited every basin, up to turns. -/
theorem walk_covers (hn : 2 ≤ n) (hg : OnStrands 0 n g) (steady : Steady n (braid g))
    (none : ∀ c ∈ survey n g, braid g • loop c ≠ loop c) (hx : Essential n x) :
    ∃ j : ℤ, ∃ i ≤ iterations n, turn n ^ j • x ∈ basin (braid g) (loop (walk n g i)) := by
  have ess := essential_walk hn hg
  have moved {x : F} h : braid g • x ≠ x := let ⟨c, hc, e⟩ := (mem_survey (x := x) hn hg).2 h; e ▸ none c hc
  have isWalk : IsWalk n (braid g) fun k => loop (walk n g k) := by
    refine ⟨hg.mem, ess 0, fun i hi => ?_⟩
    obtain fixed | ⟨k, hk, u, hu, fixed⟩ | ⟨b, step⟩ := exists_steps hg.mem (ess i)
    · exact absurd fixed (moved ⟨ess i, i, hi.le, .inl rfl⟩)
    · exact absurd fixed (moved ⟨steady.essential_of_return (ess i) hu, i, hi.le, .inr ⟨i, hi.le, k, hk, hu⟩⟩)
    · obtain ⟨d, e, hd, -, steps⟩ := nextBasin_spec hg (ess i)
      rw [show walk n g (i + 1) = normalise n d from (Function.iterate_succ_apply' ..).trans e,
        loop_normalise hd.toIsLoop]
      exact steps b step
  obtain ⟨j, j₀, j₁⟩ := exists_turns_between (ess 0) hx
  refine ⟨j, isWalk.goes_around.resolve_left (fun ⟨i, hi, j, hj, u, hu, eu, fixed⟩ => ?_) _ j₀ j₁⟩
  exact moved ⟨eu, i, hi, .inr ⟨j, hj, 0, Nat.zero_le _, by simpa using hu⟩⟩ fixed

/-! ## Finding a fixed loop -/

/-- An essential loop that `g` fixes, if there is one. -/
def fixedLoop (n : ℕ) (g : Word) : Option LoopCode := (survey n g).find? fun c => loopEq n (iterateCode g 1 c) c

@[polytime] theorem polyTime_fixedLoop : PolyTime fun p : ℕ × Word => fixedLoop p.1 p.2 := by polytime

theorem fixedLoop_eq_some (hn : 2 ≤ n) (hg : OnStrands 0 n g) (h : fixedLoop n g = some c) :
    Essential n (loop c) ∧ braid g • loop c = loop c := by
  have hc := essential_of_mem_survey hn hg (List.mem_of_find?_eq_some h)
  exact ⟨hc, by simpa [loopEq_iff (hc.iterateCode hg 1) hc.toIsLoop] using List.find?_some h⟩

/-- **If the search finds no fixed essential loop, then there is none.** -/
theorem fixedLoop_eq_none (hn : 2 ≤ n) (hg : OnStrands 0 n g) (h : fixedLoop n g = none) (hx : Essential n x) :
    braid g • x ≠ x := fun fixed => by
  have none (c : LoopCode) (hc : c ∈ survey n g) : braid g • loop c ≠ loop c := by
    have ec := essential_of_mem_survey hn hg hc
    simpa [loopEq_iff (ec.iterateCode hg 1) ec.toIsLoop] using List.find?_eq_none.1 h c hc
  obtain ⟨j, i, hi, mem⟩ := walk_covers hn hg (steady_of_fixed hg.mem hx fixed) none hx
  replace fixed : braid g • turn n ^ j • x = turn n ^ j • x := by rw [← turns_smul_comm hg.mem, fixed]
  -- A fixed loop is alone in its basin, so it is a loop of the walk.
  obtain ⟨p, q, hp, hq⟩ := mem_basin_symm mem
  rw [zpow_smul_of_fixed fixed] at hp hq
  obtain ⟨c, hc, e⟩ := (mem_survey hn hg).2 ⟨essential_walk hn hg i, i, hi, .inl rfl⟩
  exact none c hc (by rwa [e, le_antisymm hq hp])

/-! ## The lists of conjugate braids -/

/-- The list contains each return of an attracting leaf, up to iterations and turns. -/
theorem exists_mem_survey (hn : 2 ≤ n) (hg : OnStrands 0 n g) (stretches : Stretches n (braid g)) (ha : Essential n a)
    (up : a < braid g • a) (hu : OnAxis (braid g) a (iterations n - 1) 0 u) :
    ∃ c ∈ survey n g, ∃ t j : ℤ, loop c = braid g ^ t • turn n ^ j • u := by
  obtain ⟨j, i, hi, mem⟩ := walk_covers hn hg stretches.toSteady
    (fun c hc => stretches.moved (essential_of_mem_survey hn hg hc)) ha
  replace hu := hu.conj (turn n ^ j)
  rw [((commute_turn hg.mem).zpow_left j).eq, mul_inv_cancel_right] at hu
  replace up : turn n ^ j • a < braid g • turn n ^ j • a := by rwa [← turns_smul_comm hg.mem, act_lt_act]
  obtain ⟨t, t₀, t₁⟩ := exists_floor up (mem_basin_symm mem)
  have := hu.zpow_smul (t + 1)
  have ret : braid g ^ (t + 1) • turn n ^ j • u ∈
      returns (braid g ^ (iterations n : ℤ) • loop (walk n g i)) (loop (walk n g i)) :=
    ⟨this.mem _ (zpow_smul_mem (mem_basin_symm mem) _) _ (mem_basin_symm mem)
      (by rwa [show t + 1 + (iterations n - 1) = iterations n + t by omega, ← zpow_smul_zpow, act_le_act])
      (by simpa only [add_zero] using t₁.le), this.simple⟩
  obtain ⟨c, hc, e⟩ := (mem_survey hn hg).2
    ⟨stretches.essential_of_return (essential_walk hn hg i) ret, i, hi, .inr ⟨i, hi, _, le_rfl, ret⟩⟩
  exact ⟨c, hc, _, _, e⟩

/-- **Lining up.** After it is corrected by iterations and turns, any conjugator takes a loop of the first list to a
loop of the second. -/
theorem surveys_match (hn : 2 ≤ n) (hg : OnStrands 0 n g) (hg' : OnStrands 0 n g') (stretches : Stretches n (braid g))
    (hφ : φ ∈ Br 0 n) (conj : φ * braid g * φ⁻¹ = braid g') : ∃ c ∈ survey n g, loop c ∈ core n (braid g) ∧
      ∃ c' ∈ survey n g', ∃ t j : ℤ, loop c' = (φ * (braid g ^ t * turn n ^ j)) • loop c := by
  obtain ⟨a, ha, up⟩ : ∃ a, Essential n a ∧ a < braid g • a := by
    obtain ⟨w, walk, -⟩ := stretches.exists_walk (essential_first hn)
    have pos : 0 < iterations n := by rw [iterations_eq]; omega
    rcases walk.steps 0 pos with s | s
    exacts [⟨_, walk.start, s.up⟩, ⟨_, walk.essential 1 pos, by simpa using lt_inv_smul s.adjacent.smul_lt⟩]
  -- A return on an axis of `g` is on the first list, and its image is on the second.
  obtain ⟨u, hu⟩ := stretches.exists_onAxis ha up
  obtain ⟨c, hc, t, j, e⟩ := exists_mem_survey hn hg stretches ha up hu
  obtain ⟨c', hc', t', j', e'⟩ := exists_mem_survey (u := φ • u) hn hg' (conj ▸ stretches.conj hφ) (ha.smul hφ)
    (by simpa [← conj, mul_smul]) (conj ▸ hu.conj φ)
  refine ⟨c, hc, e ▸ zpow_smul_mem_core hg.mem (turns_smul_mem_core hg.mem (stretches.mem_core_of_onAxis ha hu) j) t,
    c', hc', t' - t, j' - j, ?_⟩
  rw [e, e', ← conj, conj_zpow, turns_smul_comm hφ]
  simp only [mul_smul, inv_smul_smul, turns_smul_comm (zpow_mem hg.mem t), zpow_smul_zpow, sub_add_cancel]

end BraidConjugacy
