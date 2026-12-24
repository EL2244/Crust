import BraidConjugacy.Algorithms.FirstReturn
import BraidConjugacy.Counting.FewReturns

/-!
# Listing the closest returns

Find the first crossing of `r` with the transversal `s`, shorten the transversal to end there, and repeat. This lists
the closest returns in order, like the convergents of a continued fraction. It can miss the very last one, which is the
first crossing of `s` with `r`. The list stands in for the paper's curves from towers (Section 13.2).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup Complexity

variable {n : ℕ} {r s : LoopCode} {u v w : F}

/-- The same loop, run through backwards. -/
def LoopCode.inv (c : LoopCode) : LoopCode := (c.1, invRev c.2)

@[simp] theorem loop_inv (c : LoopCode) : loop c.inv = (loop c)⁻¹ := smul_inv' _ (mk c.2)

/-- The transversal `s`, cut short at its first crossing with `r`. -/
def trim (n : ℕ) (r s : LoopCode) : LoopCode := (firstReturn n r s).elim s fun u => normalise n u.inv

/-- Cutting the transversal short only loses crossings, so its code stays short. -/
theorem iterate_trim (hr : IsLoop n (loop r)) (hs : IsLoop n (loop s)) (i : ℕ) : IsLoop n (loop ((trim n r)^[i] s)) ∧
    crossings (loop r) (loop ((trim n r)^[i] s)) ⊆ crossings (loop r) (loop s) ∧
    codeLength ((trim n r)^[i] s) ≤ codeLength s + codeBound n (r.size + s.size + n + 1 + n) := by
  induction i with
  | zero => exact ⟨hs, fun _ h => h, Nat.le_add_right ..⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (trim n r)^[i] s = t at ih
    rcases found : firstReturn n r t with _ | u <;> rw [trim, found]
    · exact ih
    obtain ⟨cross, simple⟩ := (isFirst_of_firstReturn found hr ih.1).mem_returns hr.simple ih.1.simple
    have cross := ih.2.1 cross
    have hu : IsLoop n (loop u) := ⟨mem_Fr_of_mem_crossings hr.mem hs.mem cross, ne_one_of_mem_crossings cross, simple⟩
    have hu' : IsLoop n (loop u.inv) := loop_inv u ▸ hu.inv
    have small := Small.of_mem_crossings (H := r.size + s.size) ((small_loop r).mono (Nat.le_add_right ..))
      ((small_loop s).mono (Nat.le_add_left ..)) cross hu.abs_wind_le
    rw [Option.elim_some, loop_normalise hu', loop_inv]
    exact ⟨hu.inv, crossings_inv_subset hr.simple cross,
      (codeLength_normalise_le hu' (loop_inv u ▸ small.inv hu.abs_wind_le)).trans (Nat.le_add_left ..)⟩

theorem polyTimeOn_trim :
    PolyTimeOn (fun p : ℕ × LoopCode × LoopCode × ℕ => IsLoop p.1 (loop p.2.1) ∧ IsLoop p.1 (loop p.2.2.1))
      fun p => (trim p.1 p.2.1)^[p.2.2.2] p.2.2.1 :=
  polyTimeOn_iterate (step := fun p : ℕ × LoopCode × LoopCode × ℕ => trim p.1 p.2.1)
    (bound := fun p => codeLength p.2.2.1 + codeBound p.1 (p.2.1.size + p.2.2.1.size + p.1 + 1 + p.1))
    (by polytime) (by polytime) (by polytime) (by polytime) fun _ h i _ => (iterate_trim h.1 h.2 i).2.2

/-- The transversal after it has been cut short `i` times. -/
def trimmed (n : ℕ) (r s : LoopCode) (i : ℕ) : LoopCode :=
  clocked (fun p : ℕ × LoopCode × LoopCode × ℕ => IsLoop p.1 (loop p.2.1) ∧ IsLoop p.1 (loop p.2.2.1))
    (fun p => (trim p.1 p.2.1)^[p.2.2.2] p.2.2.1) (n, r, s, i)

@[polytime] theorem polyTime_trimmed :
    PolyTime fun p : ℕ × LoopCode × LoopCode × ℕ => trimmed p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  polyTime_clocked ..

/-- Codes for all the closest returns of `r` to `s`. -/
def listReturns (n : ℕ) (r s : LoopCode) : List LoopCode :=
  (List.range ((n + (r.size + s.size) + 2) ^ card_returns_le.choose)).filterMap
    (fun i => firstReturn n r (trimmed n r s i)) ++ (firstReturn n s r).toList.map LoopCode.inv

@[polytime] theorem polyTime_listReturns :
    PolyTime fun p : ℕ × LoopCode × LoopCode => listReturns p.1 p.2.1 p.2.2 := by polytime

/-- Trimming reaches every return `v` that is followed by a closer one, `w`. -/
theorem exists_trim (hr : IsLoop n (loop r)) (N : ℕ) (hs : IsLoop n (loop s))
    (few : (returns (loop r) (loop s)).ncard ≤ N) (hv : v ∈ returns (loop r) (loop s))
    (hw : w ∈ returns (loop r) (loop s)) (closer : Before (loop r) w⁻¹ v⁻¹) (ne : w ≠ v) :
    ∃ i < N, ∃ c, firstReturn n r ((trim n r)^[i] s) = some c ∧ loop c = v := by
  induction N generalizing s with
  | zero => exact (((Set.ncard_pos (finite_returns ..)).2 ⟨v, hv⟩).not_ge few).elim
  | succ N ih =>
    obtain ⟨u, first⟩ := exists_isFirst hs.simple hv.1
    obtain ⟨c, found, rfl⟩ := first.firstReturn_eq hr hs
    by_cases same : loop c = v
    · exact ⟨0, N.succ_pos, c, found, same⟩
    -- Both `v` and `w` come after the first crossing, so both are returns to the shorter transversal, which has fewer.
    have other : w ≠ loop c := fun eq => ne <| inv_inj.1 <| Before.antisymm (inv_mem_crossings.2 hw.1) closer
      (eq ▸ Before.inv hr.simple hs.simple first.mem hv (first.encloses v hv.1))
    have both : v ∈ returns (loop r) (loop c)⁻¹ ∧ w ∈ returns (loop r) (loop c)⁻¹ := by
      rcases (first.cases hr.simple hs.simple hv).resolve_left (Ne.symm same) with a | a <;>
        rcases (first.cases hr.simple hs.simple hw).resolve_left other with b | b
      exacts [⟨a, b⟩, (b.1.inv_right _ a.1).elim, (a.1.inv_right _ b.1).elim, (ne (b.2.trans a.2.symm)).elim]
    have mem := first.mem_returns hr.simple hs.simple
    have hc : IsLoop n (loop c) := ⟨mem_Fr_of_mem_crossings hr.mem hs.mem mem.1, ne_one_of_mem_crossings mem.1, mem.2⟩
    have next : loop (trim n r s) = (loop c)⁻¹ := by
      rw [trim, found, Option.elim_some, loop_normalise (loop_inv c ▸ hc.inv), loop_inv]
    have fewer : (returns (loop r) (loop c)⁻¹).ncard < (returns (loop r) (loop s)).ncard := Set.ncard_lt_ncard
      ⟨fun _ h => ⟨crossings_inv_subset hr.simple mem.1 h.1, h.2⟩, fun h => notMem_crossings_inv (h mem).1⟩
      (finite_returns ..)
    rw [← next] at both fewer
    obtain ⟨i, lt, h⟩ := ih (s := trim n r s) (next ▸ hc.inv) (by omega) both.1 both.2
    exact ⟨i + 1, Nat.succ_lt_succ lt, h⟩

/-- **The list consists of exactly the closest returns.** -/
theorem mem_listReturns (hr : IsLoop n (loop r)) (hs : IsLoop n (loop s)) :
    (∃ c ∈ listReturns n r s, loop c = u) ↔ u ∈ returns (loop r) (loop s) := by
  have unclocked (i : ℕ) : trimmed n r s i = (trim n r)^[i] s := polyTimeOn_trim.clocked_eq (a := (n, r, s, i)) ⟨hr, hs⟩
  simp only [listReturns, unclocked, List.mem_append, List.mem_filterMap, List.mem_range, List.mem_map,
    Option.mem_toList]
  constructor
  · rintro ⟨c, ⟨i, -, found⟩ | ⟨c, found, rfl⟩, rfl⟩
    · obtain ⟨ht, sub, -⟩ := iterate_trim hr hs i
      exact ((isFirst_of_firstReturn found hr ht).mem_returns hr.simple ht.simple).imp_left fun h => sub h
    · exact loop_inv c ▸ inv_mem_returns ((isFirst_of_firstReturn found hs hr).mem_returns hs.simple hr.simple)
  · intro hu
    obtain ⟨z, first⟩ := exists_isFirst hr.simple (inv_mem_crossings.2 hu.1)
    by_cases last : z⁻¹ = u
    · obtain ⟨c, found, rfl⟩ := first.firstReturn_eq hs hr
      exact ⟨_, .inr ⟨c, found, rfl⟩, (loop_inv c).trans last⟩
    have few := card_returns_le.choose_spec n (r.size + s.size) _ _ hr hs ((small_loop r).mono (Nat.le_add_right ..))
      ((small_loop s).mono (Nat.le_add_left ..)) (finite_returns (loop r) (loop s)).toFinset
      fun _ => (Set.Finite.mem_toFinset _).1
    obtain ⟨i, lt, c, found, eq⟩ := exists_trim hr _ hs ((Set.ncard_eq_toFinset_card _ _).trans_le few) hu
      (inv_mem_returns (first.mem_returns hs.simple hr.simple))
      (by rw [inv_inv]; exact first.encloses _ (inv_mem_crossings.2 hu.1)) last
    exact ⟨c, .inl ⟨i, lt, found⟩, eq⟩

end BraidConjugacy
