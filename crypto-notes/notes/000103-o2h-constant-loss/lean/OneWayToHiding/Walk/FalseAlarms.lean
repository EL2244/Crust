import OneWayToHiding.Walk.Detecting

/-! # The flag is raised only by crucial queries

We compare the walk with the one that has no mirrors and answers every query, as in Step 3 of the proof of Theorem 15.5.
The file ends with checks on the definition of the walk. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : BlockSetting ι) (n : ℕ)

namespace Walk
variable [NeZero n]

/-- The walk that answers every query. It does not depend on which queries are crucial. -/
def unwatched (t : ℕ) : History ι n := (problem s n).orbit (pass s n s.O) t

theorem unwatched_eq_orbit (t : ℕ) : unwatched s n t = orbit s n (pass s n s.O) t := by
  rw [unwatched, orbit, LinearMap.ext (reflect_pass s n · (isOracle s))]

theorem flagPart_unwatched (t : ℕ) : flagPart 0 1 (orbit s n (pass s n s.O) t) = 0 := by
  induction t with
  | zero => by_entries i f <;> simp [orbit_zero]
  | succ t ih => rw [orbit_succ, flagPart_step s n 0 1 (flagPart_pass s n 0 1), ih, map_zero, map_zero]

/-- The hybrid argument: two walks part only by the amplitudes that reach their mirrors. -/
theorem norm_orbit_sub_le {M M' : Module.End ℝ (History ι n)} (hM : IsMirror s n M) (hM' : IsMirror s n M') (t : ℕ) :
    ‖orbit s n M t - orbit s n M' t‖ ≤ 2 * ∑ j ∈ range t, ‖crucialPart s n (orbit s n M' j)‖ := by
  induction t with
  | zero => simp [orbit_zero]
  | succ t ih =>
    have step : orbit s n M (t + 1) - orbit s n M' (t + 1) = advance s n (reflect s n M (orbit s n M t - orbit s n M' t) +
        (M (crucialPart s n (orbit s n M' t)) - M' (crucialPart s n (orbit s n M' t)))) := by
      rw [← reflect_sub_reflect, map_sub (reflect s n M), sub_add_sub_cancel, map_sub, orbit_succ, orbit_succ]
    grw [step, (isReflection_advance s n).norm_eq, norm_add_le, hM.isReflection_reflect.norm_eq, ih, norm_sub_le,
      hM.toIsReflection.norm_eq, hM'.toIsReflection.norm_eq, sum_range_succ]
    linarith

theorem flagProb_le (t : ℕ) : s.flagProb n t ≤ 4 * t * ∑ j ∈ range t, ‖crucialPart s n (unwatched s n j)‖ ^ 2 := by
  have := (norm_flagPart_le n _).trans (norm_orbit_sub_le s n (isMirror_flipFlag s n) (isMirror_pass s n (isOracle s)) t)
  rw [map_sub, flagPart_unwatched, sub_zero] at this
  grw [flagProb_eq, this, mul_pow, sq_sum_le_card_mul_sum_sq, card_range]
  simp only [unwatched_eq_orbit]
  linarith

end Walk

/-! ## Checks on the definition -/

namespace BlockSetting
open Walk

/-- The flag is never raised if no query is crucial. -/
theorem flagProb_eq_zero [NeZero n] (h : ∀ i z, ¬s.crucial i z) (t : ℕ) : s.flagProb n t = 0 := by
  have quiet (Ψ) : crucialPart s n Ψ = 0 := by by_entries i f <;> simp [crucialAt, proj, h]
  exact le_antisymm (by simpa [quiet] using flagProb_le s n t) (flagProb_nonneg s n t)

/-- The probabilities of either walk add up to one. -/
theorem walk_total [NeZero n] {mirror : Op (Bool × Bool)} (h : mirror = flagMirror ∨ ∃ u, mirror = lingeringMirror u) (t : ℕ) :
    ∑ i ∈ range n, ∑ x, (normSq (s.walk n mirror t (.startOf i) x) + normSq (s.walk n mirror t (.endOf i) x)) = 1 := by
  obtain ⟨M, hM, acts⟩ : ∃ M, IsMirror s n M ∧ ∀ (Ψ : History ι n) c, onQubits mirror (Ψ c) = M Ψ c := by
    rcases h with rfl | ⟨u, rfl⟩
    exacts [⟨_, isMirror_flipFlag s n, onQubits_flagMirror⟩, ⟨_, isMirror_turn s n u, onQubits_reflection u⟩]
  rw [← one_pow (M := ℝ) 2, ← hM.norm_orbit t, History.norm_sq]
  refine sum_congr rfl fun i hi => ?_
  rw [walk_eq_orbit s n acts hM.commute t (.startOf i) (mem_range.1 hi),
    walk_eq_orbit s n acts hM.commute t (.endOf i) (mem_range.1 hi), sum_add_distrib]

/-- The walk never answers a crucial query: it is the same for any two oracles that agree on the other queries. -/
theorem walk_congr (s' : BlockSetting ι) (start : s'.start = s.start) (block : s'.block = s.block)
    (accepting : s'.accepting = s.accepting) (crucial : s'.crucial = s.crucial)
    (agree : ∀ i, s'.O i * (1 - proj (s.crucial i)) = s.O i * (1 - proj (s.crucial i))) (mirror : Op (Bool × Bool)) (t : ℕ) :
    s'.walk n mirror t = s.walk n mirror t := by
  have hO : IsOracle s s'.O := ⟨(isOracle s').unitary, crucial ▸ (isOracle s').commute, agree⟩
  have same {i} {U U' : Op ι} (h : (1 - proj (s.crucial i)) * U' = (1 - proj (s.crucial i)) * U) :
      s'.atQuery mirror i U' = s.atQuery mirror i U := by
    funext here across ⟨z, f⟩; cases z <;> simp [atQuery, crucial, h]
  have forwards (i) := same (i := i) (U := s.O i) (U' := s'.O i) (by
    simpa only [mul_sub, sub_mul, mul_one, one_mul, hO.commute, (isOracle s).commute] using agree i)
  have backwards (i) := same (i := i) (U := (s.O i)ᴴ) (U' := (s'.O i)ᴴ) (by simpa using congrArg conjTranspose (agree i))
  have partOne (Ψ) : s'.crossQueries n mirror Ψ = s.crossQueries n mirror Ψ := by
    funext c; rcases c with (_ | i) | i <;> simp only [crossQueries, forwards, backwards, accepting]
  induction t with
  | zero => simp only [walk, start]
  | succ t ih => rw [walk, walk, ih, partOne]; unfold crossBlocks; rw [block]

/-- An attacker whose first query is crucial, and whose answer is the oracle's. -/
def oneQuery : BlockSetting Bool where
  start := ket false
  block _ := 1
  accepting z := z = true
  crucial i _ := i = 0
  O₀ _ := 1
  O₁ i := if i = 0 then basisMap not else 1
  O _ := 1
  start_isState := isState_ket _
  block_isUnitary _ := isUnitary_one
  isQuery i := by
    have flip : IsUnitary (basisMap not) := isIsometry_basisMap fun _ _ => Bool.not_inj
    by_cases h : i = 0 <;> simp [h, proj, flip, isUnitary_one]
  agree i := by by_cases h : i = 0 <;> simp [h, proj]

/-- Her advantage is 1. -/
theorem gap_oneQuery : oneQuery.gap (n + 2) = 1 := by
  have unmarked (m : ℕ) : evolve (fun _ => (1 : Op Bool)) m = 1 := by induction m <;> simp [evolve, *]
  have marked (m : ℕ) : evolve (fun i => if i = 0 then basisMap not else (1 : Op Bool)) (m + 1) = basisMap not := by
    induction m <;> simp_all [evolve]
  simp only [gap, accepts, oneQuery, mul_one, Nat.add_one_sub_one, unmarked, marked, one_mulVec, basisMap_mulVec_ket,
    outcomeProb_ket]
  simp

end BlockSetting
end OneWayToHiding
