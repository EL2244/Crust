import WeightedVote.Main
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sanity
import Shared.Complexity.Boolean.Classes
import Shared.Complexity.Machines.StackEquivalence

/-!
# Tests of the definitions

Each of the two hypotheses, on the noise rate and on hardness, can be met. That they can be met together is the LPN
conjecture. The notions of hardness, security and depth also fail where they should.

Three more tests are proved elsewhere: `isWeakPRF_iff` (the library's weak PRF is the paper's), `ExplicitNC1.efficient`
(explicit circuits hide no advice) and `vote_not_full` (a weak PRF need not pass as a full one).
-/

namespace WeightedVote
open Complexity Cryptography Filter

/-- Every constant noise rate below `1/2` is allowed. -/
theorem belowHalf_const {η : ℝ} (nonneg : 0 ≤ η) (half : η < 1 / 2) : BelowHalf 1 fun _ => η := by
  obtain ⟨n, gap⟩ := exists_nat_one_div_lt (sub_pos.2 half)
  filter_upwards [eventually_ge_atTop (n + 1)] with N large
  have := one_div_natCast_le n.succ_pos large
  exact ⟨nonneg, by push_cast at this; rw [pow_one]; linarith⟩

/-- The library gives the attacker any number of samples up to its size, and Definition 3.1 gives it the largest number. -/
theorem decisionLPN_iff {L : Level} {η : ℕ → ℝ} :
    DecisionLPN L η ↔ L fun N S ε => (lpn N S (η N)).DecisionHard S ε :=
  iff_of_eq (congrArg L (funext₃ fun N S _ => propext ⟨fun h => h S le_rfl, fun h _ hm =>
    NoisyEquations.DecisionHard.fewer (χ := bernoulliBit (η N)) h (by simpa)⟩))

/-- The quasi-polynomial level lies between the other two. -/
theorem quasiPolynomially_between {P : ℕ → ℕ → ℝ → Prop} (hP : Monotonic P) :
    (Subexponentially P → QuasiPolynomially P) ∧ (QuasiPolynomially P → Polynomially P) := by
  refine ⟨fun h c => ?_, fun h => Level.polynomially h hP⟩
  obtain ⟨q, h⟩ := (subexponentially_iff hP).1 h
  filter_upwards [h, eventually_exists_log (c * q) 0] with N h ⟨l, _, le, small⟩
  refine h _ (le_trans ?_ small)
  rw [← pow_mul]
  exact Nat.pow_le_pow_left ((log2_mono le).trans_eq Nat.log2_two_pow) _

/-- Extra noise never makes LPN easier, so the theorems assume less as the rate goes up. -/
theorem more_noise {η η' : ℕ → ℝ} (hard : DecisionLPN Polynomially η) (le : ∀ N, η N ≤ η' N ∧ η' N ≤ 1 / 2) :
    DecisionLPN Polynomially η' := hard.more_noise (.of_forall le)

/-- At the noise rate `1/2` the assumption is true. -/
theorem lpn_hard_at_half : DecisionLPN Polynomially fun _ => 1 / 2 := fun _ =>
  .of_forall fun _ _ _ => lpn_half.mono le_rfl (by positivity)

/-- Without noise it is false, by Gaussian elimination. -/
theorem lpn_easy_without_noise : ¬DecisionLPN Polynomially fun _ => 0 := fun hard => by
  obtain ⟨N, hard, large⟩ := ((hard.search (belowHalf_const le_rfl (by norm_num)) 6).and (eventually_ge_atTop 1000)).exists
  have two : 2 ≤ N := by omega
  have solved := lpn_without_noise ((hard (N + 1) (by monomial_bound two)).mono (by monomial_bound large)
    (one_div_natCast_le (S := 4) (by omega) (by monomial_bound two))) N.le_succ
  rw [pow_succ, ← div_div, div_self (by positivity)] at solved
  norm_num at solved

/-- With fewer samples than unknowns LPN is hard outright, so Theorem 3.3 has an unconditional consequence. -/
theorem few_examples (N q s : ℕ) :
    Pseudorandom ((law (vote N 161 4833)).bind (examples q)) s (2 ^ 20 * (2 ^ q / 2 ^ N) + q / 2 ^ 128) :=
  numerical_example N q s _ lpn_few_equations

/-- Levels of constant size do not give a weak PRF, however many there are and however hard LPN is. -/
theorem constant_levels_fail (R : ℕ → ℕ) {T : ℕ} (pos : 0 < T) : ¬IsWeakPRF Polynomially fun N => vote N (R N + 1) T := by
  intro secure
  obtain ⟨c, attack⟩ := small_levels_broken
  obtain ⟨N, secure, two⟩ := ((isWeakPRF_iff.1 secure (2 * (c * T) + 1)).and (eventually_ge_atTop 2)).exists
  obtain ⟨q, few, broken⟩ := attack N (R N) T pos
  have small : (N + 2) ^ (c * T) ≤ N ^ (2 * (c * T) + 1) :=
    (pow_le_pow_mul (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  exact broken ((secure q (few.trans small)).mono small
    (one_div_natCast_le (S := 2) two_pos (two.trans (Nat.le_self_pow (by omega) N))))

/-- Levels of size `O(lg⁴ N)`, as in Corollary 3.6, do not give quasi-polynomial security. -/
theorem polylog_levels_fail (R : ℕ → ℕ) {T : ℕ → ℕ} {C : ℕ} (pos : ∀ N, 0 < T N)
    (small : ∀ N ≥ 2, T N ≤ C * N.log2 ^ 4) : ¬IsWeakPRF QuasiPolynomially fun N => vote N (R N + 1) (T N) := by
  intro secure
  obtain ⟨c, attack⟩ := small_levels_broken
  obtain ⟨N, secure, large⟩ := ((isWeakPRF_iff.1 secure 6).and (eventually_ge_atTop (2 ^ (2 * (c * C) + 2)))).exists
  obtain ⟨q, few, broken⟩ := attack N (R N) (T N) (pos N)
  have four : 4 ≤ N := (Nat.pow_le_pow_right two_pos (Nat.le_add_left 2 _)).trans large
  have log : 2 * (c * C) + 2 ≤ N.log2 := (Nat.le_log2 (by omega)).2 large
  have base : N + 2 ≤ 2 ^ (2 * N.log2) := by
    have := N.lt_log2_self
    have : 2 ^ (N.log2 + 2) ≤ 2 ^ (2 * N.log2) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ] at *
    omega
  have size : (N + 2) ^ (c * T N) ≤ 2 ^ N.log2 ^ 6 := by
    refine (Nat.pow_le_pow_left base _).trans ((pow_mul ..).symm.trans_le (Nat.pow_le_pow_right two_pos ?_))
    calc _ ≤ 2 * N.log2 * (c * (C * N.log2 ^ 4)) := by gcongr; exact small N (by omega)
      _ = 2 * (c * C) * N.log2 ^ 5 := by ring
      _ ≤ N.log2 * N.log2 ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact broken ((secure q (few.trans size)).mono size
    (one_div_natCast_le (S := 2) two_pos (Nat.le_self_pow (Nat.pow_pos (by omega)).ne' 2)))

/-- A function whose key is its whole table is a weak and a full PRF. -/
theorem table_secure {L : Level} [L.IsStandard] :
    IsWeakPRF L (fun N (table : Str N → F2) => table) ∧ IsPRF L fun N (table : Str N → F2) => table := by
  have same (N) : (law fun table : Str N → F2 => table) = unif _ := law_bijective Function.bijective_id
  refine ⟨Level.of_exponential (.of_forall fun N q _ => ?_) (by monotonic),
    Level.of_exponential (.of_forall fun N => ?_) (by monotonic)⟩
  · exact (Indist.of_eq (by rw [same])).mono le_rfl (by positivity)
  · exact (((same N).symm ▸ OracleIndist.refl _ : OracleIndist _ 0 (law fun table => table) (unif _))).mono le_rfl
      (by positivity)

/-- A tree of height 2 combines its four leaves in two rounds. -/
theorem root_two {Y : Type} (op : Y → Y → Y) (y : Str 2 → Y) :
    root op 2 y = op (op (y ![0, 0]) (y ![1, 0])) (op (y ![0, 1]) (y ![1, 1])) := by
  simp only [root]
  congr <;> exact funext (by decide)

/-- The trees owe their security to the weak function: over a constant one they are constant. -/
theorem forest_zero {k : ℕ → ℕ} (N : ℕ) (key : ForestKey k N) (x : Str N) : forest (fun _ _ _ => 0) N key x = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- Explicit circuits are written down by a polynomial-time machine in Mathlib's sense. -/
theorem explicit_iff_tm2 {ι : ℕ → Type} [∀ N, Coded (ι N)] {C : ∀ N, Circuit (ι N) Unit} :
    Explicit C ↔ ∃ name : ∀ N, Fin (C N).size → GateName, (∀ N j, (C N).gate j = (name N j).gate) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encode Complexity.Tree.word fun N : ℕ =>
        enc (fun j => (name N j, List.ofFn fun a => wireName ((C N).arg j a)), wireName ((C N).out ()))) :=
  exists_congr fun _ => and_congr_right' (polyTime_iff_tm2 (β := Complexity.Tree))

/-- The strings on which `f` gives 1. -/
def accepted (f : ∀ N, Str N → F2) : Lang := {x | f x.length (fun i => if x.get i then 1 else 0) = 1}

theorem atLength_accepted (f : ∀ N, Str N → F2) (N : ℕ) (x : Fin N → Bool) :
    atLength (accepted f) N x = decide (f N (fun i => if x i then 1 else 0) = 1) := by
  have (l : List Bool) (h : l = List.ofFn x) : l ∈ accepted f ↔ f N (fun i => if x i then 1 else 0) = 1 := by
    obtain rfl : N = l.length := by simp [h]
    obtain rfl : x = l.get := List.ofFn_injective (h.symm.trans (List.ofFn_get l).symm)
    rfl
  exact decide_eq_decide.2 (this _ rfl)

theorem HasExplicitCircuits.inSizeDepth {f : ∀ N, Str N → F2} {gates : ℕ → GateSet} {size depth : ℕ → ℕ}
    (h : HasExplicitCircuits f gates size depth) (N : ℕ) :
    InSizeDepth (gates N) (atLength (accepted f) N) (size N) (depth N) := by
  obtain ⟨C, -, circuits⟩ := h
  obtain ⟨kinds, size_le, depth_le, eval⟩ := circuits N
  have circuit : InSizeDepth (gates N) (fun y => (C N).eval y ()) (size N) (depth N) := ⟨C N, kinds, size_le, depth_le, rfl⟩
  refine (circuit.rename Sigma.fst).congr fun x => ?_
  rw [atLength_accepted, ← eval]
  exact congrArg ((C N).eval · ()) (funext fun i => by cases h : x i.1 <;> simp [bit, h])

/-- The explicit classes lie inside the library's `NC¹`, `TC⁰` and `AC⁰`. -/
theorem explicit_mem_classes {f : ∀ N, Str N → F2} : (ExplicitNC1 f → accepted f ∈ NC 1) ∧
    (ExplicitTC0 f → accepted f ∈ TC0) ∧ (ExplicitAC0 f → accepted f ∈ AC0) := by
  have le (c : ℕ) {N : ℕ} (two : 2 ≤ N) : (N + 2) ^ c ≤ N ^ (2 * c) := pow_le_pow_mul (by nlinarith) _
  refine ⟨fun ⟨c, h⟩ => ⟨2 * c, ?_⟩, fun ⟨c, h⟩ => ⟨2 * c, c, ?_⟩, fun ⟨c, h⟩ => ⟨2 * c, c, ?_⟩⟩ <;>
    filter_upwards [eventually_ge_atTop 2] with N two
  · have : 1 ≤ N.log2 := (Nat.le_log2 (by omega)).2 two
    exact (h.inSizeDepth N).mono (le c two) (by nlinarith)
  · exact ((h.inSizeDepth N).mono (le c two) le_rfl).mono_gates fun _ hg => hg.mono (le c two)
  · exact (h.inSizeDepth N).mono (le c two) le_rfl

/-- Parity has no `AC⁰` circuits, so Corollary 3.6 has to leave the linear map outside. -/
theorem parity_not_explicitAC0 : ¬ExplicitAC0 fun N (x : Str N) => ∑ i, x i := fun h => by
  obtain ⟨c, d, circuits⟩ := explicit_mem_classes.2.2 h
  refine PARITY_notMem_AC0 ⟨c, d, circuits.mono fun N circuit => circuit.congr fun x => ?_⟩
  simp only [atLength_accepted, atLength_PARITY, parityOf, Finset.sum_boole, ZMod.natCast_eq_one_iff_odd]

end WeightedVote
