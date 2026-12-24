import Superlinear.Language.Layout
import Superlinear.Language.PolynomialTime
import Superlinear.Predictors.ExactParity
import Shared.Complexity.Circuit.Bridge
import Shared.LinearAlgebra.GrowthTactic

/-! # A language in P needs superlinear circuits (Theorem 1.1)

The bound for guessing holds at word lengths that we cannot name. The input of the language can name one, and then hold
as many lists as fit. So the language is hard at every large length.

| Step | Theorem | File |
|-|-|-|
| a task that gives away the parity is hard | `GuessingIsHard.exact_parity` | `Predictors/ExactParity` |
| the arrays fill more than half of the room behind the header | `listCount_spec` | `Language/Parts` |
| wires alone turn three arrays into an input | `isProj_layout`, `lookupSum_layout` | `Language/Layout` |
| the language is in P | `lookupParity_mem_P` | `Language/PolynomialTime` | -/

noncomputable section
namespace Superlinear
open Complexity Filter Matrix Language

/-- With the permuted addresses as its array `a`, the language is the parity ⟨πY, Z⟩. -/
theorem lookupParity_givesParity {n w : ℕ} (power : w.isPowerOfTwo) (short : w ≤ headerLength n)
    (fits : headerLength n + 3 * w * 2 ^ w ≤ n) (full : n ≤ 12 * (listCount n w * w * 2 ^ w)) :
    GivesParity (fun x answer => answer = atLength lookupParity n x) (listCount n w) w 12 := by
  have allFit := (listCount_spec (Nat.pos_of_isPowerOfTwo power) fits).1
  have accepts (arrays : Fin 3 → Lists (listCount n w) w w) :
      List.ofFn (layout n (headerLength n) arrays) ∈ lookupParity ↔
        ∑ ι, ∑ j, arrays 1 ι (arrays 0 ι j) ⬝ᵥ arrays 2 ι j = 1 := by
    rw [mem_lookupParity, AcceptsWith, List.length_ofFn, read_header arrays short (by omega),
      ← lookupSum_layout arrays allFit, ZMod.natCast_eq_one_iff_odd]
    exact ⟨fun h => h.2.2.2, fun h => ⟨power, short, fits, h⟩⟩
  refine ⟨fun x => layout n (headerLength n) ![dropPadding x.1, x.2.1, x.2.2], fun x => F2.ofBool x.2, 0, by fun_prop,
    IsProj.id.snd.ofBool.hasCirc, ?_, ?_⟩
  · simpa only [len_fun, len_bool, Fintype.card_fin, mul_one, add_zero] using full
  · rintro π Y Z _ rfl
    simp only [atLength, accepts, dropPadding_permute]
    rw [← F2.toBool, F2.ofBool_toBool]
    rfl

/-- **Theorem 1.1** follows from the bound for guessing, with half its exponent. -/
theorem GuessingIsHard.lookupParity (hard : GuessingIsHard) : LookupParityIsHard := by
  obtain ⟨δ, hδ, hard⟩ := hard.exact_parity
  refine ⟨lookupParity_mem_P, δ / 2, by linarith, fun k => ?_⟩
  have header_grows : Tendsto (fun n : ℕ => headerLength n) atTop atTop := by growth
  have header_short : ∀ᶠ p : ℕ in atTop, 2 * p + 3 * p * 2 ^ p ≤ 4 ^ p := by growth
  have margin : ∀ᶠ n : ℕ in atTop, 12 * Real.logb 2 n ^ (δ / 2) + 16 ≤ (headerLength n : ℝ) ^ δ := by growth
  filter_upwards [header_grows.eventually (hard k), header_grows.eventually header_short, margin, eventually_gt_atTop 0]
    with n ⟨w, power, _, short, hard⟩ header_short margin hn
  -- The lists of the hard word length fit, and they fill a constant share of the input.
  have room := header_short.trans (four_pow_headerLength_le hn.ne')
  have oneList : 3 * w * 2 ^ w ≤ 3 * headerLength n * 2 ^ headerLength n := by gcongr
  have fits : headerLength n + 3 * w * 2 ^ w ≤ n := by omega
  have full : n ≤ 12 * (listCount n w * w * 2 ^ w) := by
    have := (listCount_spec (Nat.pos_of_isPowerOfTwo power) fits).2
    omega
  refine (hard (t := listCount n w) ⟨_, rfl⟩ (lookupParity_givesParity power short fits full)).mono ?_
  generalize listCount n w * w * 2 ^ w = N at full
  have log_nonneg : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  calc n * Real.logb 2 n ^ (δ / 2)
    _ ≤ 12 * N * Real.logb 2 n ^ (δ / 2) := by gcongr; exact_mod_cast full
    _ = 12 * Real.logb 2 n ^ (δ / 2) * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg N)

/-- The theorem of the front page is the Boolean half of Theorem 1.1. -/
theorem LookupParityIsHard.superlinear (hard : LookupParityIsHard) : SuperlinearBound := by
  obtain ⟨inP, c, hc, hard⟩ := hard
  exact ⟨lookupParity, inP, c, hc,
    (hard 0).mono fun n needs s circuit => needs.boolean _ s circuit.hasCirc fun _ => rfl⟩

/-- Any positive power of the logarithm outgrows every constant. -/
theorem SuperlinearBound.not_linear (hard : SuperlinearBound) : NoLinearCircuits := by
  obtain ⟨L, inP, c, hc, hard⟩ := hard
  refine ⟨L, inP, fun C linear => ?_⟩
  have outgrows : ∀ᶠ n : ℕ in atTop, (C * n : ℝ) ≤ n * Real.logb 2 n ^ c := by growth
  obtain ⟨n, ⟨needs, outgrows⟩, circuit⟩ := ((hard.and outgrows).and linear).exists
  exact not_lt.2 outgrows (by exact_mod_cast needs (C * n) circuit)

end Superlinear
