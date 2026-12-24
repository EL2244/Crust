import Superlinear.Bundles.ToNetwork
import Superlinear.Saving
import Superlinear.Balancing
import Superlinear.Degree

/-! # One stage (Lemma 15.1)

A stage takes the four steps of `Halving/Steps.lean` in turn. Suppose that restoring the degree multiplies the number of
bits by `2 ^ j`. Then we ask the saving steps for a factor `2 ^ s`, where `s` is about `2 * j`.

| Step | Factor in the number of bits |
|:-|:-|
| from bundles to a network | 8 |
| saving steps | `1 / 2 ^ s` |
| evening out the loads | `O(s)`, which is at most a constant times `2 ^ j` |
| restoring the degree | `2 ^ j` |

In the first two rows, the network of degree 128 is counted with one wire for each node. The product is 1/2.

The degree that has to be restored is `2 ^ v` with `v = 2 ^ O(j)`, and `v` is the address length of the translations. So
a stage exists as soon as, for one large `v`, their overhead is a small enough power of `v`. Our `s`, `2 ^ j` and `v`
correspond to the paper's `t`, `C²` and `3v`. -/

noncomputable section
namespace Superlinear
open Filter

/-- The counterparts of the hypotheses of (Stage), with the constant `2 ^ c`, for sums that have `2 ^ k` sites, `2 ^ m`
bundles at each site and `2 ^ h` bits in each bundle. -/
structure Budget.Fits (t : Budget) (c k m h : ℕ) : Prop where
  /-- The bundles are thick. -/
  thick : c ≤ h
  /-- (Many nodes) -/
  many : k + h + c ≤ m
  /-- (Node count) -/
  affords : t.Affords k (2 ^ (m + c))
  /-- (Short numbers) -/
  counters : t.unit * 2 ^ (3 * h) ≤ 2 ^ t.w
  /-- An error that is exponentially small in the number of bits is accurate enough. This takes the place of
  (Few auxiliary bits). -/
  accuracy : t.accuracy ≤ 2 ^ (m + k + h - c)

/-- **(Stage).** The total number of bits can be halved, at the price of `2 ^ a` times fewer sites and `2 ^ b` times
thicker bundles. The number `r` of bits that a table reads from the data, and the cost `g`, grow by the factor `c`.
The equation between the exponents says that `2 ^ m'` of the new bundles at each site hold half as many bits in all. -/
structure Stage (a b c : ℕ) : Prop where
  thickening_lt : b < c
  halves : ∀ {t : Budget} {k m m' h r g : ℕ}, t.Fits c (k + a) m h → h ≤ r → h ≤ g →
    k + m' + (h + b) + 1 = k + a + m + h →
    t.BundlesAreEasy (dim := k) (bundles := 2 ^ m') (thickness := 2 ^ (h + b)) (reads := c * r) (cost := g) →
    t.BundlesAreEasy (dim := k + a) (bundles := 2 ^ m) (thickness := 2 ^ h) (reads := r) (cost := c * g)

/-- The parameters of a stage that restores the degree `2 ^ v` with the overhead `2 ^ j`. The saving steps save the
factor `2 ^ s`, raise the degree to `2 ^ d`, and let the loads and the number of wire ends each grow by `2 ^ e`. Then
one node in `2 ^ i` is needed to hold the load. The constant `c₀` is that of `LoadsCanBeBalanced`. -/
structure StageParameters (c₀ j v s d e i : ℕ) : Prop where
  saving : s = 2 * j + c₀ + 4
  rounds : i = 2 * e + s
  /-- The rounds of balancing cost no more than the translations. -/
  few_rounds : i + 1 ≤ 2 ^ j
  /-- The degree `2 ^ v` has room for the detours. -/
  detours : 2 ^ (c₀ * (i + 1)) * (d + 1) ≤ v
  /-- The balanced wires are no thicker than the bundles with which the stage began. -/
  thinner : c₀ + d + e ≤ v

/-- All of `s`, `e`, `i` and `log d` are `O(j)`, so an address length `v = 2 ^ O(j)` is enough. -/
theorem exists_stageParameters (M c₀ : ℕ) : ∃ C > 0, ∀ j v, 0 < j → 2 ^ (C * j) ≤ v → C * j ≤ 2 ^ j →
    ∃ s > 0, ∃ i, ∀ d ≤ 2 ^ (M * s), StageParameters c₀ j v s d (M * s) i := by
  refine ⟨(c₀ + 1) * (4 * M + 3) * (c₀ + 6), by positivity, fun j v j0 long slack => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * j + c₀ + 4 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = 2 * (M * s) + s := ⟨_, rfl⟩
  have s0 : 0 < s := by omega
  have linear : c₀ * (i + 1) + (i + 1) + (c₀ + M * s) + (M * s + 1) ≤ (c₀ + 1) * (4 * M + 3) * (c₀ + 6) * j :=
    calc _ ≤ (c₀ + 1) * (4 * M + 3) * s := by
          rw [hi]
          linarith only [Nat.le_mul_of_pos_right c₀ s0, Nat.zero_le (c₀ * (M * s)), s0]
      _ ≤ (c₀ + 1) * (4 * M + 3) * ((c₀ + 6) * j) :=
          Nat.mul_le_mul_left _ (by linarith only [hs, j0, Nat.le_mul_of_pos_right c₀ j0])
      _ = _ := (Nat.mul_assoc ..).symm
  generalize (c₀ + 1) * (4 * M + 3) * (c₀ + 6) * j = logv at long slack linear
  refine ⟨s, s0, i, fun d hd => ⟨hs, hi, by omega, ?detours, ?thinner⟩⟩
  case detours =>
    have : d + 1 ≤ 2 ^ (M * s + 1) := by have := Nat.two_pow_pos (M * s); rw [pow_succ]; omega
    exact (Nat.mul_le_mul_left _ this).trans (le_trans (by compare_exponents) long)
  case thinner =>
    have : c₀ + M * s < 2 ^ (c₀ + M * s) := Nat.lt_two_pow_self
    have : 2 ^ (M * s) ≤ 2 ^ (c₀ + M * s) := two_pow_le
    have : 2 ^ (c₀ + M * s) * 2 ^ 1 ≤ v := le_trans (by compare_exponents) long
    omega

/-- One constant serves for all bounds of a stage. -/
theorem exists_stage_constant (c₁ c₂ c₃ least : ℕ) : ∃ c, c₁ + c₂ + c₃ + least ≤ c ∧
    ∀ h x, 0 < h → h ≤ x → c₂ * x + 3 * h ≤ c * x ∧ c₁ * (x + c₃ * (h + 1) + c₂ + h) ≤ c * x := by
  obtain ⟨c, large⟩ : ∃ c, c₁ + c₂ + c₃ + least + 3 + c₁ * (2 * c₃ + c₂ + 2) ≤ c := ⟨_, le_rfl⟩
  refine ⟨c, by omega, fun h x h0 hx => ⟨?_, ?_⟩⟩
  · linarith only [Nat.mul_le_mul_right x (by omega : c₂ + 3 ≤ c), hx]
  · have steps : x + c₃ * (h + 1) + c₂ + h ≤ (2 * c₃ + c₂ + 2) * x := by
      linarith only [Nat.mul_le_mul_left c₃ (by omega : h + 1 ≤ 2 * x), Nat.le_mul_of_pos_right c₂ (h0.trans_le hx), hx]
    exact (Nat.mul_le_mul_left c₁ steps).trans (Nat.mul_assoc .. ▸ Nat.mul_le_mul_right x (by omega))

/-- **The four steps make a stage**, if, for a large `j`, a degree of at least `2 ^ 2 ^ (C * j)` can be restored with
the overhead `2 ^ j`. -/
theorem stage_of_restored_degree : ∃ C > 0, ∀ j v, 0 < j → 2 ^ (C * j) ≤ v → C * j ≤ 2 ^ j →
    DegreeCanBeRestored v j → ∃ a b c, Stage a b c := by
  -- The constants, in the order in which they depend on one another.
  obtain ⟨M, saving⟩ := crossings_save_bits
  obtain ⟨c₀, balancing⟩ := loads_can_be_balanced
  obtain ⟨C, C0, parameters⟩ := exists_stageParameters M c₀
  refine ⟨C, C0, fun j v j0 long slack ⟨c₃, restoring⟩ => ?_⟩
  obtain ⟨s, s0, i, parameters⟩ := parameters j v j0 long slack
  obtain ⟨a, c₁, d, hd, saving⟩ := saving s s0
  obtain ⟨hs, hi, fewRounds, detours, thinner⟩ := parameters d hd
  obtain ⟨c₂, balancing⟩ := balancing i d v c₁ detours
  obtain ⟨c, large, absorbs⟩ := exists_stage_constant c₁ c₂ c₃ (2 * v + s + 3)
  clear long slack hd detours parameters
  generalize M * s = e at saving hi thinner
  refine ⟨v + a, c₀ + d + e, c, by omega, fun {t k m m' h r g} => ?_⟩
  rw [← Nat.add_assoc k v]
  rintro ⟨thick, many, affords, counters, accuracy⟩ hr hg halved smaller
  obtain ⟨f, rfl, rfl, rfl⟩ : ∃ f : Frame, f.budget = t ∧ f.h = h ∧ f.r = r :=
    ⟨⟨t, h, r, by omega, counters⟩, rfl, rfl, rfl⟩
  -- The load that is left by the saving steps would fill `2 ^ n` nodes at each site. It goes on wires of `2 ^ u` bits.
  obtain ⟨n, hn⟩ : ∃ n, n + d + e + s = 3 + m + a := ⟨3 + m + a - (d + e + s), by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, v + u = f.h + (c₀ + d + e) := ⟨f.h + (c₀ + d + e) - v, by omega⟩
  rw [← hu] at smaller
  -- Backwards through the four steps: the smaller bundled sums are easy, and hence so are static networks of
  -- degree `2 ^ v`.
  have balanced := restoring f k (j + n) u c₂ g (by omega) (by omega) (by omega) affords.fewer
    (accuracy.trans two_pow_le) (smaller.mono two_pow_le (absorbs f.h f.r (by omega) hr).1 le_rfl)
  -- Hence so are the light networks that the saving steps leave.
  have light := balancing f (k + v) (2 ^ n) (2 ^ e * 2 ^ f.h) (2 ^ u) _ (Nat.two_pow_pos u) two_pow_le
    (by compare_exponents) (show 2 ^ 2 * _ ≤ _ by compare_exponents) affords.fewer
    (balanced.mono (pow_add 2 j n ▸ Nat.mul_le_mul_right _ fewRounds))
  -- Hence so are static networks of degree 128,
  have static := saving f (k + v) (2 ^ (3 + m)) _ (by omega) affords.fewer
    (light.mono (by compare_exponents) (by compare_exponents) le_rfl)
  -- and these include the given bundled sums.
  have given := bundles_are_networks f _ (2 ^ m) _ (Nat.two_pow_pos m) (static.mono (pow_add 2 3 m).ge)
  exact given.mono le_rfl le_rfl (absorbs f.h g (by omega) hg).2

/-- **Lemma 15.1.** One large address length at which translations have a small enough overhead gives a stage. -/
theorem stage_of_translations :
    ∃ q > 0, ∀ᶠ p : ℕ in atTop, ∀ κ, TranslationsHaveOverhead p κ → κ ^ q ≤ p → ∃ a b c, Stage a b c := by
  obtain ⟨C, C0, stage⟩ := stage_of_restored_degree
  refine ⟨2 * C, by omega, ?_⟩
  filter_upwards [overhead_below_saving C0 (C + 4) 3] with p ⟨j, ⟨low, _, many, slack⟩, inBulk⟩ κ ⟨S, S0, cheap⟩ small
  have task := isDataMovement_translations ((Nat.two_pow_pos _).trans_le low) S0
  have tests : TestsTranslations p (2 * 2 ^ (j - (C + 4))) := (inBulk task cheap small).testsTranslations S0
  have restored : DegreeCanBeRestored p j := tests.degree_can_be_restored <| by
    have : 2 ^ 4 * 2 ^ (j - (C + 4)) ≤ 2 ^ j := by compare_exponents
    have := Nat.two_pow_pos (j - (C + 4))
    omega
  exact stage j p (by omega) low ((Nat.mul_le_mul_right j (by omega)).trans slack) restored

end Superlinear
