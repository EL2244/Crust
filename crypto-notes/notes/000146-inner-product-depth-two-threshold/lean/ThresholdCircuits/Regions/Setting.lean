import ThresholdCircuits.Regions.Chart

/-!
# The parameters of the stages

This file fixes what stays the same through the `J` stages, and does the arithmetic. Everything is a power of one large
constant `c`. The bound on the strings grows by the factor `c ^ 5` in each stage, and it stays below the width `N` of a
token, so that one token can always hold a length.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset Stage

/-- A router for each colour, for strings of `B` tokens. They have the same rounds, of price `1 / (K N)`, and for this
precision their entries have about `K N` binary digits. -/
structure Routers (𝒯 : Tower) {N : ℕ} (code : Code (Bits N)) (C₀ C K B size degree count few : ℕ) where
  rounds : Rounds
  router : ∀ i, Router (𝒯.Cluster i) (Rest (𝒯.Keeps i)) N
  count_le : rounds.count ≤ C
  price_le : rounds.total * (K * N : ℕ) ≤ 1
  works : ∀ i, (router i).Works (𝒯.step i ·) rounds C₀ C B
  costs : ∀ i, (router i).Costs code (C * K * N) size degree count few

/-- A bound on the number of labels, each of which is `O(log N)` integers of quasi-polynomial size. -/
def labelBound (c N few : ℕ) : ℕ := (2 * (N ^ 6 * (few + N ^ 5)) + 1) ^ (3 * c * (Nat.log 2 N + 1))

/-- All that is needed for `J` stages with tokens of `N` bits. -/
structure Setting (𝒯 : Tower) (N : ℕ) where
  code : Code (Bits N)
  (J C₀ C c size degree count few : ℕ)
  /-- There are so many colours that keeping one of them outweighs the loss `C₀` of the routers. -/
  colours : 2 ^ 18 * C₀ < Fintype.card 𝒯.Colour
  large : 𝒯.IsLarge C c
  letter : code.CostsAtMost size degree
  /-- A token can hold a length, a label or an outcome. -/
  wide : c ^ (6 * J + 5) < N
  labels_le : labelBound c N few ≤ 2 ^ N
  count_le : count ≤ 2 ^ N
  count_pos : 0 < count
  /-- The routers of each stage. -/
  routers : ∀ j : Fin J,
    𝒯.Routers code C₀ C (c ^ 3 * c ^ (5 * j + J + 5) * 4 ^ j.1) (c * c ^ (5 * j + J + 5)) size degree count few

namespace Setting

variable {𝒯 : Tower} {N j : ℕ} (P : 𝒯.Setting N)

/-- After `j` stages, this bounds the strings, the size of a region, and the number of branches. -/
def bound (j : ℕ) : ℕ := P.c ^ (5 * j + P.J + 5)

/-- This bounds the counters of a region, in multiples of `bound`. -/
def unit : ℕ := P.few + N ^ 5

/-- The factor by which a stage enlarges the size of the formulas. It is mostly the number of histories that are
merged into one label. -/
def growth : ℕ := P.count * (labelBound P.c N P.few ^ P.c * N ^ (P.c + 6) + 1)

/-- The slack of a region after `j` stages. The weight of the traffic is multiplied by 4 in each stage, and so the
strings become shorter by a factor 2. -/
def slack (j : ℕ) (R : Rounds) (d : Stats 𝒯.Gen) : ℝ :=
  d.slack R (P.c ^ 3 * (j + 1)) (Fintype.card 𝒯.Fiber ^ j) (4 * P.c * 4 ^ j)

/-! ## Arithmetic -/

theorem pow_le_pow {a b : ℕ} (h : a ≤ b := by omega) : P.c ^ a ≤ P.c ^ b := Nat.pow_le_pow_right P.large.pos h

theorem bound_pos (j : ℕ) : 0 < P.bound j := pow_pos P.large.pos _

theorem bound_succ (j : ℕ) : P.bound (j + 1) = P.c ^ 5 * P.bound j := by unfold bound; ring

theorem bound_lt (hj : j ≤ P.J) : P.bound j < N := P.pow_le_pow.trans_lt P.wide

theorem const_le : P.c + 11 ≤ N := by
  have square : P.c ^ 2 ≤ P.bound 0 := P.pow_le_pow
  linarith only [square, P.bound_lt P.J.zero_le, P.large.dwarfs 1 1, P.large.pos]

include P in
theorem width_pos : 0 < N := by have := P.const_le; omega

theorem unit_pos : 0 < P.unit := Nat.add_pos_right _ (pow_pos P.width_pos 5)

theorem growth_pos : 0 < P.growth := Nat.mul_pos P.count_pos (Nat.succ_pos _)

/-- Whatever grows by at most `c` in each stage is within the bound. -/
theorem le_bound {a b : ℕ} (ha : a ≤ P.c ^ 5) (hb : b ≤ P.c) (j : ℕ) : a * b ^ j ≤ P.bound j :=
  (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb j)).trans ((pow_add ..).ge.trans P.pow_le_pow)

theorem pow_le_bound {b : ℕ} (hb : b ≤ P.c) (j : ℕ) : b ^ j ≤ P.bound j := by
  simpa using P.le_bound (a := 1) (pow_pos P.large.pos 5) hb j

theorem four_le : 4 ≤ P.c := le_trans (by norm_num) P.large.absolute

theorem allowance_le (j : ℕ) : P.c ^ 3 * (j + 1) ≤ P.bound j :=
  (Nat.mul_le_mul_left _ (Nat.lt_pow_self (by norm_num))).trans (P.le_bound P.pow_le_pow P.four_le j)

theorem weight_le (j : ℕ) : 4 * P.c * 4 ^ j ≤ P.bound j :=
  P.le_bound ((Nat.mul_le_mul_right _ P.four_le).trans ((sq P.c).ge.trans P.pow_le_pow)) P.four_le j

theorem stages_le : P.c ^ 3 * P.J ≤ P.bound 0 :=
  (Nat.mul_le_mul_left _ (Nat.lt_pow_self (a := P.c) (by have := P.four_le; omega)).le).trans
    ((pow_add ..).ge.trans P.pow_le_pow)

theorem stages_le_log : P.J ≤ Nat.log 2 N :=
  Nat.le_log_of_pow_le one_lt_two ((P.pow_le_bound (by have := P.four_le; omega) _).trans (P.bound_lt le_rfl).le)

/-- The binary digits for each unit of work: those for merging the labels, of the old entries, of the router, and for
the sums inside a vertex. -/
theorem height_le (j : ℕ) :
    N * P.c + N + (P.bound j * N + P.C * P.c ^ 3 * P.bound j * N + 3 * P.c * N) ≤ P.c ^ 5 * P.bound j * N := by
  have dwarfs (k) := P.large.dwarfs k (P.bound j * N)
  linarith only [dwarfs 0, dwarfs 1, dwarfs 2, dwarfs 3, dwarfs 4, Nat.zero_le (P.bound j * N),
    Nat.le_mul_of_pos_right ((4 * P.c + 1) * N) (P.bound_pos j),
    Nat.mul_le_mul_right (P.c ^ 3 * P.bound j * N) P.large.router]

/-- The integers in a label are at most `N ^ 6 * unit`. -/
theorem range_le (hj : j ≤ P.J) : P.bound j * (N ^ 5 * P.unit) ≤ N ^ 6 * P.unit :=
  (Nat.mul_le_mul_right _ (P.bound_lt hj).le).trans_eq (by ring)

theorem counters_le (hj : j ≤ P.J) : P.bound j * P.unit ≤ N ^ 6 * P.unit :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos P.width_pos 5))).trans (P.range_le hj)

theorem le_labelBound : N ^ 6 * P.unit ≤ labelBound P.c N P.few :=
  have := P.large.pos
  le_trans (by unfold unit; omega) (Nat.le_self_pow (by positivity) _)

/-! ## The rounds -/

/-- The rounds after the stage `j`. The prices of its routers are scaled like the weight of the traffic. -/
def nextRounds (j : Fin P.J) (R : Rounds) : Rounds :=
  R.append ((P.routers j).rounds.scale
    ((4096 * P.c * 4 ^ j.1 : ℕ) / (Fintype.card 𝒯.Fiber ^ j.1 * Fintype.card 𝒯.Fiber : ℕ)) (by positivity))

/-- The rounds of `j` stages are few and cheap. -/
structure IsRounds (j : ℕ) (R : Rounds) : Prop where
  count_le : R.count ≤ P.C * j
  total_le : R.total * (P.bound 0 * N : ℕ) ≤ j

variable {P} {R : Rounds}

theorem IsRounds.next {j : Fin P.J} (h : P.IsRounds j R) : P.IsRounds (j + 1) (P.nextRounds j R) := by
  refine ⟨(add_le_add h.count_le (P.routers j).count_le).trans_eq (mul_add_one ..).symm, ?_⟩
  rw [nextRounds, Rounds.append_total, Rounds.scale_total, add_mul, Nat.cast_succ]
  refine add_le_add h.total_le (le_trans ?_ (P.routers j).price_le)
  have nonneg := (P.routers j).rounds.total_nonneg
  have fiber := 𝒯.two_le_card_fiber
  have cube : 4096 * P.c ≤ P.c ^ 3 := le_trans (b := P.c ^ 2) (by linarith only [P.large.dwarfs 1 1]) P.pow_le_pow
  have first : P.bound 0 ≤ P.bound j := P.pow_le_pow
  calc _ ≤ (4096 * P.c * 4 ^ j.1 : ℕ) * (P.routers j).rounds.total * (P.bound 0 * N : ℕ) := by
        gcongr
        exact div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.one_le_pow (j + 1) _ (by omega)))
    _ ≤ (P.c ^ 3 * 4 ^ j.1 : ℕ) * (P.routers j).rounds.total * (P.bound j * N : ℕ) := by gcongr
    _ = _ := by unfold bound; push_cast; ring

/-- Even `c ^ 3` times the total price is at most `1 / N`. -/
theorem IsRounds.cheap (h : P.IsRounds j R) (hj : j ≤ P.J) : (P.c ^ 3 : ℕ) * R.total ≤ 1 / N := by
  have stages := (Nat.cast_le (α := ℝ)).2 ((Nat.mul_le_mul_left _ hj).trans P.stages_le)
  have total := mul_le_mul_of_nonneg_left h.total_le (P.c ^ 3).cast_nonneg
  rw [le_div_iff₀ (Nat.cast_pos.2 P.width_pos)]
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (P.bound_pos 0))
  push_cast at stages total ⊢
  linarith only [stages, total]

theorem IsRounds.total_le_one (h : P.IsRounds j R) (hj : j ≤ P.J) : R.total ≤ 1 :=
  calc R.total ≤ (P.c ^ 3 : ℕ) * R.total :=
        le_mul_of_one_le_left R.total_nonneg (Nat.one_le_cast.2 (pow_pos P.large.pos 3))
    _ ≤ 1 / N := h.cheap hj
    _ ≤ 1 := div_le_self zero_le_one (Nat.one_le_cast.2 P.width_pos)

/-- The slack of a region fits into a label. -/
theorem IsRounds.abs_slack_le (h : P.IsRounds j R) (hj : j ≤ P.J) {d : Stats 𝒯.Gen}
    (small : d.Small (P.bound j) P.unit) : |⌈P.slack j R d⌉| ≤ (N ^ 5 * P.unit : ℕ) :=
  have lt := P.bound_lt hj
  small.abs_slack_le (h.total_le_one hj) lt ((P.allowance_le j).trans lt.le)
    ((P.pow_le_bound P.large.fiber j).trans lt.le) ((P.weight_le j).trans lt.le)
    (by have := P.large.gen; have := P.const_le; omega) P.unit_pos

end Setting

end ThresholdCircuits.Tower
