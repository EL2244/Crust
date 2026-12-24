import PerfectCorrectness.Hardness.SizeBounds

/-!
# Where the gaps go

The oracle has a key exchange at every *level* `ℓ`, which resists circuits of size `2 ^ ℓ`. Before the `j`-th candidate
commitment is spoiled, the levels in a gap `(m_j, M_j]` are removed. A gap must be so wide that attackers below it cannot
ask across it, and so narrow that encryption can fall back on the level `m_j`. Both are possible when the size bound
is not super-half-exponential.
-/

namespace PerfectCorrectness.Separation
open Filter

/-- The number of queries in the attack on a candidate that runs in time `2 ^ m`. All that matters is that it is
`poly(2 ^ m)`. -/
def budget (m : ℕ) : ℕ := 2 ^ (385 * m)

/-- The level that holds the hint for this attack. -/
def hintLevel (m : ℕ) : ℕ := budget m ^ 2

theorem two_pow_le_budget (m : ℕ) : 2 ^ m ≤ budget m := Nat.pow_le_pow_right two_pos (by omega)

/-- The gaps `(start j, stop j]`. Each lies far above the one before it. -/
structure Gaps where
  start : ℕ → ℕ
  stop : ℕ → ℕ
  start_pos : ∀ j, 0 < start j
  start_le_stop : ∀ j, start j ≤ stop j
  stop_le : ∀ j, stop j ≤ 2 ^ start j
  sparse : ∀ j, hintLevel (start j) ≤ start (j + 1)

namespace Gaps
variable (G : Gaps) {i j ℓ : ℕ}

/-- A level is active if it lies in no gap. -/
def Active (ℓ : ℕ) : Prop := ∀ j, G.start j < ℓ → G.stop j < ℓ

/-- The gaps suit the size bound `s`, for a scheme that uses levels up to `n ^ θ` at the security parameter `n`. -/
structure Suit (s : ℕ → ℕ) (θ : ℕ) : Prop where
  /-- An attacker below a gap is too small to ask about the levels above it. -/
  wide : ∀ j n, n ^ θ ≤ G.start j → s n ≤ G.stop j
  /-- An attacker inside a gap is too small to break the last level below it. -/
  narrow : ∀ j n, G.start j < n ^ θ → n ^ θ ≤ G.stop j → s n ≤ 2 ^ G.start j

theorem lt_hintLevel (j : ℕ) : 2 ^ G.start j < hintLevel (G.start j) :=
  have := G.start_pos j
  (Nat.pow_lt_pow_right one_lt_two (by omega)).trans_le (Nat.le_self_pow two_ne_zero (2 ^ (385 * G.start j)))

theorem strictMono_start : StrictMono G.start :=
  strictMono_nat_of_lt_succ fun j => Nat.lt_two_pow_self.trans ((G.lt_hintLevel j).trans_le (G.sparse j))

theorem le_start (j : ℕ) : j ≤ G.start j := G.strictMono_start.id_le j

theorem hintLevel_le (h : i < j) : hintLevel (G.start i) ≤ G.start j := (G.sparse i).trans (G.strictMono_start.monotone h)

theorem two_pow_lt_start (h : i < j) : 2 ^ G.start i < G.start j := (G.lt_hintLevel i).trans_le (G.hintLevel_le h)

theorem active_start (j : ℕ) : G.Active (G.start j) := fun i h =>
  (G.stop_le i).trans_lt (G.two_pow_lt_start (G.strictMono_start.lt_iff_lt.1 h))

theorem active_of_between (above : G.stop j < ℓ) (below : ℓ ≤ hintLevel (G.start j)) : G.Active ℓ := fun i h => by
  obtain lt | rfl | gt := lt_trichotomy i j
  · linarith [G.stop_le i, G.two_pow_lt_start lt, G.start_le_stop j]
  · exact above
  · linarith [G.hintLevel_le gt]

end Gaps

variable {s : ℕ → ℕ}

/-- **Lemma 10.2.** Applied twice, once with a polynomial loss, the size bound is infinitely often at most exponential. -/
theorem exists_frequently_small (mono : Monotone s) (weak : ¬SuperHalfExponential s) :
    ∃ θ > 0, ∃ᶠ m in atTop, s (afterLoss s θ m) ≤ 2 ^ m := by
  simp only [SuperHalfExponential, not_forall, not_eventually, not_le] at weak
  obtain ⟨c, pos, often⟩ := weak
  have hc : c ≠ 0 := by omega
  refine ⟨c * c * 2, by positivity, frequently_atTop.2 fun m₀ => ?_⟩
  obtain ⟨v, large, small⟩ := frequently_atTop.1 often (m₀ + c)
  have outer : afterLoss s (c * c * 2) (v ^ 2) ≤ c.nthRoot (afterLoss s c v) :=
    (afterLoss_mul_le mono (mul_ne_zero hc hc) two_ne_zero le_rfl).trans
      ((Nat.le_nthRoot_iff hc).2 (afterLoss_pow_le mono hc hc (Nat.le_self_pow hc v)))
  refine ⟨v ^ 2, le_trans (by omega) (Nat.le_self_pow two_ne_zero v), ?_⟩
  calc _ ≤ s (c.nthRoot (afterLoss s c v)) := mono outer
    _ ≤ (2 ^ v) ^ c := ((Nat.nthRoot_lt_iff hc).1 small).le
    _ ≤ 2 ^ v ^ 2 := by rw [← pow_mul, sq]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))

/-- A size bound that is not super-half-exponential leaves room for infinitely many gaps. -/
theorem exists_gaps (bound : SizeBound s) (weak : ¬SuperHalfExponential s) : ∃ θ > 0, ∃ G : Gaps, G.Suit s θ := by
  obtain ⟨θ, pos, often⟩ := exists_frequently_small bound.monotone weak
  choose next above small between positive using
    frequently_atTop.1 (often.and_eventually (bound.between.and (eventually_gt_atTop 0)))
  let least (j : ℕ) : ℕ := Nat.rec 0 (fun _ a => hintLevel (next a)) j
  let m (j : ℕ) : ℕ := next (least j)
  have root_le (a : ℕ) : θ.nthRoot a ≤ a := (Nat.le_self_pow pos.ne' _).trans (Nat.pow_nthRoot_le (.inl pos.ne'))
  exact ⟨θ, pos,
    { start := m
      stop j := max (m j) (s (θ.nthRoot (m j)))
      start_pos _ := positive _
      start_le_stop _ := le_max_left ..
      stop_le _ := max_le Nat.lt_two_pow_self.le ((bound.monotone (root_le _)).trans (between _).2)
      sparse _ := above _ },
    { wide _ _ below := le_max_of_le_right (bound.monotone ((Nat.le_nthRoot_iff pos.ne').2 below))
      narrow _ _ inside below := le_trans (bound.monotone <|
        (Nat.le_nthRoot_iff pos.ne').2 ((le_max_iff.1 below).resolve_left (not_le.2 inside))) (small _) }⟩

end PerfectCorrectness.Separation
