import PerfectCorrectness.Background.Growth
import PerfectCorrectness.Definitions
import Shared.Cryptography.Basic
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Size bounds and polynomial losses (Section 7.2 and Lemma 9.1)

A super-half-exponential bound absorbs every polynomial loss. So "`s_c`-secure for some `c`" is a level of security to which
all the library's reductions apply, including the construction of pseudorandom functions from one-way functions (Fact 7.6).
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

variable {s : ℕ → ℕ} {a c u m n : ℕ}

/-! ## The function `s_c` -/

theorem le_afterLoss_iff (hc : c ≠ 0) : a ≤ afterLoss s c n ↔ a ^ c ≤ s (Nat.nthRoot c n) := Nat.le_nthRoot_iff hc

theorem afterLoss_one : afterLoss s 1 = s := funext fun n => by simp [afterLoss]

theorem afterLoss_mono (hs : Monotone s) (hc : c ≠ 0) : Monotone (afterLoss s c) :=
  (nthRoot_mono hc).comp (hs.comp (nthRoot_mono hc))

theorem afterLoss_afterLoss (hc : c ≠ 0) (hu : u ≠ 0) : afterLoss (afterLoss s c) u n = afterLoss s (c * u) n := by
  simp only [afterLoss, nthRoot_nthRoot hc hu, nthRoot_nthRoot hu hc, mul_comm]

/-- **Inequality (7.1).** -/
theorem afterLoss_pow_le (hs : Monotone s) (hc : c ≠ 0) (hu : u ≠ 0) (le : m ≤ n ^ u) :
    afterLoss s (c * u) m ^ u ≤ afterLoss s c n := by
  rw [← afterLoss_afterLoss hc hu]
  exact (Nat.pow_nthRoot_le (.inl hu)).trans (afterLoss_mono hs hc ((nthRoot_mono hu le).trans (Nat.nthRoot_pow hu n).le))

theorem afterLoss_mul_le (hs : Monotone s) (hc : c ≠ 0) (hu : u ≠ 0) (le : m ≤ n ^ u) :
    afterLoss s (c * u) m ≤ afterLoss s c n :=
  (Nat.le_self_pow hu _).trans (afterLoss_pow_le hs hc hu le)

theorem afterLoss_le (hs : Monotone s) (hc : c ≠ 0) : afterLoss s c n ≤ s n := by
  simpa only [one_mul, afterLoss_one] using afterLoss_mul_le hs one_ne_zero hc (Nat.le_self_pow hc n)

theorem SizeBound.afterLoss_le (hs : SizeBound s) (hc : c ≠ 0) : ∀ᶠ n in atTop, afterLoss s c n ≤ 2 ^ n :=
  hs.between.mono fun _ h => (PerfectCorrectness.afterLoss_le hs.monotone hc).trans h.2

/-- `s_c` can be computed in binary. -/
theorem SizeBound.btime_afterLoss (hs : SizeBound s) (c : ℕ) {k : ℕ → ℕ} (hk : PTime enc k) :
    BTime enc fun n => afterLoss s c (k n) :=
  BTime.nthRoot (.const c) (hs.computable.call (hk.nthRoot c))

/-! ## Lemma 9.1 -/

namespace SuperHalfExponential
variable (h : SuperHalfExponential s) (hs : Monotone s) (hc : c ≠ 0)
include h hs hc

/-- If `s_c(n)` were at most `n`, then so would be `s_c(s_c(n))`. -/
theorem le_afterLoss : ∀ᶠ n in atTop, n ≤ afterLoss s c n :=
  (h c (Nat.pos_of_ne_zero hc)).mono fun _ twice => le_of_not_gt fun small =>
    (twice.trans ((afterLoss_mono hs hc small.le).trans small.le)).not_gt Nat.lt_two_pow_self

/-- `s_c` is superpolynomial. -/
theorem pow_le_afterLoss (hu : u ≠ 0) : ∀ᶠ n in atTop, n ^ u ≤ afterLoss s c n :=
  (h.le_afterLoss hs (mul_ne_zero hc hu)).mono fun n le =>
    (Nat.pow_le_pow_left le u).trans (afterLoss_pow_le hs hc hu (Nat.le_self_pow hu n))

/-- Applied twice, `s_c` exceeds `2 ^ poly(n)`. -/
theorem two_pow_le_twice (hu : u ≠ 0) : ∀ᶠ n in atTop, 2 ^ n ^ u ≤ afterLoss s c (afterLoss s c n) := by
  obtain ⟨n₀, twice⟩ := eventually_atTop.1 (h (c * u) (Nat.pos_of_ne_zero (mul_ne_zero hc hu)))
  filter_upwards [eventually_ge_atTop n₀] with n large
  exact (twice (n ^ u) (large.trans (Nat.le_self_pow hu n))).trans
    (afterLoss_mul_le hs hc hu ((afterLoss_mul_le hs hc hu le_rfl).trans (Nat.le_self_pow hu _)))

end SuperHalfExponential

theorem SuperHalfExponential.sizeBound {k : ℕ → ℕ} (h : SuperHalfExponential fun n => 2 ^ k n) (mono : Monotone k)
    (hk : PTime enc k) (le : ∀ᶠ n in atTop, k n ≤ n) : SizeBound fun n => 2 ^ k n :=
  have monotone : Monotone fun n => 2 ^ k n := fun _ _ le => Nat.pow_le_pow_right two_pos (mono le)
  { monotone
    between := .and (by simpa only [afterLoss_one] using h.le_afterLoss monotone one_ne_zero)
      (le.mono fun _ => Nat.pow_le_pow_right two_pos)
    computable := PTime.polyTime (BTime.powNat (by ptime) hk) }

/-! ## Security up to a polynomial loss -/

/-- `s_c`-secure for some `c`. -/
def UpToLoss (s : ℕ → ℕ) : Level := fun P => ∃ c ≠ 0, AtSize (afterLoss s c) P

theorem upToLoss_of_atSize ⦃P : ℕ → ℕ → ℝ → Prop⦄ (h : AtSize s P) : UpToLoss s P :=
  ⟨1, one_ne_zero, by rwa [afterLoss_one]⟩

/-- This level has the closure properties that the library's reductions ask for. -/
theorem SuperHalfExponential.isStandard (h : SuperHalfExponential s) (hs : SizeBound s) : (UpToLoss s).IsStandard :=
  have pos {c : ℕ} (hc : c ≠ 0) : ∀ᶠ n in atTop, 0 < afterLoss s c n :=
    ((eventually_gt_atTop 0).and (h.le_afterLoss hs.monotone hc)).mono fun _ h => h.1.trans_le h.2
  have weaken {P} {c u : ℕ} (hc : c ≠ 0) (hu : u ≠ 0) (hP : Monotonic P) (secure : AtSize (afterLoss s c) P) :
      AtSize (afterLoss s (c * u)) P :=
    secure.of_le hP ((pos (mul_ne_zero hc hu)).mono fun n pos =>
      ⟨pos, afterLoss_mul_le hs.monotone hc hu (Nat.le_self_pow hu n)⟩)
  { of_reduces := by
      rintro P Q ⟨c, hc, secure⟩ ⟨u, reduction⟩
      have hcu := mul_ne_zero hc u.succ_ne_zero
      refine ⟨_, hcu, ?_⟩
      filter_upwards [secure, reduction, pos hcu, h.le_afterLoss hs.monotone hcu] with n secure reduction pos large
      refine reduction _ _ pos ?_ secure
      rw [max_eq_left large]
      exact (Nat.pow_le_pow_right pos u.le_succ).trans
        (afterLoss_pow_le hs.monotone hc u.succ_ne_zero (Nat.le_self_pow u.succ_ne_zero n))
    and := fun ⟨c, hc, first⟩ ⟨u, hu, second⟩ hP hQ =>
      ⟨c * u, mul_ne_zero hc hu, Eventually.and (weaken hc hu hP first) (mul_comm u c ▸ weaken hu hc hQ second)⟩
    comp := by
      rintro P k u ⟨c, hc, secure⟩ hP large
      have hcu := mul_ne_zero hc u.succ_ne_zero
      refine ⟨_, hcu, ?_⟩
      filter_upwards [(tendsto_of_le_pow large).eventually (Eventually.and secure (eventually_gt_atTop 0)), large, pos hcu]
        with n secure large pos
      exact hP.of_le secure.1 pos
        (afterLoss_mul_le hs.monotone hc u.succ_ne_zero (large.trans (Nat.pow_le_pow_right secure.2 u.le_succ)))
    of_exponential := fun secure hP =>
      ⟨1, one_ne_zero, secure.of_le hP ((pos one_ne_zero).and (hs.afterLoss_le one_ne_zero))⟩
    polynomially := fun ⟨c, hc, secure⟩ hP u => secure.of_le hP <| by
      filter_upwards [eventually_gt_atTop 0, h.pow_le_afterLoss hs.monotone hc u.succ_ne_zero] with n pos le
      exact ⟨Nat.pow_pos pos, (Nat.pow_le_pow_right pos u.le_succ).trans le⟩ }

end PerfectCorrectness
