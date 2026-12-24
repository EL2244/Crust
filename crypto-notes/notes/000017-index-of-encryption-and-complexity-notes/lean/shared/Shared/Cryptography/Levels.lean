import Shared.Cryptography.Definitions.Levels

/-!
# Reductions between asymptotic claims

A reduction with polynomial loss (`Reduces`) carries security at any of the usual levels. The class `Level.IsStandard`
collects what polynomial and subexponential security have in common, so that a theorem is proved once for both.
-/

noncomputable section
namespace Cryptography
open Filter

variable {P Q R : ℕ → ℕ → ℝ → Prop}

/-- A function is negligible if it is eventually below every inverse polynomial. -/
theorem negligible_def {ε : ℕ → ℝ} : Negligible ε ↔ ∀ c : ℕ, ∀ᶠ n in atTop, |ε n| ≤ 1 / (n : ℝ) ^ c := by
  refine ⟨fun h c => ?_, fun h c => ?_⟩
  · filter_upwards [(h c).abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1)), eventually_gt_atTop 0] with n lt pos
    rw [abs_mul, abs_of_nonneg (by positivity)] at lt
    exact (le_div_iff₀' (by positivity)).2 lt.le
  · refine squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    filter_upwards [h (c + 1), eventually_gt_atTop 0] with n le pos
    calc ‖(n : ℝ) ^ c * ε n‖ = (n : ℝ) ^ c * |ε n| := by simp
      _ ≤ (n : ℝ) ^ c * (1 / (n : ℝ) ^ (c + 1)) := by gcongr
      _ = (n : ℝ)⁻¹ := by rw [pow_succ]; field_simp

theorem Negligible.abs_le_inv_pow {ε : ℕ → ℝ} (h : Negligible ε) (c : ℕ) : ∀ᶠ n in atTop, |ε n| ≤ 1 / (n : ℝ) ^ c :=
  negligible_def.1 h c

/-- The claim gets weaker when the size falls or the advantage grows. -/
def Monotonic (P : ℕ → ℕ → ℝ → Prop) : Prop := ∀ ⦃n S S' ε ε'⦄, P n S ε → S' ≤ S → ε ≤ ε' → P n S' ε'

theorem Monotonic.and (hP : Monotonic P) (hQ : Monotonic Q) : Monotonic fun n S ε => P n S ε ∧ Q n S ε :=
  fun _ _ _ _ _ h hS hε => ⟨hP h.1 hS hε, hQ h.2 hS hε⟩

theorem Monotonic.comp (hP : Monotonic P) (k : ℕ → ℕ) : Monotonic fun n => P (k n) := fun _ _ _ _ _ h => hP h

theorem monotonic_le (δ : ℕ → ℝ) : Monotonic fun n _ ε => δ n ≤ ε := fun _ _ _ _ _ h _ hε => h.trans hε

theorem one_div_natCast_le {S T : ℕ} (hS : 0 < S) (h : S ≤ T) : (1 / T : ℝ) ≤ 1 / S :=
  one_div_le_one_div_of_le (Nat.cast_pos.2 hS) (Nat.cast_le.2 h)

theorem Monotonic.of_le (hP : Monotonic P) {n S T : ℕ} (h : P n T (1 / T)) (hS : 0 < S) (le : S ≤ T) : P n S (1 / S) :=
  hP h le (one_div_natCast_le hS le)

theorem AtSize.of_le {S T : ℕ → ℕ} (h : AtSize T P) (hP : Monotonic P) (le : ∀ᶠ n in atTop, 0 < S n ∧ S n ≤ T n) :
    AtSize S P := by
  filter_upwards [h, le] with n h le using hP.of_le h le.1 le.2

/-- `P` gives `Q` with a polynomial loss: security of `Q` at size `S` follows from that of `P` at size `poly(S, n)`. -/
def Reduces (P Q : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∃ c : ℕ, ∀ᶠ n in atTop, ∀ S T : ℕ, 0 < S → max S n ^ c ≤ T → P n T (1 / T) → Q n S (1 / S)

/-- The usual way to prove a reduction. -/
theorem Reduces.intro (hP : Monotonic P) (hQ : Monotonic Q) (c : ℕ)
    (h : ∀ᶠ n in atTop, ∀ S ≥ n, P n (S ^ c) (1 / (S : ℝ) ^ c) → Q n S (1 / S)) : Reduces P Q := by
  refine ⟨c, h.mono fun n h S T hS hT secure => hQ.of_le (h _ (le_max_right S n) ?_) hS (le_max_left S n)⟩
  have := hP.of_le secure (Nat.pow_pos (lt_max_of_lt_left hS)) hT
  rwa [Nat.cast_pow] at this

theorem Reduces.of_imp (hP : Monotonic P) (h : ∀ᶠ n in atTop, ∀ S ε, P n S ε → Q n S ε) : Reduces P Q :=
  ⟨1, h.mono fun n h S T hS hT secure => h _ _ (hP.of_le secure hS ((le_max_left S n).trans (by simpa using hT)))⟩

theorem Reduces.trans (h : Reduces P Q) (h' : Reduces Q R) : Reduces P R := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine ⟨(d + 1) * c, ?_⟩
  filter_upwards [hc, hd] with n hc hd S T hS hT secure
  have pos : 0 < max S n := lt_max_of_lt_left hS
  refine hd S (max S n ^ (d + 1)) hS (Nat.pow_le_pow_right pos d.le_succ) (hc _ T (Nat.pow_pos pos) ?_ secure)
  rwa [max_eq_left ((le_max_right S n).trans (Nat.le_self_pow d.succ_ne_zero _)), ← pow_mul]

theorem Reduces.and (h : Reduces P Q) (h' : Reduces P R) : Reduces P fun n S ε => Q n S ε ∧ R n S ε := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := h'
  refine ⟨max c d, ?_⟩
  filter_upwards [hc, hd] with n hc hd S T hS hT secure
  have pos : 0 < max S n := lt_max_of_lt_left hS
  exact ⟨hc S T hS ((Nat.pow_le_pow_right pos (le_max_left c d)).trans hT) secure,
    hd S T hS ((Nat.pow_le_pow_right pos (le_max_right c d)).trans hT) secure⟩

/-- A reduction, at polynomial sizes. -/
theorem Reduces.polynomial (h : Reduces P Q) (d : ℕ) :
    ∃ e, ∀ᶠ n in atTop, P n (n ^ e) (1 / (n ^ e : ℕ)) → Q n (n ^ d) (1 / (n ^ d : ℕ)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(d + 1) * c, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with n hc pos
  refine hc _ _ (Nat.pow_pos pos) ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (max_le (Nat.pow_le_pow_right pos d.le_succ) (Nat.le_self_pow d.succ_ne_zero n)) c

theorem Polynomially.of_reduces (h : Polynomially P) (r : Reduces P Q) : Polynomially Q := fun d => by
  obtain ⟨e, he⟩ := r.polynomial d
  exact (h e).mp he

theorem InfinitelyOften.of_reduces (h : InfinitelyOften P) (r : Reduces P Q) : InfinitelyOften Q := fun d => by
  obtain ⟨e, he⟩ := r.polynomial d
  exact (h e).mp he

theorem Polynomially.infinitelyOften (h : Polynomially P) : InfinitelyOften P := fun c => Eventually.frequently (h c)

theorem Polynomially.and (h : Polynomially P) (h' : Polynomially Q) : Polynomially fun n S ε => P n S ε ∧ Q n S ε :=
  fun c => Eventually.and (h c) (h' c)

theorem InfinitelyOften.and (h : InfinitelyOften P) (h' : Polynomially Q) :
    InfinitelyOften fun n S ε => P n S ε ∧ Q n S ε := fun c => (h c).and_eventually (h' c)

theorem Polynomially.imp (h : Polynomially P) (h' : ∀ᶠ n in atTop, ∀ S ε, P n S ε → Q n S ε) : Polynomially Q :=
  fun c => Eventually.mp (h c) (h'.mono fun _ h => h _ _)

/-! ## Subexponential security without real exponents -/

/-- A parameter that is at least a fixed root of `n` tends to infinity. -/
theorem tendsto_of_le_pow {k : ℕ → ℕ} {c : ℕ} (h : ∀ᶠ n in atTop, n ≤ k n ^ c) : Tendsto k atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h, eventually_gt_atTop (b ^ c)] with n le lt
  by_contra hb
  exact absurd (Nat.pow_le_pow_left (not_le.1 hb).le c) (not_le.2 (lt.trans_le le))

/-- Every power of `log n` is eventually at most `n`. -/
theorem eventually_exists_log (q b : ℕ) : ∀ᶠ n in atTop, ∃ l ≥ b, n ≤ 2 ^ l ∧ l ^ q ≤ n := by
  obtain ⟨l₀, small⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt q one_lt_two).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  filter_upwards [eventually_ge_atTop (2 ^ (l₀ + b))] with n hn
  have ne : n ≠ 0 := ((Nat.two_pow_pos _).trans_le hn).ne'
  have large : l₀ + b ≤ n.log2 := (Nat.le_log2 ne).2 hn
  refine ⟨n.log2 + 1, by omega, Nat.lt_log2_self.le, le_trans ?_ (Nat.log2_self_le ne)⟩
  have h := small (n.log2 + 1) (by omega)
  rw [div_lt_iff₀ (by positivity), pow_succ] at h
  exact_mod_cast (by linarith : ((n.log2 + 1 : ℕ) : ℝ) ^ q ≤ 2 ^ n.log2)

theorem Subexponentially.intro (q : ℕ) (h : ∀ᶠ n in atTop, ∀ m : ℕ, m ^ q ≤ n → P n (2 ^ m) (1 / (2 ^ m : ℕ))) :
    Subexponentially P := by
  refine ⟨((q + 1 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h pos
  have one : (1 : ℝ) ≤ (n : ℝ) ^ ((q + 1 : ℕ) : ℝ)⁻¹ := Real.one_le_rpow (by exact_mod_cast pos) (by positivity)
  refine h _ (Nat.cast_le (α := ℝ).1 ?_)
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans one)) q).trans
    ((pow_le_pow_right₀ one q.le_succ).trans (Real.rpow_inv_natCast_pow n.cast_nonneg q.succ_ne_zero).le)

theorem Subexponentially.exists_root (h : Subexponentially P) :
    ∃ q : ℕ, ∀ᶠ n in atTop, ∃ t, P n (2 ^ t) (1 / (2 ^ t : ℕ)) ∧ ∀ m : ℕ, m ^ q ≤ n → m ≤ t := by
  obtain ⟨δ, pos, h⟩ := h
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt pos
  refine ⟨q + 1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h one
  refine ⟨_, h, fun m hm => Nat.le_floor ?_⟩
  calc (m : ℝ) = ((m : ℝ) ^ (q + 1)) ^ ((q + 1 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast m.cast_nonneg q.succ_ne_zero).symm
    _ ≤ (n : ℝ) ^ ((q + 1 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by positivity)
    _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) (by simpa using hq.le)

theorem subexponentially_iff (hP : Monotonic P) :
    Subexponentially P ↔ ∃ q : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, m ^ q ≤ n → P n (2 ^ m) (1 / (2 ^ m : ℕ)) := by
  refine ⟨fun h => h.exists_root.imp fun q h => h.mono ?_, fun ⟨q, h⟩ => .intro q h⟩
  exact fun n ⟨t, secure, le⟩ m hm => hP.of_le secure (Nat.two_pow_pos m) (Nat.pow_le_pow_right two_pos (le m hm))

theorem Subexponentially.of_reduces (h : Subexponentially P) (r : Reduces P Q) : Subexponentially Q := by
  obtain ⟨q, hq⟩ := h.exists_root
  obtain ⟨c, hc⟩ := r
  refine .intro (2 * q) ?_
  filter_upwards [hq, hc, eventually_exists_log (2 * q) c] with n ⟨t, secure, le⟩ hc ⟨l, hl, above, below⟩ m hm
  have small : max m l ^ (2 * q) ≤ n := by rcases le_total m l with h | h <;> simpa [h]
  have enough : max m l * c ≤ t := le _ <| le_trans (by
    rw [pow_mul, pow_two]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hl.le.trans (le_max_right m l))) q) small
  refine hc _ _ (Nat.two_pow_pos m) (le_trans ?_ (Nat.pow_le_pow_right two_pos enough)) secure
  rw [pow_mul]
  exact Nat.pow_le_pow_left (max_le (Nat.pow_le_pow_right two_pos (le_max_left m l))
    (above.trans (Nat.pow_le_pow_right two_pos (le_max_right m l)))) c

theorem Subexponentially.polynomially (h : Subexponentially P) (hP : Monotonic P) : Polynomially P := fun c => by
  obtain ⟨q, hq⟩ := (subexponentially_iff hP).1 h
  filter_upwards [hq, eventually_exists_log (2 * q) c, eventually_gt_atTop 0] with n hq ⟨l, hl, above, below⟩ pos
  refine hP.of_le (hq (l * l) (by rwa [← pow_two, ← pow_mul])) (Nat.pow_pos pos) ?_
  rw [pow_mul]
  exact (Nat.pow_le_pow_right pos hl).trans (Nat.pow_le_pow_left above l)

/-! ## One proof for both levels -/

/-- What polynomial and subexponential security have in common. -/
class Level.IsStandard (L : Level) : Prop where
  /-- A polynomial loss does no harm. -/
  of_reduces : ∀ {P Q}, L P → Reduces P Q → L Q
  /-- Two claims can be used together. -/
  and : ∀ {P Q}, L P → L Q → Monotonic P → Monotonic Q → L fun n S ε => P n S ε ∧ Q n S ε
  /-- The security parameter `n` may be replaced by any `k n ≥ n ^ Ω(1)`. -/
  comp : ∀ {P} {k : ℕ → ℕ} {c : ℕ}, L P → Monotonic P → (∀ᶠ n in atTop, n ≤ k n ^ c) → L fun n => P (k n)
  /-- Exponential security is enough. -/
  of_exponential : ∀ {P}, AtSize (2 ^ ·) P → Monotonic P → L P
  /-- Polynomial security follows. -/
  polynomially : ∀ {P}, L P → Monotonic P → Polynomially P

namespace Level
export IsStandard (of_reduces and comp of_exponential polynomially)
end Level

instance : Level.IsStandard Subexponentially where
  of_reduces := Subexponentially.of_reduces
  and h h' hP hQ := by
    obtain ⟨q, hq⟩ := (subexponentially_iff hP).1 h
    obtain ⟨r, hr⟩ := (subexponentially_iff hQ).1 h'
    refine .intro (q + r) ?_
    filter_upwards [hq, hr, eventually_ge_atTop 1] with n hq hr one m hm
    have le {a : ℕ} (ha : a ≤ q + r) : m ^ a ≤ n := by
      rcases m.eq_zero_or_pos with rfl | pos
      · exact le_trans (by cases a <;> simp) one
      · exact (Nat.pow_le_pow_right pos ha).trans hm
    exact ⟨hq m (le (by omega)), hr m (le (by omega))⟩
  comp {_ k c} h hP large := by
    obtain ⟨q, hq⟩ := (subexponentially_iff hP).1 h
    refine .intro (q * (c + 1)) ?_
    filter_upwards [(tendsto_of_le_pow large).eventually (hq.and (eventually_gt_atTop 0)), large] with n hq large m hm
    rw [pow_mul] at hm
    exact hq.1 m ((Nat.pow_le_pow_iff_left c.succ_ne_zero).1 (hm.trans (large.trans (Nat.pow_le_pow_right hq.2 c.le_succ))))
  of_exponential h _ := ⟨1, one_pos, by simpa using h⟩
  polynomially := Subexponentially.polynomially

instance : Level.IsStandard Polynomially where
  of_reduces := Polynomially.of_reduces
  and h h' _ _ := h.and h'
  comp {_ k c} h hP large d := by
    filter_upwards [(tendsto_of_le_pow large).eventually (h (c * d)), large, eventually_gt_atTop 0] with n h large pos
    exact hP.of_le h (Nat.pow_pos pos) ((Nat.pow_le_pow_left large d).trans (pow_mul ..).ge)
  of_exponential h hP := Subexponentially.polynomially (Level.of_exponential h hP) hP
  polynomially h _ := h

namespace Level
variable {L : Level} [L.IsStandard]

theorem imp (h : L P) (hP : Monotonic P) (h' : ∀ᶠ n in atTop, ∀ S ε, P n S ε → Q n S ε) : L Q :=
  of_reduces h (.of_imp hP h')

/-- A reduction may assume that the size `S` is far below `2 ^ n`, so that exponentially small errors do no harm. -/
theorem reduce (h : L P) (hP : Monotonic P) (hQ : Monotonic Q) (c : ℕ)
    (r : ∀ᶠ n in atTop, ∀ S ≥ n, S ^ c ≤ 2 ^ n → P n (S ^ c) (1 / (S : ℝ) ^ c) → Q n S (1 / S)) : L Q := by
  have mono : Monotonic fun n S _ => S ≤ 2 ^ n := fun _ _ _ _ _ h le _ => le.trans h
  exact of_reduces (Level.and h (of_exponential (.of_forall fun _ => le_rfl) mono) hP mono)
    (.intro (hP.and mono) hQ c (r.mono fun _ r S hS h => r S hS h.2 h.1))

/-- An exponentially small error is small enough. -/
theorem of_le_inv_two_pow {δ : ℕ → ℝ} (h : ∀ᶠ n in atTop, δ n ≤ 1 / 2 ^ n) : L fun n _ ε => δ n ≤ ε :=
  of_exponential (h.mono fun _ h => by simpa using h) (monotonic_le δ)

end Level
end Cryptography
