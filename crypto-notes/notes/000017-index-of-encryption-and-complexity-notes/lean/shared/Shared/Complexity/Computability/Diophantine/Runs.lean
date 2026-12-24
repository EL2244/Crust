import Shared.Complexity.Computability.Collatz
import Shared.Complexity.Computability.Diophantine.Masks

/-!
# The runs of a Collatz-like map are Diophantine

Following Jones and Matiyasevich, a whole run is written in the digits of a few numbers, to a large base. For each residue
`r`, a number `E` marks the times at which `r` occurs, and a number `X` holds the quotients at these times. One linear
equation then says that each step leads to the next.
-/

namespace Complexity.Diophantine

open Dioph (DiophFn)

/-- Sums over the first `r` residues: `marks` of the numbers `E`, `before` of the values before a step and `after` of the
values after it. Here `O` has a digit 1 for each time, and `W` masks a quotient. -/
def Sums (m : ℕ) (a g : ℕ → ℕ) (O W : ℕ) : (r marks before after : ℕ) → Prop
  | 0, e, s, s' => e = 0 ∧ s = 0 ∧ s' = 0
  | r + 1, e, s, s' => ∃ E X e₀ s₀ s₀', Sums m a g O W r e₀ s₀ s₀' ∧ Masked E O ∧ Masked X (W * E) ∧
      e = e₀ + E ∧ s = s₀ + (m * X + r * E) ∧ s' = s₀' + (a r * X + g r * E)

variable {m : ℕ} {a g : ℕ → ℕ} {O W r e s s' c : ℕ}

theorem dioph_sums {α : Type} {O W e s s' : (α → ℕ) → ℕ} (hO : DiophFn O) (hW : DiophFn W) (he : DiophFn e)
    (hs : DiophFn s) (hs' : DiophFn s') : Dioph {v | Sums m a g (O v) (W v) r (e v) (s v) (s' v)} := by
  induction r generalizing α with
  | zero => simp only [Sums]; diophantine []
  | succ r ih =>
    simp only [Sums]
    diophantine [ih, dioph_masked, diophFn_rename hO, diophFn_rename hW, diophFn_rename he, diophFn_rename hs,
      diophFn_rename hs']

theorem Sums.skip (h : Sums m a g O W r e s s') : Sums m a g O W (r + 1) e s s' :=
  ⟨0, 0, _, _, _, h, masked_zero _, masked_zero _, rfl, rfl, rfl⟩

theorem sums_zero : ∀ r, Sums m a g O W r 0 0 0
  | 0 => ⟨rfl, rfl, rfl⟩
  | r + 1 => (sums_zero r).skip

/-- A single step. -/
theorem sums_step {i x : ℕ} (lt : i < r) (hx : Masked x W) : Sums m a g 1 W r 1 (m * x + i) (a i * x + g i) := by
  induction lt with
  | refl => exact ⟨1, x, 0, 0, 0, sums_zero i, fun _ h => h, by simpa using hx, by simp⟩
  | step _ ih => exact ih.skip

theorem Sums.cases (h : Sums m a g O W r e s s') : e ≤ r * O ∧ (e = 0 → s = 0 ∧ s' = 0) ∧
    (e = 1 → ∃ i < r, ∃ x ≤ W, s = m * x + i ∧ s' = a i * x + g i) := by
  induction r generalizing e s s' with
  | zero => obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | succ r ih =>
    obtain ⟨E, X, e, s, s', h, hE, hX, rfl, rfl, rfl⟩ := h
    obtain ⟨le, zero, one⟩ := ih h
    have small := hX.le
    refine ⟨by rw [Nat.succ_mul]; exact Nat.add_le_add le hE.le, fun h => ?_, fun h => ?_⟩
    · obtain rfl : E = 0 := by omega
      obtain rfl : X = 0 := by omega
      exact zero h
    · obtain rfl | rfl : E = 0 ∨ E = 1 := by omega
      · obtain rfl : X = 0 := by omega
        exact (one h).imp fun i h => ⟨by omega, h.2⟩
      · exact ⟨r, r.lt_succ_self, X, by omega, by simp [zero (by omega)]⟩

/-- Putting a step in front of a run. -/
theorem Sums.join {d t t' : ℕ} (h : Sums m a g O W r e s s') (h' : Sums m a g 1 W r d t t') (lt : W + 1 < 2 ^ c) :
    Sums m a g (2 ^ c * O + 1) W r (2 ^ c * e + d) (2 ^ c * s + t) (2 ^ c * s' + t') := by
  induction r generalizing e s s' d t t' with
  | zero => obtain ⟨rfl, rfl, rfl⟩ := h; simpa [Sums] using h'
  | succ r ih =>
    obtain ⟨E, X, e, s, s', h, hE, hX, rfl, rfl, rfl⟩ := h
    obtain ⟨D, Y, d, t, t', h', hD, hY, rfl, rfl, rfl⟩ := h'
    have := hD.le
    have := hY.le
    have := Nat.mul_le_mul_left W hD.le
    refine ⟨2 ^ c * E + D, 2 ^ c * X + Y, _, _, _, ih h h', (masked_blocks (by omega) (by omega)).2 ⟨hE, hD⟩, ?_,
      by ring, by ring, by ring⟩
    rw [Nat.mul_add, Nat.mul_left_comm]
    exact (masked_blocks (by omega) (by omega)).2 ⟨hX, hY⟩

/-- Taking the first step off a run. -/
theorem Sums.split (h : Sums m a g (2 ^ c * O + 1) W r e s s') (lt : W + 1 < 2 ^ c) :
    ∃ e₁ s₁ s₁' d t t', Sums m a g O W r e₁ s₁ s₁' ∧ Sums m a g 1 W r d t t' ∧
      e = 2 ^ c * e₁ + d ∧ s = 2 ^ c * s₁ + t ∧ s' = 2 ^ c * s₁' + t' := by
  induction r generalizing e s s' with
  | zero => exact ⟨0, 0, 0, 0, 0, 0, sums_zero 0, sums_zero 0, h⟩
  | succ r ih =>
    obtain ⟨E, X, e, s, s', h, hE, hX, rfl, rfl, rfl⟩ := h
    obtain ⟨e₁, s₁, s₁', d, t, t', high, low, rfl, rfl, rfl⟩ := ih h
    obtain ⟨E, D, rfl, hE, hD⟩ := hE.split (by omega)
    have := Nat.mul_le_mul_left W hD.le
    rw [Nat.mul_add, Nat.mul_left_comm] at hX
    obtain ⟨X, Y, rfl, hX, hY⟩ := hX.split (by omega)
    exact ⟨_, _, _, _, _, _, ⟨E, X, _, _, _, high, hE, hX, rfl, rfl, rfl⟩, ⟨D, Y, _, _, _, low, hD, hY, rfl, rfl, rfl⟩,
      by ring, by ring, by ring⟩

/-- The number with `T` digits 1 to the base `B`. -/
def repunit (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => B * repunit B T + 1

theorem eq_repunit_iff {B T : ℕ} (lt : 1 < B) : O = repunit B T ↔ B ^ T + O = B * O + 1 := by
  have eq : B ^ T + repunit B T = B * repunit B T + 1 := by
    induction T with
    | zero => rfl
    | succ T ih => rw [repunit, pow_succ]; nlinarith
  refine ⟨fun h => h ▸ eq, fun h => ?_⟩
  obtain ⟨B, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  exact Nat.eq_of_mul_eq_mul_left (n := B) (by omega) (by rw [Nat.succ_mul] at h eq; omega)

theorem leads_of_sums (affine : ∀ r x, g (m * x + r) = a r * x + g r) {K : ℕ} (hK : ∀ i < m, a i ≤ K ∧ g i ≤ K)
    (hm : m < K) (lt : K * W + K + W + 1 < 2 ^ c) (T : ℕ) {n : ℕ} (small : n < 2 ^ c)
    (h : Sums m a g (repunit (2 ^ c) T) W m (repunit (2 ^ c) T) (2 ^ c * s + n) s) : g^[T] n = 0 := by
  have unique {x y d e : ℕ} (hd : d < 2 ^ c) (he : e < 2 ^ c) (h : 2 ^ c * x + d = 2 ^ c * y + e) : x = y ∧ d = e := by
    have mod : (2 ^ c * x + d) % 2 ^ c = (2 ^ c * y + e) % 2 ^ c := by rw [h]
    obtain rfl : d = e := by rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] at mod
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos c) (by omega), rfl⟩
  induction T generalizing n s with
  | zero => exact Nat.eq_zero_of_add_eq_zero_left (h.cases.2.1 rfl).1
  | succ T ih =>
    obtain ⟨e₁, s₁, s₁', d, t, t', high, low, marks, before, after⟩ := Sums.split h (by omega)
    obtain ⟨le, -, one⟩ := low.cases
    obtain ⟨rfl, rfl⟩ := unique (by omega) (by omega) marks
    obtain ⟨i, hi, x, hx, rfl, rfl⟩ := one rfl
    have := Nat.mul_le_mul hm.le hx
    have := Nat.mul_le_mul (hK i hi).1 hx
    have := (hK i hi).2
    obtain ⟨rfl, rfl⟩ := unique small (by omega) before
    rw [Function.iterate_succ_apply, affine]
    exact ih (by omega) (after ▸ high)

theorem sums_of_leads (affine : ∀ r x, g (m * x + r) = a r * x + g r) (pos : 0 < m) {w : ℕ} (hW : W + 1 = 2 ^ w)
    (lt : W + 1 < 2 ^ c) (T : ℕ) {n : ℕ} (small : ∀ t < T, g^[t] n < 2 ^ w) (h : g^[T] n = 0) :
    ∃ s, Sums m a g (repunit (2 ^ c) T) W m (repunit (2 ^ c) T) (2 ^ c * s + n) s := by
  induction T generalizing n with
  | zero =>
    obtain rfl : n = 0 := h
    exact ⟨0, sums_zero m⟩
  | succ T ih =>
    obtain ⟨s, rest⟩ := ih (n := g n) (fun t ht => small (t + 1) (by omega)) h
    have mask : Masked (n / m) W := by
      rw [show W = 2 ^ w - 1 by omega]
      exact masked_ones ((Nat.div_le_self n m).trans_lt (small 0 T.succ_pos))
    have step := sums_step (m := m) (a := a) (g := g) (Nat.mod_lt n pos) mask
    rw [← affine, Nat.div_add_mod] at step
    exact ⟨_, rest.join step lt⟩

/-- The numbers that a Collatz-like map leads to 0 form a Diophantine set. -/
theorem dioph_leads (like : IsCollatzLike g) {α : Type} {f : (α → ℕ) → ℕ} (hf : DiophFn f) :
    Dioph {v | ∃ T, g^[T] (f v) = 0} := by
  obtain ⟨m, pos, like⟩ := like
  choose a _ affine using like
  obtain ⟨K, hK, hm⟩ : ∃ K, (∀ i < m, a i ≤ K ∧ g i ≤ K) ∧ m < K :=
    ⟨(Finset.range m).sup (fun i => a i + g i) + m + 1, fun i hi => by
      have : a i + g i ≤ _ := Finset.le_sup (f := fun i => a i + g i) (Finset.mem_range.2 hi)
      omega, by omega⟩
  have h : Dioph {v | ∃ w W c T O s, W + 1 = 2 ^ w ∧ (2 ^ c) ^ T + O = 2 ^ c * O + 1 ∧
      K * W + K + W + 1 < 2 ^ c ∧ f v < 2 ^ c ∧ Sums m a g O W m O (2 ^ c * s + f v) s} := by
    diophantine [dioph_sums, diophFn_rename hf]
  refine h.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨w, W, c, T, O, s, _, hO, lt, small, h⟩
    obtain rfl := (eq_repunit_iff (by omega)).2 hO
    exact ⟨T, leads_of_sums affine hK hm lt T small h⟩
  · rintro ⟨T, leads⟩
    obtain ⟨w, small⟩ : ∃ w, ∀ t < T, g^[t] (f v) < 2 ^ w := ⟨_, fun t ht =>
      (Finset.le_sup (f := fun t => g^[t] (f v)) (Finset.mem_range.2 ht)).trans_lt Nat.lt_two_pow_self⟩
    obtain ⟨W, hW⟩ : ∃ W, W + 1 = 2 ^ w := ⟨_, Nat.sub_add_cancel (Nat.two_pow_pos w)⟩
    obtain ⟨c, lt⟩ : ∃ c, K * W + K + W + 1 + f v < 2 ^ c := ⟨_, Nat.lt_two_pow_self⟩
    obtain ⟨s, h⟩ := sums_of_leads (c := c) affine pos hW (by omega) T small leads
    exact ⟨w, W, c, T, _, s, hW, (eq_repunit_iff (by omega)).1 rfl, by omega, by omega, h⟩

end Complexity.Diophantine
