import SecretSBoxes.Exponents
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.GrowthTactic

/-!
# Waiting for collisions

Both puzzles become easy when enough pairs of samples collide: in the tag and all but two words of the message, or in a column
of the ciphertext. This is the birthday bound behind both thresholds. Its failure probability is small enough for a union bound
over all wrong guesses.

Each sample has a uniform class and a value. Within every class, the value differs from any fixed one with probability at
least `δ`. We wait for two samples with the same class and different values.

Reveal the samples one at a time, and note a value for each class that appears. While fewer than `t` classes have
appeared, a sample adds one with probability at least 1/2. From then on, each sample contradicts the notes with probability
at least `δ t / |C|`.
-/

namespace SecretSBoxes
open Filter Finset Real

/-! ## Counting collisions -/

/-- We can expect `θ` collisions among `m` samples: set `4 t` samples aside to collect `t` classes, and let the others collide
with these. -/
def ManyCollisions (classes m : ℕ) (θ : ℝ) : Prop := ∃ t : ℕ, 4 * t ≤ classes ∧ θ ≤ t * (m - 4 * t) / classes

theorem ManyCollisions.le_samples {classes m : ℕ} {θ : ℝ} : ManyCollisions classes m θ → θ ≤ m
  | ⟨t, quarter, many⟩ => many.trans <| div_le_of_le_mul₀ (by positivity) (by positivity) <| by
    have : (t : ℝ) ≤ classes := Nat.cast_le.2 (by omega)
    linarith [mul_le_mul_of_nonneg_left this m.cast_nonneg, mul_self_nonneg (t : ℝ)]

/-- `N ^ ρ` samples in `N ^ k` classes collide about `N ^ (2 ρ - k)` times. For `ρ > (k + 1)/2` this exceeds `N` by a power
of `N`. -/
theorem many_collisions {k : ℕ} {ρ : ℝ} (pos : 0 < k) (many : (k + 1) / 2 < ρ) (c : ℕ) : ∃ ε > (0 : ℝ),
    ∀ᶠ w in atTop, ManyCollisions (N w ^ k) ⌊(N w : ℝ) ^ ρ⌋₊ (c * N w * (N w : ℝ) ^ ε) := by
  have one_le : (1 : ℝ) ≤ k := Nat.one_le_cast.2 pos
  -- We collect `N ^ a` classes, and keep `c N ^ b` samples to collide with them.
  obtain ⟨a, above, below⟩ : ∃ a, max 0 (k + 1 - ρ) < a ∧ a < (k + 1) / 2 :=
    exists_between (max_lt (by linarith) (by linarith))
  obtain ⟨a_pos, a_large⟩ := max_lt_iff.1 above
  obtain ⟨b, b_large, b_lt⟩ := exists_between (by linarith : k + 1 - a < ρ)
  have a_lt : a < k := by linarith
  have a_lt_b : a < b := by linarith
  have quarter : ∀ᶠ n : ℕ in atTop, 4 * (⌈(n : ℝ) ^ a⌉₊ : ℝ) ≤ (n : ℝ) ^ (k : ℝ) := by growth
  have room : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ b + 4 * ⌈(n : ℝ) ^ a⌉₊ ≤ ⌊(n : ℝ) ^ ρ⌋₊ := by growth
  obtain ⟨ε, ε_pos, exponent⟩ : ∃ ε > 0, a + b = k + 1 + ε := ⟨a + b - (k + 1), by linarith, by ring⟩
  refine ⟨ε, ε_pos, ?_⟩
  filter_upwards [for_large_N quarter, for_large_N room] with w quarter room
  have N_pos := one_pos.trans_le (one_le_N w)
  have product : (N w : ℝ) ^ a * (N w : ℝ) ^ b = N w ^ k * N w * (N w : ℝ) ^ ε := by
    rw [← rpow_add N_pos, exponent, rpow_add N_pos, rpow_add N_pos, rpow_natCast, rpow_one]
  rw [rpow_natCast] at quarter
  refine ⟨⌈(N w : ℝ) ^ a⌉₊, by exact_mod_cast quarter, ?_⟩
  rw [Nat.cast_pow (N w), le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ (mul_le_mul (Nat.le_ceil _) (le_sub_iff_add_le.2 room) (by positivity) (by positivity))
  linear_combination -c * product

/-! ## A collision with different values -/

variable {X C B : Type} [Fintype C] {μ : Law X} {cls : X → C} {value : X → B} {δ : ℝ} {t : ℕ}

/-- The values of the samples are a function of their classes, and this function agrees with `notes` on `seen`. -/
private def Fits (cls : X → C) (value : X → B) (seen : Finset C) (notes : C → B) {m : ℕ} (x : Fin m → X) : Prop :=
  ∃ g : C → B, (∀ c ∈ seen, g c = notes c) ∧ ∀ i, value (x i) = g (cls (x i))

/-- The mean of a function that is at most `b`, and is smaller by the fraction `θ` on an event. -/
private theorem ex_le_of_saving {φ : X → ℝ} {b β : ℝ} (E : X → Prop) (θ : ℝ) (nonneg : 0 ≤ b) (always : ∀ x, φ x ≤ b)
    (saves : ∀ x, E x → φ x ≤ (1 - θ) * b) (likely : β ≤ θ * μ.pr E) : μ.ex φ ≤ exp (-β) * b := by
  classical
  calc μ.ex φ ≤ μ.ex fun x => if E x then (1 - θ) * b else b :=
        Law.ex_mono _ fun x => by split_ifs with h; exacts [saves x h, always x]
    _ = (1 - θ * μ.pr E) * b := by rw [Law.ex_ite]; ring
    _ ≤ exp (-β) * b := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-β)]) nonneg

private theorem le_pr_mem {E : X → Prop} {p : ℝ} (s : Finset C) (each : ∀ c ∈ s, p ≤ μ.pr fun x => cls x = c ∧ E x) :
    #s * p ≤ μ.pr E := by
  rw [μ.pr_eq_sum_fiber E cls, ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum each).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => μ.pr_nonneg _)

variable (uniform : ∀ c, μ.pr (cls · = c) = 1 / Fintype.card C) (nonneg : 0 ≤ δ)
  (varies : ∀ c b, δ / Fintype.card C ≤ μ.pr fun x => cls x = c ∧ value x ≠ b) (quarter : 4 * t ≤ Fintype.card C)
include uniform nonneg varies quarter

/-- The induction. Each class that remains to be collected is charged four samples. -/
private theorem pr_fits_le (m : ℕ) (seen : Finset C) (notes : C → B) :
    (μ.iid (Fin m)).pr (Fits cls value seen notes) ≤ exp (-(t * (δ / Fintype.card C) * (m - 4 * (t - #seen : ℕ)))) := by
  classical
  obtain ⟨x₀⟩ := μ.nonempty
  have total : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨cls x₀⟩)
  have small : 4 * (t * (δ / Fintype.card C)) ≤ 1 :=
    calc _ ≤ 4 * (t * (1 / Fintype.card C : ℝ)) := by
          have := (varies (cls x₀) (value x₀)).trans ((μ.pr_mono fun _ h => h.1).trans_eq (uniform _))
          nlinarith [t.cast_nonneg (α := ℝ)]
      _ ≤ 1 := by rw [← mul_assoc, mul_one_div, div_le_one total]; exact_mod_cast quarter
  set β : ℝ := t * (δ / Fintype.card C)
  have β_nonneg : 0 ≤ β := by positivity
  induction m generalizing seen notes with
  | zero =>
    refine (Law.pr_le_one _ _).trans (one_le_exp ?_)
    rw [Nat.cast_zero, zero_sub, mul_neg, neg_neg]
    positivity
  | succ m ih =>
    set b := exp (-(β * (m - 4 * (t - #seen : ℕ))))
    let rest a := (μ.iid (Fin m)).pr fun x => Fits cls value seen notes (Fin.cons a x)
    have always a : rest a ≤ b := (Law.pr_mono _ fun x ⟨g, noted, fits⟩ => ⟨g, noted, fun i => fits i.succ⟩).trans (ih _ _)
    suffices μ.ex rest ≤ exp (-β) * b by
      rw [Law.iid, Law.pi_finCons]
      exact this.trans_eq (by rw [← exp_add]; congr 1; push_cast; ring)
    rcases le_or_gt t #seen with enough | few
    · -- A sample that contradicts the notes ends the wait.
      refine ex_le_of_saving (fun a => cls a ∈ seen ∧ value a ≠ notes (cls a)) 1 (exp_pos _).le always (fun a h => ?_) ?_
      · rw [sub_self, zero_mul]
        exact (Law.pr_eq_zero _ fun x ⟨g, noted, fits⟩ => h.2 ((fits 0).trans (noted _ h.1))).le
      · rw [one_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 enough) (by positivity)).trans <| le_pr_mem seen fun c mem =>
          (varies c (notes c)).trans (μ.pr_mono fun a ⟨same, differs⟩ => ⟨same, same ▸ ⟨mem, differs⟩⟩)
    · -- A sample of a new class makes progress.
      have likely : 1 ≤ 2 * μ.pr (cls · ∉ seen) := by
        have := card_add_card_compl seen
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_pr_mem seenᶜ fun c mem =>
          (uniform c).ge.trans (μ.pr_mono fun a same => ⟨same, same ▸ mem_compl.1 mem⟩)) zero_le_two)
        rw [← mul_assoc, mul_one_div, one_le_div total]
        exact_mod_cast (by omega : Fintype.card C ≤ 2 * #seenᶜ)
      refine ex_le_of_saving (cls · ∉ seen) (2 * β) (exp_pos _).le always (fun a new => ?_) (by nlinarith)
      have fewer : t - #seen = t - #(insert (cls a) seen) + 1 := by rw [card_insert_of_notMem new]; omega
      calc rest a ≤ (μ.iid (Fin m)).pr (Fits cls value (insert (cls a) seen) fun c => if c ∈ seen then notes c else value a) :=
            Law.pr_mono _ fun x ⟨g, noted, fits⟩ =>
              have first : value a = g (cls a) := fits 0
              ⟨g, fun c mem => by rcases mem_insert.1 mem with rfl | old <;> simp [*], fun i => fits i.succ⟩
        _ ≤ exp (-(4 * β)) * b := (ih _ _).trans_eq (by rw [← exp_add, fewer]; congr 1; push_cast; ring)
        _ ≤ (1 - 2 * β) * b := mul_le_mul_of_nonneg_right
            ((exp_neg_le_one_sub_half (by positivity) small).trans_eq (by ring)) (exp_pos _).le

omit quarter in
/-- **The birthday bound:** the probability that samples of the same class always have the same value. -/
theorem ManyCollisions.pr_no_refutation {m : ℕ} {θ : ℝ} (many : ManyCollisions (Fintype.card C) m θ) :
    ((μ.iid (Fin m)).pr fun x => ∀ i j, cls (x i) = cls (x j) → value (x i) = value (x j)) ≤ exp (-(δ * θ)) := by
  obtain ⟨t, quarter, many⟩ := many
  obtain ⟨x₀⟩ := μ.nonempty
  refine ((Law.pr_mono _ fun x agree => ?_).trans
    (pr_fits_le uniform nonneg varies quarter m ∅ fun _ => value x₀)).trans (exp_le_exp.2 (neg_le_neg ?_))
  · have : Nonempty B := ⟨value x₀⟩
    obtain ⟨g, factors⟩ := (Function.factorsThrough_iff (f := cls ∘ x) (value ∘ x)).1 agree
    exact ⟨g, by simp, congrFun factors⟩
  · rw [card_empty, Nat.sub_zero]
    exact (mul_le_mul_of_nonneg_left many nonneg).trans_eq (by ring)

end SecretSBoxes
