import ShortCollisions.Selection.OneHole

/-!
# Putting the holes at the favourites

The holes are public and independent of the oracle, so they rarely fall on the selector's favourite answers. But when they do, Bob
wins so much that his expected capital is large. To see this, make the answer at position `i` a hole `1 + u i` times as often. By
Gibbs' inequality each such hole costs `ln (1 + u i)`, and that is less than it saves if `u i` is well below `g / b`.
-/

noncomputable section
namespace ShortCollisions.Selection
open Real Fintype

variable {Ω Q R V X ι I : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype ι]
  [Fintype I] {M : Model Ω Q R V}

namespace Table
variable (tb : Table M X) (E : Exploration M I) (F : Ω) (u : I → ℝ)

/-- A function of the positions, moved to the entries that are first read there. It is zero on the other entries. -/
def spread (x : X) : ℝ := ∑ i, ind (E.New F i ∧ tb.entry F (E.query F i) = x) * u i

theorem spread_entry {i : I} (new : E.New F i) : tb.spread E F u (tb.entry F (E.query F i)) = u i := by
  rw [spread, Finset.sum_eq_single i (fun j _ ne => ?_) (by simp), ind_of ⟨new, rfl⟩, one_mul]
  refine mul_eq_zero_of_left (ind_of_not fun ⟨new', e⟩ => ?_) _
  rcases lt_trichotomy (E.rank j) (E.rank i) with lt | eq | gt
  exacts [new j lt ((tb.entry_eq_iff _ _ _).1 e), ne (E.rank_injective eq), new' i gt ((tb.entry_eq_iff _ _ _).1 e.symm)]

theorem spread_cases (x : X) : (∃ i, E.New F i ∧ tb.entry F (E.query F i) = x) ∨ ∀ u, tb.spread E F u x = 0 :=
  (em _).imp_right fun h _ => Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (ind_of_not fun hi => h ⟨i, hi⟩) _

theorem sum_spread [Fintype X] (φ : X → ℝ → ℝ) (zero : ∀ x, φ x 0 = 0) :
    ∑ x, φ x (tb.spread E F u x) = ∑ i, ind (E.New F i) * φ (tb.entry F (E.query F i)) (u i) := by
  classical
  have each (x : X) : φ x (tb.spread E F u x) = tb.spread E F (fun i => φ x (u i)) x := by
    rcases tb.spread_cases E F x with ⟨i, new, rfl⟩ | h
    · rw [tb.spread_entry E F _ new, tb.spread_entry E F _ new]
    · rw [h, h, zero]
  rw [Finset.sum_congr rfl fun x _ => each x]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  by_cases new : E.New F i <;> simp [new, ind_eq_ite]

variable (sel : Selector Q R ι) (T : ℕ) (early : I → Prop)

/-- The preference for the answer at an early position whose edge has weight at most `θ`, and zero elsewhere. -/
def merit (θ : ℝ) (i : I) : ℝ :=
  ind (early i ∧ tb.weight sel T F (tb.entry F (E.query F i)) ≤ θ) * M.preference sel T F (M.vertex (E.answer F i))

/-- The logarithm of Bob's capital, after he has bet his guess on every hole that is first read at an early position. -/
def earnings {k : ℕ} (b : ℝ) (z : X → Bool) (ys : Fin k → ι → R) : ℝ :=
  ∑ i, ind ((early i ∧ E.New F i) ∧ z (tb.entry F (E.query F i))) *
    tb.profit E T (tb.heard sel T z ys F) (tb.bobsGuess sel T b z ys F) F i

end Table

/-- Saving less cost, for a hole that is `1 + u` times as likely as the others. -/
theorem net_saving {u g : ℝ} (nonneg : 0 ≤ u) (modest : 2 ^ 30 * u ≤ g) : u - 39 ≤ (1 + u) * (log (1 + g) - 18 - log (1 + u)) := by
  rcases le_total u 1 with small | large
  · have : log (1 + u) ≤ log (1 + g) := log_le_log (by positivity) (by linarith)
    nlinarith
  · have : log (2 ^ 29 * (1 + u)) ≤ log (1 + g) := log_le_log (by positivity) (by linarith)
    rw [log_mul (by positivity) (by positivity), log_pow] at this
    push_cast at this
    have gap : 1 ≤ log (1 + g) - 18 - log (1 + u) := by linarith [log_two_gt_d9]
    nlinarith

variable [Fintype X] {tb : Table M X} {T k : ℕ} {L θ b ρ U : ℝ} (setting : Setting tb ι I T L)
  (plan : Plan (card ι) (card V) T L θ b k) (sel : Selector Q R ι) (E : Exploration M I) (early : I → Prop)
include setting plan

/-- For a uniform oracle, Bob's expected capital is at most one. -/
theorem expTail_earnings (z : X → Bool) (ys : Fin k → ι → R) : ExpTail fun F => tb.earnings E F sel T early b z ys :=
  Table.gambling (fun _ => one_le_guess _) (bobsGuess_le setting plan sel z ys) (fun _ _ => Table.bobsGuess_congr)
    fun F F' i agree same => by
      have := (agree.mono (A' := (z · = false)) fun _ => .inl).entry_iff (E.query F i)
      rw [same.new_iff le_rfl, same.query_eq le_rfl]
      exact and_congr_right' (by simpa using this.not)

/-- **For an oracle whose answers the selector favours, it is exponentially large.** -/
theorem le_ex_exp_earnings (F : Ω) {u : I → ℝ} (nonneg : ∀ i, 0 ≤ u i) (modest : ∀ i, 2 ^ 30 * u i * b ≤ tb.merit E F sel T early θ i)
    (total : ∑ i, ind (E.New F i) * u i = U) (hθ : 0 ≤ θ) (pos : 0 < ρ) (dense : 1 ≤ ρ * T) (sparse : ρ ≤ 1 / 2)
    (proper : ∀ i, ρ * u i ≤ 1 / 2) (room : ρ * U + 1 ≤ ρ * card V) (short : 3 * L * (ρ * T + ρ * U * θ + 2) + 1 ≤ b) :
    exp (ρ * (U - 39 * count early)) ≤
      (holes fun _ : X => ρ).ex fun z => ((unif (ι → R)).iid (Fin k)).ex fun ys => exp (tb.earnings E F sel T early b z ys) := by
  classical
  have hb : 0 < b := one_pos.trans_le plan.one_le
  let e (i : I) : X := tb.entry F (E.query F i)
  let w := tb.weight sel T F
  let p (x : X) : ℝ := ρ + ρ * tb.spread E F u x
  have range (x) : ρ ≤ p x ∧ p x ≤ 1 := by
    rcases tb.spread_cases E F x with ⟨i, new, rfl⟩ | h
    · simp only [p, tb.spread_entry E F u new]; constructor <;> linarith [proper i, mul_nonneg pos.le (nonneg i)]
    · simp only [p, h]; constructor <;> linarith
  have h0 (x) : 0 ≤ p x := pos.le.trans (range x).1
  have untilted (i) (h : ¬(early i ∧ w (e i) ≤ θ)) : u i = 0 := by
    have := modest i
    rw [Table.merit, ind_of_not h, zero_mul] at this
    exact le_antisymm (by nlinarith) (nonneg i)
  -- The holes that tilting adds are few, and light.
  have added : ∑ x, (p x - ρ) = ρ * U := by
    simp only [p, add_sub_cancel_left, ← Finset.mul_sum, tb.sum_spread E F u (fun _ t => t) fun _ => rfl, total]
  have weight : ∑ x, p x * w x ≤ ρ * T + ρ * U * θ := by
    simp only [p, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (tb.sum_weight_le sel T F) pos.le) (mul_le_mul_of_nonneg_left ?_ pos.le)
    rw [tb.sum_spread E F u (fun x t => t * w x) fun _ => zero_mul _, ← total, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (ind_mul_le_ind_mul (y := u i * θ) fun _ => ?_).trans (mul_assoc _ _ _).ge
    by_cases light : w (e i) ≤ θ
    · exact mul_le_mul_of_nonneg_left light (nonneg i)
    · simp [untilted i fun h => light h.2]
  have one_more (x : X) (f : X → ℝ) (hf : 0 ≤ f x) : ∑ y, Function.update p x 1 y * f y ≤ ∑ y, p y * f y + f x := by
    refine (Finset.sum_le_sum (g := fun y => p y * f y + if y = x then f x else 0) fun y _ => ?_).trans
      (by simp [Finset.sum_add_distrib])
    by_cases h : y = x
    · simpa [h] using mul_nonneg (h0 x) hf
    · simp [h]
  -- By Gibbs' inequality it is enough that the savings on the tilted holes exceed the cost of tilting, position by position.
  refine le_trans (exp_le_exp.2 ?_) ((gibbs h0 (fun x => (range x).2) pos (fun x => (range x).1)
    fun z => ((unif (ι → R)).iid (Fin k)).ex (tb.earnings E F sel T early b z)).trans (Law.ex_mono _ fun z => Law.jensen_exp _ _))
  have cost := tb.sum_spread E F u (fun _ t => (ρ + ρ * t) * log ((ρ + ρ * t) / ρ)) fun _ => by simp
  unfold Table.earnings
  simp only [Law.ex_sum, ind_and (_ ∧ _), mul_assoc (ind _), Law.ex_const_mul, ex_ind_hole h0 fun x => (range x).2]
  rw [cost, ← total, count, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases new : E.New F i
  swap
  · simp only [new, and_false, ind_false]; nlinarith [ind_nonneg (early i)]
  by_cases hi : early i
  swap
  · simp [hi, untilted i fun h => hi h.1]
  -- Given that this entry is a hole, Bob saves about `ln (g / b)` on it.
  have saving := le_ex_profit setting plan sel E new (p := Function.update p (e i) 1) dense
    (fun x => by rw [Function.update_apply]; split_ifs; exacts [by linarith, (range x).1])
    (fun x => by rw [Function.update_apply]; split_ifs; exacts [le_rfl, (range x).2])
    (by have := one_more (e i) (fun _ => 1) zero_le_one
        simp only [mul_one] at this
        rw [Finset.sum_sub_distrib] at added ⊢
        linarith)
    (Function.update_self _ _ _) pos
    (by have := one_more (e i) w (Law.pr_nonneg _ _)
        have light : w (e i) ≤ 1 := Law.pr_le_one _ _
        exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith [setting.one_le])) le_rfl) short)
  have net := net_saving (nonneg i) ((le_div_iff₀ hb).2 (modest i))
  have merit : log (1 + tb.merit E F sel T early θ i / b) =
      ind (tb.weight sel T F (tb.entry F (E.query F i)) ≤ θ) * log (1 + M.preference sel T F (M.vertex (E.answer F i)) / b) := by
    by_cases light : tb.weight sel T F (tb.entry F (E.query F i)) ≤ θ <;> simp [Table.merit, hi, light]
  rw [← merit] at saving
  have here : p (tb.entry F (E.query F i)) = ρ * (1 + u i) := by simp only [p, tb.spread_entry E F u new]; ring
  rw [ind_of new, ind_of hi, ind_of (And.intro hi new), here, show (ρ + ρ * u i) / ρ = 1 + u i by field_simp]
  have scaled := mul_le_mul_of_nonneg_left saving (show 0 ≤ ρ * (1 + u i) from here ▸ h0 _)
  linarith [mul_le_mul_of_nonneg_left net pos.le]

end ShortCollisions.Selection
