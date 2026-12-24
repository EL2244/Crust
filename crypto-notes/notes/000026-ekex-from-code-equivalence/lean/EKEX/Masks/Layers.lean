import EKEX.Masks.Distinguishers
import Shared.Probability.Events

/-! # Splitting an advantage into layers

An observer may do slightly well on most codes or very well on a few. So we cut her gap at a sequence of quantiles. Each
layer lives on the codes above the previous cut, and the Cauchy–Schwarz inequality bounds its mean. -/

noncomputable section
namespace EKEX
variable {α : Type} {μ : Law α} {Δ : α → ℝ} {q₀ q q' ε y s : ℝ}

/-- Every random variable has a quantile. -/
theorem exists_quantile (μ : Law α) (f : α → ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ a, q ≤ (μ.pr fun b => f a ≤ f b) ∧ (μ.pr fun b => f a < f b) ≤ q := by
  classical
  obtain ⟨least, mem, isLeast⟩ := μ.support.exists_min_image f μ.support_nonempty
  obtain ⟨a, ha, top⟩ := (μ.support.filter fun a => q ≤ μ.pr fun b => f a ≤ f b).exists_max_image f
    ⟨least, Finset.mem_filter.2 ⟨mem, h1.trans (Law.pr_eq_one_iff.2 isLeast).ge⟩⟩
  refine ⟨a, (Finset.mem_filter.1 ha).2, not_lt.1 fun more => ?_⟩
  obtain ⟨b, hb, above⟩ := Law.pr_pos_iff.1 (h0.trans_lt more)
  obtain ⟨next, hn, isNext⟩ := (μ.support.filter fun b => f a < f b).exists_min_image f ⟨b, Finset.mem_filter.2 ⟨hb, above⟩⟩
  rw [Finset.mem_filter] at hn
  exact not_lt.2 (top next (Finset.mem_filter.2 ⟨hn.1, more.le.trans
    (μ.pr_mono_support fun c hc h => isNext c (Finset.mem_filter.2 ⟨hc, h⟩))⟩)) hn.2

/-- A function that reaches `X` on a share `q` of the outcomes keeps a mean square of `q X²` when cut off there. -/
theorem mul_sq_le_ex_min_sq {f : α → ℝ} {X : ℝ} (h : q ≤ μ.pr fun a => X ≤ f a) :
    q * X ^ 2 ≤ μ.ex fun a => min (f a) X ^ 2 := by
  classical
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg X)).trans ?_
  rw [Law.pr_eq, ← Law.ex_mul_const]
  refine μ.ex_mono fun a => ?_
  split_ifs with reached
  · rw [min_eq_right reached, one_mul]
  · rw [zero_mul]; exact sq_nonneg _

theorem MostlySmall.start (μ : Law α) (Δ : α → ℝ) (q₀ : ℝ) : MostlySmall μ Δ q₀ q₀ 0 :=
  fun _ _ _ rare => ⟨0, le_rfl, rare, μ.ex_le_const fun _ => min_le_right _ _⟩

/-- One more layer lowers the uncontrolled share from `q` to `q'`, and adds `y √q` to the mean. -/
theorem MostlySmall.layer (below : MostlySmall μ Δ q₀ q ε) (small : SmallOrRare μ Δ q' y)
    (h0 : 0 ≤ q') (h1 : q' ≤ 1) (hy : 0 ≤ y) (hs : 0 ≤ s) (root : q ≤ s ^ 2) : MostlySmall μ Δ q₀ q' (ε + s * y) := by
  classical
  intro part nonneg le rare
  obtain ⟨X, hX, above, mean⟩ := below part nonneg le rare
  obtain ⟨c, reached, above'⟩ := exists_quantile μ part h0 h1
  refine ⟨part c, nonneg c, above', ?_⟩
  have square := small (part c) (nonneg c) (mul_sq_le_ex_min_sq (reached.trans (μ.pr_mono fun a h => h.trans (le a))))
  have indicator : (μ.ex fun a => (if X < part a then (1 : ℝ) else 0) ^ 2) ≤ s ^ 2 := by
    refine le_trans ?_ (above.trans root)
    rw [Law.pr_eq]
    exact μ.ex_mono fun a => by split_ifs <;> norm_num
  have new : (μ.ex fun a => (if X < part a then (1 : ℝ) else 0) * min |Δ a| (part c)) ≤ s * y := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ((μ.ex_mul_sq_le _ _).trans ?_) (by positivity))
    rw [mul_pow]
    exact mul_le_mul indicator square (μ.ex_nonneg _ fun _ => sq_nonneg _) (sq_nonneg _)
  refine le_trans ?_ (add_le_add mean new)
  rw [← Law.ex_add]
  refine μ.ex_mono fun a => ?_
  split_ifs with high
  · linarith [min_le_min (le a) (le_refl (part c)), le_min (nonneg a) hX]
  · rw [min_eq_left (not_lt.1 high)]; linarith [min_le_left (part a) (part c)]

/-- A sequence of layers that leads from the share `q₀` down to `q` at the total price `ε`. Each has a share and a bound that
satisfy `P`. -/
inductive Layers (P : ℝ → ℝ → Prop) (q₀ : ℝ) : ℝ → ℝ → Prop
  | start : Layers P q₀ q₀ 0
  | layer {q q' ε s y : ℝ} : Layers P q₀ q ε → P q' y → 0 ≤ q' → q' ≤ 1 → 0 ≤ y → 0 ≤ s → q ≤ s ^ 2 → Layers P q₀ q' (ε + s * y)

theorem Layers.nonneg {P : ℝ → ℝ → Prop} (layers : Layers P q₀ q ε) (h : 0 ≤ q₀) : 0 ≤ q ∧ 0 ≤ ε := by
  induction layers with
  | start => exact ⟨h, le_rfl⟩
  | layer _ _ h0 _ hy hs _ ih => exact ⟨h0, add_nonneg ih.2 (mul_nonneg hs hy)⟩

theorem Layers.mostlySmall {P : ℝ → ℝ → Prop} (layers : Layers P q₀ q ε) (small : ∀ q y, P q y → SmallOrRare μ Δ q y) :
    MostlySmall μ Δ q₀ q ε := by
  induction layers with
  | start => exact .start μ Δ q₀
  | layer _ holds h0 h1 hy hs root ih => exact ih.layer (small _ _ holds) h0 h1 hy hs root

/-- The uncontrolled share contributes at most its size times the bound. -/
theorem MostlySmall.ex_le (h : MostlySmall μ Δ q₀ q ε) {part : α → ℝ} {B : ℝ} (nonneg : ∀ a, 0 ≤ part a)
    (le : ∀ a, part a ≤ |Δ a|) (rare : (μ.pr fun a => 0 < part a) ≤ q₀) (bound : ∀ a, part a ≤ B) : μ.ex part ≤ q * B + ε := by
  classical
  obtain ⟨X, hX, above, mean⟩ := h part nonneg le rare
  obtain ⟨a₀⟩ := μ.nonempty
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right above ((nonneg a₀).trans (bound a₀))) mean)
  rw [Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
  refine μ.ex_mono fun a => ?_
  split_ifs with high
  · linarith [bound a, le_min (nonneg a) hX]
  · rw [min_eq_left (not_lt.1 high)]; linarith

/-- The bound on the advantage from all layers together. -/
theorem Observers.unmatchable_of_layers {O : Observers} {T : ℝ} {p N h j : ℕ} [Modulus p] (pairs : ℕ)
    (layers : Layers (O.Weak p T N h j) 1 q ε) : O.Unmatchable p T N h j pairs (2 * q) ε := by
  obtain ⟨hq, hε⟩ := layers.nonneg zero_le_one
  refine ⟨by positivity, hε, fun I _ A f o o' _ ρ hN hA hf ho ho' ne _ _ bound => ?_⟩
  have := (layers.mostlySmall fun _ _ weak => weak I A f o o' hN hA hf ho ho' ne).ex_le
    (fun _ => abs_nonneg _) (fun _ => le_rfl) (Law.pr_le_one _ _) bound
  linarith [(randomCode p I h).abs_ex_le (gap f o o')]

end EKEX
