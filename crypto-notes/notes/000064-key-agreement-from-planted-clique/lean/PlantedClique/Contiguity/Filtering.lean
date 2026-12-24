import PlantedClique.Contiguity.Remainder
import PlantedClique.Filter

/-!
# What the filter leaves of a test (Lemma 9.2(b))

The signs come in groups, one for each edge `e : E`, and we write `k` for the number of edges. Bob draws a pair
`p = (r, τ)` from the filter. He multiplies the means of each group by a uniform sign `b e`, and all of them by the
strength `r`. His output is `τ ∏ b e`.

Expand the correlation of a test with this output as a power series in `r`. The signs `b e` remove the terms that miss
an edge. So the series starts at the degree `k`, with the terms that have one sign on each edge. The filter removes the
next degrees, and the remainder is small.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Complexity Cube Finset

variable {E C : Type} [Fintype E] [Fintype C] {μ : E × C → ℝ}

/-- The correlation of `f` with `τ ∏ b e`, when it reads signs with the means `r (b e) μ`. -/
def filtered (steps : ℕ) (r₀ : ℝ) (f : (E × C → Bool) → ℝ) (μ : E × C → ℝ) : ℝ :=
  (filterLaw (Fintype.card E) steps r₀).ex fun p => (unif (E → Bool)).ex fun b =>
    sgn p.2 * (∏ e, sgn (b e)) * (signs fun q => p.1 * sgn (b q.1) * μ q).ex f

/-- The part of the mean of `f` that is linear in the means `μ` of every edge. -/
def linearPart (f : (E × C → Bool) → ℝ) (μ : E × C → ℝ) : ℝ :=
  (unif (E × C → Bool)).ex fun y => f y * ∏ e, ∑ c, μ (e, c) * sgn (y (e, c))

/-! ## The signs of the edges -/

/-- The part of the mean of `f` that is odd in the means of every edge. This is what the signs `b e` leave. -/
private def oddPart (f : (E × C → Bool) → ℝ) (μ : E × C → ℝ) : ℝ :=
  (unif (E → Bool)).ex fun b => (∏ e, sgn (b e)) * (signs fun q => sgn (b q.1) * μ q).ex f

/-- The shared library reads the bit `true` as -1, and we read it as +1. -/
private theorem bitSign_eq_neg_sgn (b : Bool) : bitSign b = -sgn b := by cases b <;> simp

/-- The mean of the parity `chi S` is the product of the means in `S`, up to that change of sign. -/
private theorem oddPart_chi (hμ : ∀ q, |μ q| ≤ 1) (S : Finset (E × C)) :
    oddPart (chi S) μ = (unif (E → Bool)).ex fun b => (∏ e, sgn (b e)) * ∏ q ∈ S, -(sgn (b q.1) * μ q) := by
  have mean (b : Bool) (q : E × C) : clip (sgn b * μ q) = sgn b * μ q := clip_of_abs_le (by simpa [abs_mul] using hμ q)
  refine Law.ex_congr _ fun b => congrArg _ ((ex_pi_chi _ S).trans ?_)
  simp only [bitSign_eq_neg_sgn, Law.ex_neg, ex_randomSign_sgn, mean]

/-- A term that misses the edge `e` is removed by the sign `b e`. -/
private theorem oddPart_chi_eq_zero (hμ : ∀ q, |μ q| ≤ 1) {S : Finset (E × C)} {e : E} (missed : ∀ c, (e, c) ∉ S) :
    oddPart (chi S) μ = 0 := by
  classical
  -- Draw `b e` last. It occurs just once in the product.
  rw [oddPart_chi hμ, unif_fun, Law.ex_pi_update _ e]
  refine (Law.ex_congr _ fun b => ?_).trans (Law.ex_const _ 0)
  have same (s : Bool) : ∏ q ∈ S, -(sgn (Function.update b e s q.1) * μ q) = ∏ q ∈ S, -(sgn (b q.1) * μ q) :=
    prod_congr rfl fun q mem => by rw [Function.update_of_ne fun h : q.1 = e => missed q.2 (h ▸ mem)]
  simp only [↓same, Function.apply_update fun _ => sgn, prod_update_of_mem (mem_univ e), Law.ex_mul_const]
  simp [ex_unif_bool]

section

omit [Fintype C]

/-- The set that has the one sign `c e` on each edge `e`. -/
private def transversal (c : E → C) : Finset (E × C) :=
  univ.map ⟨fun e => (e, c e), fun _ _ same => congrArg Prod.fst same⟩

private theorem mem_transversal {c : E → C} {q : E × C} : q ∈ transversal c ↔ c q.1 = q.2 :=
  mem_map.trans (show (∃ e ∈ univ, (e, c e) = q) ↔ _ by simp [Prod.ext_iff])

private theorem card_transversal (c : E → C) : #(transversal c) = Fintype.card E := card_map _

private theorem prod_transversal (c : E → C) (φ : E × C → ℝ) : ∏ q ∈ transversal c, φ q = ∏ e, φ (e, c e) :=
  prod_map _ _ _

private theorem transversal_injective : Function.Injective (transversal : (E → C) → _) := fun _ c same =>
  funext fun e => (mem_transversal (q := (e, c e))).1 (same ▸ mem_transversal.2 rfl)

/-- Any other set of at most `k` signs misses an edge. -/
private theorem exists_missed {S : Finset (E × C)} (low : #S ≤ Fintype.card E) (other : ∀ c, transversal c ≠ S) :
    ∃ e, ∀ c, (e, c) ∉ S := by
  by_contra! hits
  choose c hits using hits
  have inside : transversal c ⊆ S := fun q mem => by simpa only [mem_transversal.1 mem] using hits q.1
  exact other c (eq_of_subset_of_card_le inside (by rwa [card_transversal]))

end

/-- The terms with one sign on each edge add up to the linear part. -/
private theorem sum_oddPart_transversal [DecidableEq E] (hμ : ∀ q, |μ q| ≤ 1) (f : (E × C → Bool) → ℝ) :
    ∑ c : E → C, coeff f (transversal c) * oddPart (chi (transversal c)) μ = linearPart f μ := by
  simp only [linearPart, prod_univ_sum, Fintype.piFinset_univ, mul_sum, Law.ex_sum]
  refine sum_congr rfl fun c _ => ?_
  have kept : oddPart (chi (transversal c)) μ = ∏ e, -μ (e, c e) := by
    simp only [oddPart_chi hμ, prod_transversal, ← prod_mul_distrib, mul_neg, ← mul_assoc, sgn_mul_self, one_mul,
      Law.ex_const]
  rw [kept, coeff, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun y => ?_
  rw [chi, prod_transversal, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun e _ => by simp [bitSign_eq_neg_sgn, mul_comm])

/-- So up to the degree `k`, the signs `b e` leave only the linear part. -/
private theorem oddPart_level (hμ : ∀ q, |μ q| ≤ 1) (f : (E × C → Bool) → ℝ) {j : ℕ} (low : j ≤ Fintype.card E) :
    oddPart (level j f) μ = if j = Fintype.card E then linearPart f μ else 0 := by
  classical
  have expand : oddPart (level j f) μ = ∑ S ∈ powersetCard j univ, coeff f S * oddPart (chi S) μ := by
    unfold oddPart level part
    simp only [Law.ex_sum, mul_sum, Law.ex_const_mul, mul_left_comm _ (coeff f _)]
  have others (S) (mem : S ∈ powersetCard j univ) (other : S ∉ univ.image transversal) :
      coeff f S * oddPart (chi S) μ = 0 := by
    obtain ⟨e, missed⟩ := exists_missed ((mem_powersetCard.1 mem).2.trans_le low) (by simpa using other)
    rw [oddPart_chi_eq_zero hμ missed, mul_zero]
  rw [expand]
  split_ifs with top
  · have all : univ.image transversal ⊆ powersetCard j (univ : Finset (E × C)) :=
      image_subset_iff.2 fun c _ => mem_powersetCard.2 ⟨subset_univ _, by rw [card_transversal, top]⟩
    rw [← sum_subset all others, sum_image transversal_injective.injOn, sum_oddPart_transversal hμ]
  · refine sum_eq_zero fun S mem => others S mem fun image => top ?_
    obtain ⟨c, -, rfl⟩ := mem_image.1 image
    rw [← (mem_powersetCard.1 mem).2, card_transversal]

/-! ## The strength -/

/-- **Lemma 9.2(b),** for means in [-1, 1] and with the remainder carried along. Of the terms of degree at most `D`, the
filter leaves those that are linear on every edge. -/
private theorem filtered_eq (hμ : ∀ q, |μ q| ≤ 1) (f : (E × C → Bool) → ℝ) {steps D : ℕ} {r₀ : ℝ}
    (low : Fintype.card E ≤ D) (high : D ≤ Fintype.card E + steps) (nonneg : 0 ≤ r₀) (le_one : r₀ ≤ 1) :
    filtered steps r₀ f μ = filterGain (Fintype.card E) steps r₀ * linearPart f μ
      + (filterLaw (Fintype.card E) steps r₀).ex fun p => sgn p.2 * oddPart (remainder D p.1 f) μ := by
  have series : filtered steps r₀ f μ = (filterLaw (Fintype.card E) steps r₀).ex fun p =>
      ∑ j ∈ range (D + 1), sgn p.2 * p.1 ^ j * oddPart (level j f) μ + sgn p.2 * oddPart (remainder D p.1 f) μ := by
    refine Law.ex_congr_support _ fun p mem => ?_
    obtain ⟨positive, weak⟩ := filter_strength nonneg mem
    have expand (b : E → Bool) := ex_signs_expansion (θ := p.1) (μ := fun q => sgn (b q.1) * μ q)
      (abs_le.2 ⟨by linarith, by linarith⟩) (fun q => by simpa [abs_mul] using hμ q) D f
    simp only [mul_assoc, expand, oddPart, mul_add, mul_sum, Law.ex_add, Law.ex_sum, Law.ex_const_mul,
      mul_left_comm (∏ _, sgn _) (p.1 ^ _)]
  -- The signs `b e` remove the degrees below `k`, and the filter removes those above.
  have removed (j) (mem : j ∈ range (D + 1)) (other : j ≠ Fintype.card E) :
      ((filterLaw (Fintype.card E) steps r₀).ex fun p => sgn p.2 * p.1 ^ j) * oddPart (level j f) μ = 0 := by
    obtain less | more := other.lt_or_gt
    · rw [oddPart_level hμ f less.le, ite_eq_right other, mul_zero]
    · rw [filter_removes more (by have := mem_range.1 mem; omega), zero_mul]
  simp only [series, Law.ex_add, Law.ex_sum, Law.ex_mul_const]
  rw [sum_eq_single_of_mem _ (mem_range.2 (by omega)) removed, oddPart_level hμ f le_rfl, ite_eq_left rfl, filterGain]

/-- So whatever else passes the filter is at most the mean size of the remainder. -/
private theorem abs_filtered_sub_le (hμ : ∀ q, |μ q| ≤ 1) (f : (E × C → Bool) → ℝ) {steps D : ℕ} {r₀ : ℝ}
    (low : Fintype.card E ≤ D) (high : D ≤ Fintype.card E + steps) (nonneg : 0 ≤ r₀) (le_one : r₀ ≤ 1) :
    |filtered steps r₀ f μ - filterGain (Fintype.card E) steps r₀ * linearPart f μ|
      ≤ (filterLaw (Fintype.card E) steps r₀).ex fun p => (unif (E → Bool)).ex fun b =>
        (signs fun q => μ q * sgn (b q.1)).ex fun y => |remainder D p.1 f y| := by
  grw [filtered_eq hμ f low high nonneg le_one, add_sub_cancel_left, Law.abs_ex_le]
  gcongr with p
  grw [abs_mul, abs_sgn, one_mul, oddPart, Law.abs_ex_le]
  gcongr with b
  simpa only [abs_mul, abs_prod, abs_sgn, prod_const_one, one_mul, mul_comm (μ _)] using Law.abs_ex_le _ _

/-- **Lemmas 9.2(b) and 10.6 together.** If signs with the random means `μ` are faint, and the filter reaches the degree
`D`, then it leaves little of a test but the linear part. -/
theorem faint_filtered (D : ℕ) : ∃ K : ℕ, ∀ (E C Ω : Type) [Fintype E] [Fintype C] (Z : ℕ) (M : Law Ω)
    (μ : Ω → E × C → ℝ) (f : (E × C → Bool) → ℝ), 2 ≤ Z → Fintype.card (E × C) ≤ Z →
    (∀ ω ∈ M.support, ∀ q, |μ ω q| ≤ 1) → Faint (Z ^ K) (M.bind fun ω => signs (μ ω)) → Tossable Z f →
    ∀ (steps : ℕ) (r₀ : ℝ), Fintype.card E ≤ D → D ≤ Fintype.card E + steps → 0 ≤ r₀ → r₀ ≤ 1 →
      (M.ex fun ω => |filtered steps r₀ f (μ ω) - filterGain (Fintype.card E) steps r₀ * linearPart f (μ ω)|)
        ≤ 3 * r₀ ^ (D + 1) + 1 / Z := by
  obtain ⟨K, small⟩ := faint_remainder D
  obtain ⟨K', large⟩ : ∃ K', ∀ Z, 2 ≤ Z → 4 * Z ^ K + 2 ≤ Z ^ K' := by
    apply Exists.intro
    intro Z hZ
    poly_size
  refine ⟨K', fun E C Ω _ _ Z M μ f hZ few hμ faint test steps r₀ low high nonneg le_one => ?_⟩
  -- The law stays faint when it is multiplied by the signs `b e`, so the remainder is small on it.
  have each (p) (mem : p ∈ (filterLaw (Fintype.card E) steps r₀).support) (b : E → Bool) :
      (M.ex fun ω => (signs fun q => μ ω q * sgn (b q.1)).ex fun y => |remainder D p.1 f y|)
        ≤ 3 * r₀ ^ (D + 1) + 1 / Z := by
    obtain ⟨positive, weak⟩ := filter_strength nonneg mem
    have flipped := (faint.mono (by omega) (large Z hZ)).flip (Nat.pow_pos (by omega)) fun q => b q.1
    simp only [signs_mul_sgn]
    refine (small _ Z _ f hZ few flipped test p.1 (abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
    rw [abs_of_nonneg positive]
    gcongr
  refine (M.ex_mono_support fun ω mem => abs_filtered_sub_le (hμ ω mem) f low high nonneg le_one).trans ?_
  rw [Law.ex_comm]
  exact Law.ex_le_const_support _ fun p mem => (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ (each p mem))

end PlantedClique
