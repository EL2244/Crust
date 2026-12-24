import ConcreteGap.Extraction.Code.Collisions
import ConcreteGap.Extraction.Code.Erasures
import ConcreteGap.Extraction.Information

/-!
# The entropy of a row shows in its symbols

Erase each position with probability `2 ^ (-χ)`, and guess the other symbols. The sum in `ShowsEntropy` is at most the
expected number of codewords that fit the guesses. For a good code few do, because some erased symbols can be recovered.
-/

namespace ConcreteGap
open Complexity Finset Code

section AnyCode
variable {X Z Y : Type} [Fintype X] [Fintype Z] [DecidableEq Z] [DecidableEq Y] (V : X → Z → Y)

omit [DecidableEq Z] in
theorem sum_div_multiplicity (F : (Z → Y) → ℝ) : ∑ x, F (V x) / multiplicity V x = ∑ c ∈ univ.image V, F c := by
  refine (sum_image' _ fun x _ => .symm ?_).symm
  have size : (#{x' | V x' = V x} : ℝ) = multiplicity V x := by unfold multiplicity; convert rfl
  rw [sum_congr rfl (g := fun _ => F (V x) / multiplicity V x) fun x' mem => by
    rw [multiplicity, multiplicity, (mem_filter.1 mem).2],
    sum_const, nsmul_eq_mul, size, mul_div_cancel₀ _ (multiplicity_pos V x).ne']

/-- If at most `N k` words fit given symbols outside any `k` positions, the sum is at most `∑ (n choose k) αᵏ N (k₀ + k)`. -/
theorem sum_prod_le_of_erasures {C : Finset (Z → Y)} {N : ℕ → ℝ} {k₀ : ℕ} {erased : Finset Z} {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1)
    (fits : ∀ (E : Finset Z) (y : Z → Y), ∀ k ≥ #E, (#{c ∈ C | ∀ z ∉ E, y z = c z} : ℝ) ≤ N k) (nonneg : ∀ k, 0 ≤ N k)
    (few : #erased ≤ k₀) (P : Z → Law Y) :
    ∑ c ∈ C, ∏ z ∈ erasedᶜ, (α + (1 - α) * (P z).mass (c z)) ≤
      ∑ k ∈ range (Fintype.card Z + 1), (Fintype.card Z).choose k * (α ^ k * N (k₀ + k)) :=
  calc ∑ c ∈ C, ∏ z ∈ erasedᶜ, (α + (1 - α) * (P z).mass (c z))
      ≤ ∑ c ∈ C, ∏ z ∈ erasedᶜ, (α + (P z).mass (c z)) := sum_le_sum fun c _ =>
        prod_le_prod₀ (fun z _ => by nlinarith [(P z).mass_nonneg (c z)]) fun z _ => by nlinarith [(P z).mass_nonneg (c z)]
    _ = ∑ E ∈ erasedᶜ.powerset, α ^ #E * (Law.pi P).ex fun y => #{c ∈ C | ∀ z ∉ erased ∪ E, y z = c z} := by
        simp only [prod_add, prod_const]
        rw [sum_comm]
        refine sum_congr rfl fun E _ => ?_
        rw [Law.ex_card_filter, mul_sum]
        refine sum_congr rfl fun c _ => congrArg _ ((Law.pr_pi_forall_mem P _ fun z y => y = c z).symm.trans ?_)
        exact Law.pr_congr _ fun y => by simp
    _ ≤ ∑ E ∈ (univ : Finset Z).powerset, α ^ #E * N (k₀ + #E) :=
        (sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
          (Law.ex_le_const _ fun y => fits _ y _ ((card_union_le _ _).trans (by omega))) (by positivity)).trans
          (sum_le_sum_of_subset_of_nonneg (f := fun E : Finset Z => α ^ #E * N (k₀ + #E)) (powerset_mono.2 (subset_univ _))
            fun E _ _ => mul_nonneg (by positivity) (nonneg _))
    _ = _ := by simp only [sum_powerset_apply_card fun k => α ^ k * N (k₀ + k), card_univ, nsmul_eq_mul]

end AnyCode

/-! ## A bound that the kernel can compute -/

/-- An integer that is at most `2 ^ χ`, and close to it if `χ` is a multiple of `1/8`. -/
def powerBelow (χ : ℚ) : ℕ := 2 ^ (⌊8 * χ⌋₊ / 8) * 10905 ^ (⌊8 * χ⌋₊ % 8) / 10000 ^ (⌊8 * χ⌋₊ % 8)

/-- Horner's rule, in units of `2⁻²⁰` and rounded up, for `1 + a k / b k * (1 + a (k + 1) / b (k + 1) * (1 + …))`. After the given
number of terms, the rest counts as 2. -/
def horner (a b : ℕ → ℕ) : (terms k : ℕ) → ℕ
  | 0, _ => 2 ^ 21
  | terms + 1, k => 2 ^ 20 + (a k * horner a b terms (k + 1) / b k + 1)

/-- The factor by which one more erasure, after `k`, raises the bound on the number of codewords that fit. -/
def growth (e lam k : ℕ) : ℕ := bif fewOnes e k then 1 else 2 ^ lam

/-- A bound on `log₂ (U / 2²⁰)`. -/
def logAbove (U : ℕ) : ℚ := U.log2 - 20 + 1.443 * (U / 2 ^ U.log2 - 1)

/-- A bound on the paper's `log M(k₀, χ)`, for rows of `lam` blocks. The sum is cut off where each term is at most half of the one
before it. -/
def rowLoss (r e lam k₀ : ℕ) (χ : ℚ) : ℚ :=
  (lam * (k₀ - recovered e k₀) : ℕ) + logAbove (horner (fun k => (2 ^ r - k) * growth e lam (k₀ + k))
    (fun k => (k + 1) * powerBelow χ) (min (2 ^ r) (2 * 2 ^ r * 2 ^ lam / powerBelow χ)) 0)

theorem growth_eq (e lam k : ℕ) : growth e lam k = if ones k < e then 1 else 2 ^ lam := by
  simp only [growth, cond_eq_ite, fewOnes_iff]

theorem powerBelow_pos (χ : ℚ) : 0 < powerBelow χ :=
  Nat.div_pos ((Nat.pow_le_pow_left (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) (by positivity)

theorem powerBelow_le {χ : ℚ} (χ0 : 0 ≤ χ) : (powerBelow χ : ℝ) ≤ (2 : ℝ) ^ (χ : ℝ) := by
  have floor : (⌊8 * χ⌋₊ : ℝ) ≤ 8 * χ := by exact_mod_cast Nat.floor_le (show 0 ≤ 8 * χ by positivity)
  refine Nat.cast_div_le.trans (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_)
  generalize ⌊8 * χ⌋₊ = n at floor
  calc (((2 ^ (n / 8) * 10905 ^ (n % 8) : ℕ) : ℝ) / (10000 ^ (n % 8) : ℕ)) ^ 8
      = 2 ^ (n / 8 * 8) * ((10905 / 10000) ^ 8) ^ (n % 8) := by
        push_cast
        rw [mul_div_assoc, ← div_pow, mul_pow, ← pow_mul, pow_right_comm]
    _ ≤ 2 ^ (n / 8 * 8) * 2 ^ (n % 8) := by gcongr; norm_num
    _ ≤ ((2 : ℝ) ^ (χ : ℝ)) ^ 8 := by
        rw [← pow_add, Nat.div_add_mod', ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)

theorem sum_le_horner {a b : ℕ → ℕ} {t : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ t k) (pos : ∀ k, 0 < b k)
    (ratio : ∀ k, t (k + 1) * b k ≤ t k * a k) (n terms k : ℕ) (halves : ∀ j ≥ terms + k, 2 * a j ≤ b j) :
    ∑ j ∈ range n, t (k + j) ≤ t k * horner a b terms k / 2 ^ 20 := by
  have pos' (k) : (0 : ℝ) < b k := by exact_mod_cast pos k
  induction n generalizing terms k with
  | zero => have := nonneg k; rw [sum_range_zero]; positivity
  | succ n ih =>
    have rest := ih (terms - 1) (k + 1) fun j le => halves j (by omega)
    simp only [add_assoc, add_comm 1] at rest
    rw [sum_range_succ', add_zero]
    cases terms with
    | zero =>
      have half : (2 * a k : ℝ) ≤ b k := by exact_mod_cast halves k (by omega)
      have : 2 * t (k + 1) ≤ t k := le_of_mul_le_mul_right (by nlinarith [ratio k, nonneg k]) (pos' k)
      norm_num [horner] at rest ⊢
      linarith
    | succ terms =>
      rw [Nat.add_sub_cancel] at rest
      have up := (Nat.lt_mul_div_succ (a k * horner a b terms (k + 1)) (pos k)).le
      rw [horner]
      generalize horner a b terms (k + 1) = U at rest up
      generalize a k * U / b k + 1 = W at up
      replace up : (a k * U : ℝ) ≤ b k * W := by exact_mod_cast up
      have : t (k + 1) * U ≤ t k * W := le_of_mul_le_mul_right (by
        linarith [mul_le_mul_of_nonneg_right (ratio k) U.cast_nonneg, mul_le_mul_of_nonneg_left up (nonneg k)]) (pos' k)
      push_cast
      linarith

theorem le_two_rpow_logAbove (U : ℕ) : (U / 2 ^ 20 : ℝ) ≤ (2 : ℝ) ^ (logAbove U : ℝ) := by
  rcases Nat.eq_zero_or_pos U with rfl | pos
  · rw [Nat.cast_zero, zero_div]; positivity
  have one : (1 : ℝ) ≤ U / 2 ^ U.log2 := (one_le_div (by positivity)).2 (by exact_mod_cast Nat.log2_self_le pos.ne')
  have mantissa : (U / 2 ^ U.log2 : ℝ) ≤ (2 : ℝ) ^ (1.443 * (U / 2 ^ U.log2 - 1) : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [Real.log_two_gt_d9]
  rw [show (logAbove U : ℝ) = U.log2 - (20 : ℕ) + 1.443 * (U / 2 ^ U.log2 - 1) by unfold logAbove; push_cast; norm_num,
    Real.rpow_add two_pos, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
  exact le_of_eq_of_le (by field_simp) (mul_le_mul_of_nonneg_left mantissa (by positivity))

/-- The computed number does bound the sum over the numbers of erasures. -/
theorem sum_le_rowLoss (r e lam k₀ : ℕ) {χ : ℚ} (χ0 : 0 ≤ χ) :
    ∑ k ∈ range (2 ^ r + 1), ((2 ^ r).choose k : ℝ) * (((2 : ℝ) ^ (-χ : ℝ)) ^ k * 2 ^ (lam * (k₀ + k - recovered e (k₀ + k)))) ≤
      (2 : ℝ) ^ (rowLoss r e lam k₀ χ : ℝ) := by
  have base : (2 : ℝ) ^ (-χ : ℝ) * powerBelow χ ≤ 1 := by
    rw [Real.rpow_neg two_pos.le, inv_mul_le_iff₀ (by positivity), mul_one]
    exact powerBelow_le χ0
  have α0 : (0 : ℝ) < 2 ^ (-χ : ℝ) := by positivity
  generalize (2 : ℝ) ^ (-χ : ℝ) = α at base α0
  have bound := sum_le_horner (a := fun k => (2 ^ r - k) * if ones (k₀ + k) < e then 1 else 2 ^ lam)
    (b := fun k => (k + 1) * powerBelow χ)
    (t := fun k => ((2 ^ r).choose k : ℝ) * (α ^ k * 2 ^ (lam * (k₀ + k - recovered e (k₀ + k)))))
    (fun k => by positivity) (fun k => Nat.mul_pos k.succ_pos (powerBelow_pos χ)) (fun k => ?_) (2 ^ r + 1)
    (min (2 ^ r) (2 * 2 ^ r * 2 ^ lam / powerBelow χ)) 0 fun j le => ?_
  · simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero, mul_div_assoc] at bound
    simp only [rowLoss, growth_eq]
    rw [Rat.cast_add, Real.rpow_add two_pos, Rat.cast_natCast, Real.rpow_natCast]
    exact bound.trans (mul_le_mul_of_nonneg_left (le_two_rpow_logAbove _) (by positivity))
  · have choose : ((2 ^ r).choose (k + 1) * (k + 1) : ℝ) = (2 ^ r).choose k * (2 ^ r - k : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq (2 ^ r) k
    have grows : (2 : ℝ) ^ (lam * (k₀ + (k + 1) - recovered e (k₀ + (k + 1)))) =
        2 ^ (lam * (k₀ + k - recovered e (k₀ + k))) * (if ones (k₀ + k) < e then 1 else 2 ^ lam : ℕ) := by
      rw [← add_assoc, recovered_succ]
      split_ifs
      · simp
      · simp [Nat.sub_add_comm (recovered_le e (k₀ + k)), mul_add, pow_add]
    refine le_of_eq_of_le ?_ (mul_le_of_le_one_right (by positivity) base)
    rw [grows, Nat.cast_mul, Nat.cast_mul, Nat.cast_succ]
    generalize ((if ones (k₀ + k) < e then 1 else 2 ^ lam : ℕ) : ℝ) = g
    linear_combination α ^ (k + 1) * 2 ^ (lam * (k₀ + k - recovered e (k₀ + k))) * g * powerBelow χ * choose
  · rcases min_le_iff.1 le with past | past
    · simp [Nat.sub_eq_zero_of_le past]
    · refine le_trans ?_ ((Nat.div_lt_iff_lt_mul (powerBelow_pos χ)).1 (Nat.lt_succ_of_le past)).le
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (by split_ifs; exacts [Nat.one_le_two_pow, le_rfl]))

/-! ## Rows of a good code -/

namespace BaseCode
variable {K : BaseCode} {e : ℕ} {Υ : ℚ}

theorem symbol_eq {lam a : ℕ} (row : Fin lam × Fin K.blockLength → F2) (z : Fin a → F2) (k : Fin lam) :
    K.symbol row z k = K.word (fun i => row (k, i)) fun i => pad z i := by
  have forms : K.forms (pad z) = K.forms (pad fun i : Fin K.r => pad z i) :=
    congrArg (withSums _ _) (funext fun i => by split_ifs with h; exacts [(pad_of_lt (fun i : Fin K.r => pad z i) h).symm, rfl])
  have start (x : ℕ → F2) : skip 0 x = x := funext fun i => by rw [skip, zero_add]
  rw [symbol, codeBit, forms, word, sumWord, start]
  rfl

theorem IsGood.ex_multiplicity_symbol (good : K.IsGood e Υ) (lam : ℕ) {a : ℕ} (le : K.r ≤ a) :
    (unif _).ex (multiplicity (K.symbol (lam := lam) (a := a))) ≤ (2 : ℝ) ^ (lam * Υ : ℝ) := by
  have blocks (row : Fin lam × Fin K.blockLength → F2) :
      multiplicity (K.symbol (a := a)) row ≤ ∏ k, multiplicity K.word (Equiv.curry _ _ _ row k) := by
    simp only [multiplicity, ← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset]
    refine card_le_card_of_injOn _ (fun row' mem => ?_) (Equiv.curry _ _ _).injective.injOn
    have same : K.symbol (a := a) row' = K.symbol row := by simpa using mem
    simp only [mem_coe, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    refine fun k => funext fun z => ?_
    have lifted : (fun i : Fin K.r => pad (fun j : Fin a => pad z j) i) = z :=
      funext fun i => (pad_of_lt _ (i.2.trans_le le)).trans (pad_val z i)
    have := congrFun (congrFun same fun j => pad z j) k
    rwa [symbol_eq, symbol_eq, lifted] at this
  refine (Law.ex_mono _ blocks).trans ?_
  rw [ex_unif_equiv (Equiv.curry _ _ _) fun x => ∏ k, multiplicity K.word (x k),
    ex_unif_prod fun _ : Fin lam => multiplicity K.word,
    prod_const, card_fin, mul_comm, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Law.ex_pos _ (multiplicity_pos _)).le good.collisions _

/-- Few codewords of rows fit given symbols outside `k` positions. -/
theorem IsGood.card_fitting_le (good : K.IsGood e Υ) {lam k : ℕ} (E : Finset (Fin K.r → F2)) (y : (Fin K.r → F2) → Fin lam → F2)
    (few : #E ≤ k) : #{c ∈ univ.image K.symbol | ∀ z ∉ E, y z = c z} ≤ 2 ^ (lam * (k - recovered e k)) := by
  have grows : Monotone fun k => k - recovered e k :=
    monotone_nat_of_le_succ fun k => by rw [recovered_succ]; split_ifs <;> omega
  have block (j : Fin lam) : #{f ∈ univ.image K.word | ∀ z ∉ E, y z j = f z} ≤ 2 ^ (k - recovered e k) := by
    refine le_trans (Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (recovered e #E)))
      (Nat.pow_le_pow_right Nat.two_pos (grows few))
    rw [← pow_add, Nat.sub_add_cancel (recovered_le _ _)]
    refine card_mul_two_pow_recovered_le E (fun f hf g hg z out => ?_) fun _ f hf g hg => ?_
    · exact ((mem_filter.1 hf).2 z out).symm.trans ((mem_filter.1 hg).2 z out)
    · obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_filter.1 hf).1
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_filter.1 hg).1
      exact good.low x x'
  refine le_trans ?_ ((prod_le_prod (s := univ) fun j _ => block j).trans_eq (by rw [prod_const, card_fin, pow_mul']))
  rw [← Fintype.card_piFinset]
  refine card_le_card_of_injOn (fun c j z => c z j) (fun c mem => Fintype.mem_piFinset.2 fun j => ?_)
    fun c _ c' _ same => funext fun z => funext fun j => congrFun (congrFun same j) z
  obtain ⟨image, fits⟩ := mem_filter.1 mem
  obtain ⟨row, -, rfl⟩ := mem_image.1 image
  exact mem_filter.2 ⟨mem_image.2 ⟨fun i => row (j, i), mem_univ _, funext fun z => by simp [symbol_eq]⟩,
    fun z out => congrFun (fits z out) j⟩

/-- **The rows of a good code show their entropy.** -/
theorem IsGood.showsEntropy (good : K.IsGood e Υ) {a : ℕ} (same : a = K.r) (lam k₀ : ℕ) {χ : ℚ} (χ0 : 0 ≤ χ) :
    ShowsEntropy (K.symbol (lam := lam) (a := a)) k₀ χ (lam * Υ + rowLoss K.r e lam k₀ χ : ℚ) := fun erased few P => by
  subst same
  push_cast
  rw [Real.rpow_add two_pos, sum_div_multiplicity K.symbol fun c =>
    ∏ z ∈ erasedᶜ, ((2 : ℝ) ^ (-χ : ℝ) + (1 - (2 : ℝ) ^ (-χ : ℝ)) * (P z).mass (c z))]
  refine mul_le_mul_of_nonneg (good.ex_multiplicity_symbol lam le_rfl) ?_ (Law.ex_pos _ (multiplicity_pos _)).le (by positivity)
  refine (sum_prod_le_of_erasures (N := fun k => 2 ^ (lam * (k - recovered e k))) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simpa using χ0)) (fun E y k le => ?_)
    (fun _ => by positivity) few P).trans ?_
  · norm_cast
    convert good.card_fitting_le E y le
  · simpa using sum_le_rowLoss K.r e lam k₀ χ0

/-- If positions have further bits, which the code ignores, then each symbol occurs many times and erasures do no harm. -/
theorem IsGood.showsEntropy_of_long (good : K.IsGood e Υ) {a k₀ : ℕ} (le : K.r ≤ a) (copies : k₀ < 2 ^ (a - K.r)) (lam : ℕ) :
    ShowsEntropy (K.symbol (lam := lam) (a := a)) k₀ (lam + a : ℕ) (lam * Υ + 2) := fun erased few P => by
  rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
  have α0 : (0 : ℝ) < (2 ^ (lam + a))⁻¹ := by positivity
  have α1 : (2 ^ (lam + a) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have cancel : (2 ^ a * (2 ^ lam * (2 ^ (lam + a))⁻¹) : ℝ) = 1 := by rw [pow_add]; field_simp
  generalize (2 ^ (lam + a) : ℝ)⁻¹ = α at α0 α1 cancel
  have nonneg (z y) : 0 ≤ α + (1 - α) * (P z).mass y := by nlinarith [(P z).mass_nonneg y]
  have copy (z : Fin K.r → F2) : ∃ z' ∉ erased, (fun i : Fin K.r => pad z' i) = z := by
    by_contra! none
    refine absurd (card_le_card_of_injOn (s := (univ : Finset (Fin (a - K.r) → F2))) (t := erased)
      (fun u (i : Fin a) => if i < K.r then pad z i else pad u (i - K.r)) (fun u _ => by_contra fun out => none _ out ?_)
      fun u _ u' _ same => funext fun i => by simpa using congrFun same ⟨K.r + i, by omega⟩) (by simp; omega)
    exact funext fun i => by simp [pad_of_lt _ (i.2.trans_le le)]
  rw [Real.rpow_add two_pos, sum_div_multiplicity K.symbol fun c => ∏ z ∈ erasedᶜ, (α + (1 - α) * (P z).mass (c z))]
  refine mul_le_mul_of_nonneg (good.ex_multiplicity_symbol lam le) ?_ (Law.ex_pos _ (multiplicity_pos _)).le (by positivity)
  calc ∑ c ∈ univ.image K.symbol, ∏ z ∈ erasedᶜ, (α + (1 - α) * (P z).mass (c z))
      = ∑ y ∈ (univ.image K.symbol).image fun (c : (Fin a → F2) → Fin lam → F2) (z : ↥erasedᶜ) => c z.1,
          ∏ z : ↥erasedᶜ, (α + (1 - α) * (P z).mass (y z)) := by
        rw [sum_image (s := univ.image K.symbol) fun c hc c' hc' same => ?_]
        · exact sum_congr rfl fun c _ => (prod_coe_sort erasedᶜ fun z => α + (1 - α) * (P z).mass (c z)).symm
        obtain ⟨row, -, rfl⟩ := mem_image.1 hc
        obtain ⟨row', -, rfl⟩ := mem_image.1 hc'
        funext z k
        obtain ⟨z', out, low⟩ := copy fun i => pad z i
        simpa only [symbol_eq, low] using congrFun (congrFun same ⟨z', mem_compl.2 out⟩) k
    _ ≤ ∏ z : ↥erasedᶜ, ∑ y, (α + (1 - α) * (P z).mass y) := by
        rw [Fintype.prod_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => prod_nonneg fun z _ => nonneg _ _
    _ ≤ ∏ _z : ↥erasedᶜ, Real.exp (2 ^ lam * α) := prod_le_prod₀ (fun z _ => sum_nonneg fun y _ => nonneg _ _) fun z _ => by
        refine le_trans ?_ (Real.add_one_le_exp _)
        simpa [sum_add_distrib, ← mul_sum] using α0.le
    _ ≤ (2 : ℝ) ^ (2 : ℝ) := by
        have size : (Fintype.card ↥erasedᶜ : ℝ) ≤ 2 ^ a := by
          rw [Fintype.card_coe]
          exact_mod_cast (card_le_univ _).trans_eq (by simp)
        rw [prod_const, card_univ, ← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right size (show 0 ≤ 2 ^ lam * α by positivity), Real.log_two_gt_d9]

end BaseCode
end ConcreteGap
