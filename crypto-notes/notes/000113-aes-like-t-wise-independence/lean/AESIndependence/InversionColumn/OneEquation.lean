import AESIndependence.Word.GaussSums
import Shared.Probability.Part

/-!
# Scalings that satisfy one linear equation

An element of the torus is given by constants `c j ≠ 0`. Its diagonal entry at the chosen word is `∑ m j * c j`, and
that of its inverse is `∑ m j / c j`, for some `m j ≠ 0`. We want the elements for which the first is zero. This is
Lemma 12.4: they average almost as well as the whole torus, and they rarely satisfy any further equation.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Finset Function
open scoped RealInnerProductSpace

variable {F ι E : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ι → F} {i j : ι}

local notation "q" => (Fintype.card F : ℝ)

/-- Uniform constants `c j ≠ 0` with `∑ m j * c j = 0`. They give a uniform element of the paper's `Σ`. -/
def zeroEntry (m : ι → F) : Law (ι → Fˣ) := (unif (ι → Fˣ)).cond fun c => ∑ j, m j * (c j : F) = 0

/-- The paper's `η₂`, with a slightly simpler count of the solutions. -/
def gaussError (Q : ℝ) (a : ℕ) : ℝ := √Q / (Q - 2) * (√Q / (Q - 1)) ^ (a - 3)

/-! ## Drawing two of the constants last -/

theorem card_units_real : (Fintype.card Fˣ : ℝ) = q - 1 := by
  rw [Fintype.card_units, Nat.cast_pred Fintype.card_pos]

private theorem ex_redraw (j : ι) (φ : (ι → Fˣ) → ℝ) :
    (unif (ι → Fˣ)).ex φ = (unif (ι → Fˣ)).ex fun c => (unif Fˣ).ex fun z => φ (update c j z) := by
  rw [← ex_unif_comp (law_update (K := fun _ => Fˣ) j) φ, ex_unif_pair]

open Classical in
private theorem pr_redraw_two (i j : ι) (P : (ι → Fˣ) → Prop) : (unif (ι → Fˣ)).pr P =
    ((unif (ι → Fˣ)).ex fun c => #{z : Fˣ × Fˣ | P (update (update c i z.1) j z.2)}) / (q - 1) ^ 2 := by
  rw [Law.pr_eq, ex_redraw j, ex_redraw i, ← Law.ex_div_const]
  refine Law.ex_congr _ fun c => ?_
  rw [← ex_unif_pair fun z : Fˣ × Fˣ => if P (update (update c i z.1) j z.2) then 1 else 0, ex_unif, sum_boole,
    Fintype.card_prod, Nat.cast_mul, card_units_real, sq]

omit [Fintype F] [DecidableEq F] in
private theorem sum_redraw_two (h : i ≠ j) (φ : ι → Fˣ → F) (c : ι → Fˣ) (z z' : Fˣ) :
    ∑ l, φ l (update (update c i z) j z' l) = φ i z + φ j z' + ∑ l ∈ {i, j}ᶜ, φ l (c l) := by
  rw [← sum_add_sum_compl {i, j}, sum_pair h, update_self, update_of_ne h, update_self]
  exact congrArg _ (sum_congr rfl fun l hl => by simp_all)

theorem pr_sum_eq_zero_le {s : Finset ι} (hj : j ∈ s) (hm : m j ≠ 0) :
    ((unif (ι → Fˣ)).pr fun c => ∑ l ∈ s, m l * (c l : F) = 0) ≤ 1 / (q - 1) := by
  rw [Law.pr_eq, ex_redraw j]
  refine Law.ex_le_const _ fun c => ?_
  have split (z : Fˣ) : ∑ l ∈ s, m l * (update c j z l : F) = m j * z + ∑ l ∈ s.erase j, m l * (c l : F) := by
    rw [← add_sum_erase _ _ hj, update_self]
    exact congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)])
  rw [ex_unif, sum_boole, ← card_units_real]
  refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun z hz z' hz' => ?_)) (Nat.cast_nonneg _)
  simp only [mem_filter, split] at hz hz'
  exact Units.ext (mul_left_cancel₀ hm (by linear_combination hz.2 - hz'.2))

/-! ## The three parts of the lemma -/

variable [CharP F 2] (hm : ∀ j, m j ≠ 0) (ha : 3 ≤ Fintype.card ι) (hq : 2 < (Fintype.card F : ℝ))
include hm ha hq

private theorem le_card_solutions : (q - 2) * (q - 1) ^ (Fintype.card ι - 3 + 1) ≤ #(torusSolutions m) := by
  have count := card_torusSolutions hm
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' ha
  rw [hn] at count ⊢
  have large : 1 ≤ (q - 1) ^ n := one_le_pow₀ (by linarith)
  have sign : -1 ≤ (-1 : ℝ) ^ (n + 3) := by rcases neg_one_pow_eq_or ℝ (n + 3) with h | h <;> linarith
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < q)
  rw [count, Nat.add_sub_cancel, pow_add (q - 1), pow_add (q - 1)]
  linarith [mul_nonneg (by linarith : 0 ≤ q - 1) (by linarith : 0 ≤ (q - 1) ^ n + (-1) ^ (n + 3))]

private theorem le_pr_solutions : (q - 2) / (q - 1) ^ 2 ≤ (unif (ι → Fˣ)).pr fun c => ∑ j, m j * (c j : F) = 0 := by
  have pos : 0 < q - 1 := by linarith
  rw [pr_unif, Fintype.card_fun, Nat.cast_pow, card_units_real, le_div_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ (le_card_solutions hm ha hq)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' ha
  rw [hn, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

private theorem pr_solutions_pos : 0 < (unif (ι → Fˣ)).pr fun c => ∑ j, m j * (c j : F) = 0 :=
  (div_pos (by linarith) (pow_pos (by linarith) 2)).trans_le (le_pr_solutions hm ha hq)

theorem sum_eq_zero_of_mem_support {c : ι → Fˣ} (hc : c ∈ (zeroEntry m).support) : ∑ j, m j * (c j : F) = 0 :=
  ((Law.mem_support_cond (pr_solutions_pos hm ha hq)).1 hc).2

/-- An event is rare if, given all the other constants, it leaves few choices for `c i` and `c j` on average. -/
private theorem pr_le_of_few_choices (hij : i ≠ j) {P : (ι → Fˣ) → Prop} (choices : (ι → Fˣ) → Finset Fˣ) {k : ℝ}
    (few : ((unif (ι → Fˣ)).ex fun c => #(choices c)) ≤ k)
    (mem : ∀ (c : ι → Fˣ) (z z' : Fˣ), m i * z + m j * z' + ∑ l ∈ {i, j}ᶜ, m l * (c l : F) = 0 →
      P (update (update c i z) j z') → z ∈ choices c) : (zeroEntry m).pr P ≤ k / (q - 2) := by
  have pos : 0 < (q - 1) ^ 2 := pow_pos (by linarith) 2
  have hk : 0 ≤ k := (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _).trans few
  rw [zeroEntry, Law.pr_cond (pr_solutions_pos hm ha hq), ← div_div_div_cancel_right₀ pos.ne' k]
  refine div_le_div₀ (by positivity) ?_ (div_pos (by linarith) pos) (le_pr_solutions hm ha hq)
  rw [pr_redraw_two i j]
  refine div_le_div_of_nonneg_right ((Law.ex_mono _ fun c => Nat.cast_le.2 ?_).trans few) pos.le
  have split := sum_redraw_two hij (fun l (z : Fˣ) => m l * z) c
  refine card_le_card_of_injOn Prod.fst (fun z hz => ?_) fun z hz w hw eq => ?_
  · simp only [mem_coe, mem_filter, split] at hz
    exact mem c _ _ hz.2.1 hz.2.2
  · simp only [mem_coe, mem_filter, split, eq] at hz hw
    exact Prod.ext eq (Units.ext (mul_left_cancel₀ (hm j) (by linear_combination hz.2.1 - hw.2.1)))

/-- **Lemma 12.4(a).** The average over the solutions is close to the average over the whole torus. -/
theorem sq_norm_avg_le_ex_zeroEntry (ρ : OrthRep (ι → Fˣ) E) (f : E) :
    ‖ρ.avg ⊤ f‖ ^ 2 ≤ ((zeroEntry m).ex fun c => ⟪f, ρ c f⟫) + gaussError q (Fintype.card ι) * ‖f‖ ^ 2 := by
  have h₁ : 0 < q - 1 := by linarith
  have h₂ : 0 < q - 2 := by linarith
  have many := le_card_solutions hm ha hq
  have pos : (0 : ℝ) < #(torusSolutions m) := many.trans_lt' (by positivity)
  have mean : ∑ c, ρ c (f - ρ.avg ⊤ f) = 0 := by
    have h := ρ.avg_range (.id _) (f - ρ.avg ⊤ f)
    rw [MonoidHom.range_eq_top.2 surjective_id, map_sub, ρ.avg_idem, sub_self] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have gauss : ‖∑ c ∈ torusSolutions m, ρ c (f - ρ.avg ⊤ f)‖ ≤
      gaussError q (Fintype.card ι) * #(torusSolutions m) * ‖f‖ := by
    have short : ‖f - ρ.avg ⊤ f‖ ≤ ‖f‖ := (ρ.isProjection ⊤).compl.norm_le f
    have nonneg : 0 ≤ gaussError q (Fintype.card ι) := by unfold gaussError; positivity
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left many nonneg) short (norm_nonneg _) (by positivity))
    refine le_of_mul_le_mul_left ((norm_sum_torusSolutions_le ρ hm mean).trans_eq ?_) (by linarith : 0 < q)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' ha
    rw [gaussError, hn, Nat.add_sub_cancel, div_pow, pow_add √q (n + 1) 2, Real.sq_sqrt (by linarith), pow_succ,
      pow_succ]
    field_simp
  have term (c) : ⟪f, ρ c f⟫ = ‖ρ.avg ⊤ f‖ ^ 2 + ⟪f, ρ c (f - ρ.avg ⊤ f)⟫ := by
    rw [map_sub, ρ.fixed_avg ⊤ f c trivial, inner_sub_right, (ρ.isProjection ⊤).inner_self]; ring
  rw [zeroEntry, unif_cond _ (card_pos.1 (Nat.cast_pos.1 pos)), ex_unifOn, ← sub_le_iff_le_add]
  refine (le_div_iff₀ pos).2 (show _ ≤ ∑ c ∈ torusSolutions m, _ from ?_)
  rw [sum_congr rfl fun c _ => term c, sum_add_distrib, sum_const, nsmul_eq_mul, ← inner_sum]
  linarith [(abs_le.1 ((abs_real_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left gauss (norm_nonneg f)))).1]

/-- **Lemma 12.4(b).** The inverse rarely has a zero in the same place. -/
theorem pr_inverse_zeroEntry_le : ((zeroEntry m).pr fun c => ∑ j, m j * (c j : F)⁻¹ = 0) ≤ 3 / (q - 2) := by
  obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.1 ha
  let σ (c : ι → Fˣ) := ∑ l ∈ {i, j}ᶜ, m l * (c l : F)
  let σ' (c : ι → Fˣ) := ∑ l ∈ {i, j}ᶜ, m l * (c l : F)⁻¹
  -- Eliminating `c j` leaves a quadratic equation in `c i`, whose constant term is rarely zero.
  let roots (c : ι → Fˣ) : Finset Fˣ := {z : Fˣ | (m i + σ' c * z) * (m i * z + σ c) = m j ^ 2 * z}
  refine pr_le_of_few_choices hm ha hq hij roots ?_ fun c z z' h h' => mem_filter.2 ⟨mem_univ _, ?_⟩
  · have few (c) : (#(roots c) : ℝ) ≤ 2 + (q - 1) * if σ c = 0 then 1 else 0 := by
      split_ifs with h
      · linarith [card_units_real (F := F), (Nat.cast_le (α := ℝ)).2 (card_le_univ (roots c))]
      · suffices #(roots c) ≤ 2 by simpa using this
        refine not_lt.1 fun three => ?_
        obtain ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.1 three
        have ne {u v : Fˣ} (h : u ≠ v) : (u - v : F) ≠ 0 := sub_ne_zero.2 (mt Units.ext h)
        refine mul_ne_zero (mul_ne_zero (hm i) h) (mul_ne_zero (ne xy) (mul_ne_zero (ne xz) (ne yz))) ?_
        linear_combination (y : F) * z * (y - z) * (mem_filter.1 hx).2 - (x : F) * z * (x - z) * (mem_filter.1 hy).2 +
          (x : F) * y * (x - y) * (mem_filter.1 hz).2
    have rare := pr_sum_eq_zero_le (s := {i, j}ᶜ) (by simp [hik.symm, hjk.symm]) (hm k)
    refine (Law.ex_mono _ few).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
    linarith [(le_div_iff₀' (by linarith)).1 rare]
  · rw [sum_redraw_two hij fun l z => m l * (z : F)⁻¹] at h'
    linear_combination (m i + σ' c * z) * h - m j * z * z' * h' + m i * m j * z' * mul_inv_cancel₀ z.ne_zero +
      m j ^ 2 * z * mul_inv_cancel₀ z'.ne_zero

/-- **Lemma 12.4(c).** The solutions rarely lie in a subspace, unless it contains the whole hyperplane. -/
theorem pr_mem_subspace_le (L : Submodule F (ι → F)) {v : ι → F} (hv : ∑ j, m j * v j = 0) (out : v ∉ L) :
    ((zeroEntry m).pr fun c => (fun j => (c j : F)) ∈ L) ≤ 1 / (q - 2) := by
  classical
  obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  -- The vectors `d i` span the hyperplane, so one of them leaves the subspace.
  let d (i : ι) : ι → F := fun l => (if l = i then m j else 0) - if l = j then m i else 0
  obtain ⟨i, hi⟩ : ∃ i, d i ∉ L := by
    by_contra! all
    have span : m j • v = ∑ i, v i • d i := by
      ext l
      simp [d, sub_mul, mul_comm (v _), hv]
    exact out ((L.smul_mem_iff (hm j)).1 (span ▸ L.sum_mem fun i _ => L.smul_mem _ (all i)))
  have hij : i ≠ j := by rintro rfl; exact hi (by simp only [d, sub_self]; exact L.zero_mem)
  refine pr_le_of_few_choices hm ha hq hij (fun c => {z : Fˣ | ∃ z' : Fˣ,
      m i * z + m j * z' + ∑ l ∈ {i, j}ᶜ, m l * (c l : F) = 0 ∧ (fun l => (update (update c i z) j z' l : F)) ∈ L})
    (Law.ex_le_const _ fun c => Nat.cast_le_one.2 (card_le_one.2 fun z hz w hw => ?_))
    fun c z z' h h' => mem_filter.2 ⟨mem_univ _, z', h, h'⟩
  obtain ⟨z', sz, Lz⟩ := (mem_filter.1 hz).2
  obtain ⟨w', sw, Lw⟩ := (mem_filter.1 hw).2
  by_contra ne
  refine hi ((L.smul_mem_iff (sub_ne_zero.2 (mt Units.ext ne))).1 ?_)
  convert L.smul_mem (m j) (L.sub_mem Lz Lw) using 1
  ext l
  by_cases lj : l = j
  · simp only [d, lj, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, update_self, ite_eq_right hij.symm, ite_true]
    linear_combination sw - sz
  · by_cases li : l = i <;> simp [d, lj, li, hij, mul_comm]

end AESIndependence.InversionColumn
