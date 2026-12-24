import LovaszSchrijver.Safe.DimensionCount
import LovaszSchrijver.Safe.Correction

/-!
# The fake average (Section 5.3)

This file puts the two halves of the argument together. Given a set `H` of functions of `σ`, most selectors admit a
linear functional that treats `H` as an average over solutions would. It ignores the points that show a violation, and it
is nonnegative on the members of `H` that are conical juntas up to a relative error. Both properties are exact, so they
survive coefficients of any size.
-/

noncomputable section

namespace LSLowerBound
open Finset

/-- On the good points, `f` is a conical junta of degree `k` up to the relative error `ε`. -/
def NearJunta {ι : Type} (k : ℕ) (ε : ℝ) (good : Set (ι → Bool)) (f : (ι → Bool) → ℝ) : Prop :=
  ∃ J, ConicalJunta k J ∧ ∀ σ ∈ good, |f σ - J σ| ≤ ε * J σ

variable {E K : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] {D k r : ℕ} {N δ : ℝ}

/-- For each cell `s` of rows, `Λ s` is a fake average for the functions in `H`. -/
structure IsFakeAverage (P : PseudoDensity E D N) (κ : E → K) (k : ℕ) (δ : ℝ) (good : Set (E × K → Bool))
    (H : Finset ((E × K → Bool) → ℝ)) (Λ : (E → Bool) → ((E × K → Bool) → ℝ) →ₗ[ℝ] ℝ) : Prop where
  /-- The whole span of the unsafe terms is level. -/
  level : ∀ s, ∀ f ∈ Submodule.span ℝ (H : Set ((E × K → Bool) → ℝ)), ∀ U : Finset E, #U ≤ 2 * k →
    (∀ σ ∈ good, P.Safe U (decode κ s σ) → f σ = 0) → Λ s f = 0
  nonneg : ∀ s, ∀ f ∈ H, NearJunta k (1 / N ^ 4) good f → 0 ≤ Λ s f
  /-- A positive value comes from a piece on few edges, which counts whenever it is safe. -/
  pos : ∀ f ∈ H, NearJunta k (1 / N ^ 4) good f → ∀ σ ∈ good, 0 < f σ →
    ∃ U : Finset E, #U ≤ k ∧ ∀ s, P.Safe U (decode κ s σ) → 0 < Λ s f
  /-- An inequality of Cauchy–Schwarz type that holds with the factor `δ` to spare carries over. Only the squares need this. -/
  cauchy : ∀ s, ∀ f ∈ H, ∀ g ∈ H, ∀ g' ∈ H, NearJunta k (1 / N ^ 4) good g → NearJunta k (1 / N ^ 4) good g' →
    (∀ σ ∈ good, 4 * f σ ^ 2 ≤ δ ^ 2 * (g σ * g' σ)) →
    ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 2 * α * β * Λ s f ≤ α ^ 2 * Λ s g + β ^ 2 * Λ s g'

/-- The pseudo-expectation after the correction `w`. -/
def PseudoDensity.corrected {ι : Type} [Fintype ι] [DecidableEq ι] (P : PseudoDensity ι D N) (w : (ι → Bool) → ℝ) :
    ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := P.pE fun σ => w σ * f σ
  map_add' f g := by simp only [Pi.add_apply, mul_add, P.pE_add]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, P.pE_const_mul, RingHom.id_apply]

theorem PseudoDensity.corrected_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {P : PseudoDensity ι D N} {l : ℕ}
    {w f : (ι → Bool) → ℝ} {H : Set ((ι → Bool) → ℝ)} (level : ∀ g ∈ H, P.Level l fun σ => w σ * g σ)
    (hf : f ∈ Submodule.span ℝ H) {U : Finset ι} (hU : #U ≤ l) (zero : ∀ σ, P.Safe U σ → w σ * f σ = 0) :
    P.corrected w f = 0 := by
  classical
  let seen : (ι → Bool) → ℝ := fun σ => if P.Safe U σ then 0 else 1
  have dep : DependsOn seen U := fun σ τ e =>
    if_congr ⟨P.safe_congr e, P.safe_congr fun i hi => (e i hi).symm⟩ rfl rfl
  have : Submodule.span ℝ H ≤ LinearMap.ker (P.corrected fun σ => w σ * seen σ) := Submodule.span_le.2 fun g hg =>
    (P.pE_congr fun σ => mul_right_comm ..).trans (level g hg U seen hU dep fun _ safe => ite_eq_left safe)
  refine (P.pE_congr fun σ => ?_).trans (LinearMap.mem_ker.1 (this hf))
  by_cases safe : P.Safe U σ
  · simp only [zero σ safe, seen, ite_eq_left safe, mul_zero, zero_mul]
  · simp only [seen, ite_eq_right safe, mul_one]

/-- **The space of errors** (Definition 6.1). There is a small set `W`, independent of the selector, such that a correction
which keeps `W` level gives a fake average. It consists of `H` and of the relative errors. -/
theorem exists_errors (P : PseudoDensity E D N) (good : Set (E × K → Bool)) (H : Finset ((E × K → Bool) → ℝ))
    (δ0 : 0 ≤ δ) (few : 4 * N ^ 2 * δ * #(narrow (E × K) k) ≤ 1) :
    ∃ W : Finset ((E × K → Bool) → ℝ), #W ≤ #H + #H + #H * (#H * #H) ∧
      ∀ κ w, (∀ s, (P.select κ s).IsCorrection (2 * k) good w) →
        (∀ s, ∀ f ∈ W, (P.select κ s).Level (2 * k) fun σ => w σ * f σ) →
        IsFakeAverage P κ k δ good H fun s => (P.select κ s).corrected w := by
  classical
  have (f : (E × K → Bool) → ℝ) :
      ∃ J, ConicalJunta k J ∧ (NearJunta k (1 / N ^ 4) good f → ∀ σ ∈ good, |f σ - J σ| ≤ 1 / N ^ 4 * J σ) := by
    by_cases near : NearJunta k (1 / N ^ 4) good f
    exacts [near.imp fun J h => ⟨h.1, fun _ => h.2⟩, ⟨_, .const le_rfl, fun h => (near h).elim⟩]
  choose J junta close using this
  choose G mean_junta le_mean mean_le using fun g g' => (junta g).exists_geometricMean (junta g')
  refine ⟨H ∪ H.image (fun f σ => (f σ - J f σ) / J f σ) ∪ image₂ (fun f g σ => f σ / G g.1 g.2 σ) H (H ×ˢ H), ?_,
    fun κ w hw level => ?_⟩
  · exact (card_union_le ..).trans (add_le_add ((card_union_le ..).trans (add_le_add le_rfl card_image_le))
      ((card_image₂_le ..).trans_eq (by rw [card_product])))
  have large := (hw default).large
  have degree := (hw default).degree
  have half (s) (f) (hf : f ∈ H) (near) : (P.select κ s).pE (J f) ≤ 2 * (P.select κ s).corrected w f :=
    (hw s).pE_le ((junta f).mono (by omega)) (close f near)
      (level s _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hf))))
  have bounds (f) (near : NearJunta k (1 / N ^ 4) good f) (σ) (hσ : σ ∈ good) : 0 ≤ f σ ∧ f σ ≤ 2 * J f σ := by
    have := abs_le.1 ((close f near σ hσ).trans (mul_le_of_le_one_left ((junta f).nonneg σ)
      (div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity))))
    constructor <;> linarith [this.1, this.2]
  have nonneg (s f) : 0 ≤ (P.select κ s).pE (J f) := PseudoDensity.pE_nonneg _ (junta f) (by omega)
  refine ⟨fun s f hf U hU zero => ?level, fun s f hf near => by linarith [half s f hf near, nonneg s f],
    fun f hf near σ hσ pos => ?pos, fun s f hf g hg g' hg' near near' small α β α0 β0 => ?cauchy⟩
  case level =>
    refine PseudoDensity.corrected_eq_zero (fun g hg => level s g (mem_union_left _ (mem_union_left _ hg))) hf
      (U := U.image fun e => (e, κ e)) (card_image_le.trans hU) fun σ safe => ?_
    by_cases hσ : σ ∈ good
    · rw [zero σ hσ (edgesOf_image κ U ▸ safe), mul_zero]
    · rw [(hw s).vanishes σ hσ, zero_mul]
  case pos =>
    obtain ⟨U, hU, witness⟩ := (junta f).exists_witness (D := D) (N := N) (z := σ) (by omega)
      (by linarith [(bounds f near σ hσ).2])
    exact ⟨edgesOf κ U, (card_edgesOf_le κ U).trans hU, fun s safe => by
      linarith [witness (P.select κ s) safe, half s f hf near]⟩
  case cauchy =>
    have error : |(P.select κ s).corrected w f| ≤ 2 * N ^ 2 * δ * (P.select κ s).pE (G g g') := by
      refine (hw s).abs_pE_le δ0 (mean_junta g g') (fun σ hσ => ?_)
        (level s _ (mem_union_right _ (mem_image₂_of_mem hf (mk_mem_product hg hg'))))
      have : g σ * g' σ ≤ 4 * G g g' σ ^ 2 := by
        linarith [le_mean g g' σ, mul_le_mul (bounds g near σ hσ).2 (bounds g' near' σ hσ).2 (bounds g' near' σ hσ).1
          (by linarith [(junta g).nonneg σ])]
      exact abs_le_of_sq_le_sq (by linarith [small σ hσ, mul_le_mul_of_nonneg_left this (sq_nonneg δ)])
        (mul_nonneg δ0 ((mean_junta g g').nonneg σ))
    have means := (P.select κ s).pE_nonneg (mean_le g g' α β) degree
    simp only [PseudoDensity.pE_sub, PseudoDensity.pE_const_mul, PseudoDensity.pE_add, sub_nonneg] at means
    have := nonneg s g
    have := nonneg s g'
    set total := α ^ 2 * (P.select κ s).pE (J g) + β ^ 2 * (P.select κ s).pE (J g') with e
    have : 0 ≤ total := by positivity
    calc _ ≤ 2 * α * β * (2 * N ^ 2 * δ * (P.select κ s).pE (G g g')) := by gcongr; exact le_of_abs_le error
      _ = 2 * N ^ 2 * δ * (2 * α * β * (P.select κ s).pE (G g g')) := by ring
      _ ≤ 2 * N ^ 2 * δ * (#(narrow (E × K) k) * total) := by gcongr
      _ = 4 * N ^ 2 * δ * #(narrow (E × K) k) * (total / 2) := by ring
      _ ≤ 1 * (total / 2) := by gcongr
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (half s g hg near) (sq_nonneg α),
          mul_le_mul_of_nonneg_left (half s g' hg' near') (sq_nonneg β)]

/-- **Generic selectors.** If almost all points are good, and `H` has far fewer members than there are ways to select the
blocks of `r` edges, then at least half of the selectors admit a fake average for `H`. The number `S` bounds that of the
narrow sets. -/
theorem most_selectors_generic [Nonempty K] (P : PseudoDensity E D N) (good : Set (E × K → Bool))
    (H : Finset ((E × K → Bool) → ℝ)) {M S : ℝ} (degree : 2 * k + r ≤ D) (large : 100 ≤ N) (width : 2 ^ (2 * k) ≤ N)
    (edges : 2 ^ Fintype.card E ≤ N) (few : #(narrow (E × K) (2 * k)) ≤ S) (δ0 : 0 ≤ δ) (hδ : 4 * N ^ 2 * δ * S ≤ 1)
    (hM : N ^ 10 * S ≤ M) (hH : #H ≤ M) (guesses : M ^ 4 ≤ Fintype.card K ^ r)
    (rare : (unif (E × K → Bool)).pr (· ∉ good) ≤ 1 / N ^ 4 / 2) :
    ((unif (E → K)).pr fun κ => ¬∃ Λ, IsFakeAverage P κ k δ good H Λ) ≤ 1 / 2 := by
  classical
  have S1 : 1 ≤ S := le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨∅, by simp⟩)) few
  have M100 : 100 ≤ M := large.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans
    ((le_mul_of_one_le_right (by positivity) S1).trans hM))
  have fewer : #(narrow (E × K) k) ≤ S :=
    le_trans (Nat.cast_le.2 (card_le_card fun U hU => by rw [mem_narrow] at *; omega)) few
  obtain ⟨W, cardW, fake⟩ := exists_errors (k := k) P good H δ0 (le_trans (by gcongr) hδ)
  -- Restricting the errors to the good points costs nothing, because these do not depend on the selector.
  let W' := (insert 1 W).image fun f σ => if σ ∈ good then f σ else 0
  have cardW' : (#W' : ℝ) ≤ 2 * M ^ 3 :=
    calc _ ≤ ((#H + #H + #H * (#H * #H) + 1 : ℕ) : ℝ) :=
          Nat.cast_le.2 (card_image_le.trans ((card_insert_le ..).trans (Nat.succ_le_succ cardW)))
      _ ≤ M + M + M * (M * M) + 1 := by push_cast; gcongr
      _ ≤ _ := by nlinarith [mul_le_mul M100 M100 (by norm_num) (by linarith)]
  obtain ⟨φ, level, close⟩ := exists_correction P W' degree
  have generic (κ) (typical : ((unif (E × K → Bool)).ex fun σ => (φ κ σ - 1) ^ 2) ≤ (1 / N ^ 4 / 2) ^ 2) :
      ∃ Λ, IsFakeAverage P κ k δ good H Λ := by
    let w : (E × K → Bool) → ℝ := fun σ => if σ ∈ good then φ κ σ else 0
    have level (s) (f) (hf : f ∈ insert 1 W) : (P.select κ s).Level (2 * k) fun σ => w σ * f σ := by
      simpa only [w, mul_ite, ite_mul, mul_zero, zero_mul] using level κ s _ (mem_image_of_mem _ hf)
    have : ((unif (E × K → Bool)).ex fun σ => |φ κ σ - 1|) ≤ 1 / N ^ 4 / 2 :=
      le_of_abs_le (abs_le_of_sq_le_sq ((Law.ex_sq_le ..).trans (by simpa only [sq_abs] using typical)) (by positivity))
    have near_one : ((unif (E × K → Bool)).ex fun σ => |w σ - 1|) ≤ 1 / N ^ 4 := by
      refine le_trans ?_ ((add_le_add this rare).trans_eq (add_halves _))
      rw [Law.pr_eq, ← Law.ex_add]
      exact Law.ex_mono _ fun σ => by by_cases hσ : σ ∈ good <;> simp [w, hσ]
    exact ⟨_, fake κ w (fun s => ⟨by omega, width, large, near_one, fun σ hσ => ite_eq_right hσ,
      by simpa only [Pi.one_apply, mul_one] using level s 1 (mem_insert_self ..)⟩)
      fun s f hf => level s f (mem_insert_of_mem hf)⟩
  calc _ ≤ (unif (E → K)).pr fun κ => (1 / N ^ 4 / 2) ^ 2 < (unif (E × K → Bool)).ex fun σ => (φ κ σ - 1) ^ 2 :=
        Law.pr_mono _ fun κ h => not_le.1 (mt (generic κ) h)
    _ ≤ _ := Law.pr_gt_le _ (fun κ => Law.ex_nonneg _ _ fun σ => sq_nonneg _) (by positivity)
    _ ≤ N * S * (2 * M ^ 3) / M ^ 4 / (1 / N ^ 4 / 2) ^ 2 := by gcongr ?_ / _; exact close.trans (by gcongr)
    _ = 8 * N ^ 9 * S / M := by field_simp; norm_num
    _ ≤ 8 * N ^ 9 * S / (N ^ 10 * S) := by gcongr
    _ = 8 / N := by field_simp
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith

end LSLowerBound
