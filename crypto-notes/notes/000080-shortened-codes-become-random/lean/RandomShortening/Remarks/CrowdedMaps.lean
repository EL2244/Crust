import RandomShortening.Bias.Balanced

/-!
# Two of the maps agree too often (Lemma 2.1)

This is the simplest case of the argument of the paper. The rest of the proof does not use it.

Hash the list into `S / 2` buckets with a random linear function, and put two maps in the same class if they send each
row to the same bucket. Draw a map, a second map from its class, and a row. If the list is short then the buckets are
small, and the two maps often agree on the row. But there are few classes, so the maps are almost surely different, and
by small bias different maps rarely agree.
-/

noncomputable section

namespace RandomShortening

open Complexity Cryptography Finset Matrix Module

namespace Crowded

section Classes

variable {Φ C Y : Type} [DecidableEq C] [DecidableEq Y] (maps : Finset Φ) (kind : Φ → C) (value : Φ → Y)

/-- The maps in the class of `φ`. -/
def classOf (φ : Φ) : Finset Φ := {φ' ∈ maps | kind φ' = kind φ}

/-- The chance that a map from the class of `φ` has the same value as `φ`. -/
def agreement (φ : Φ) : ℝ := #(classOf (classOf maps kind φ) value φ) / #(classOf maps kind φ)

variable {maps} in
theorem self_mem_classOf {φ : Φ} (h : φ ∈ maps) : φ ∈ classOf maps kind φ := mem_filter.2 ⟨h, rfl⟩

variable {maps} in
theorem card_classOf_pos {φ : Φ} (h : φ ∈ maps) : (0 : ℝ) < #(classOf maps kind φ) :=
  Nat.cast_pos.2 (card_pos.2 ⟨φ, self_mem_classOf kind h⟩)

theorem sum_inv_card_classOf : ∑ φ ∈ maps, (#(classOf maps kind φ) : ℝ)⁻¹ = #(maps.image kind) := by
  rw [← sum_fiberwise_of_maps_to fun φ h => mem_image_of_mem kind h, card_eq_sum_ones (maps.image kind), Nat.cast_sum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨φ, h, rfl⟩ := mem_image.1 hc
  rw [sum_congr rfl fun φ' h' => show _ = (#(classOf maps kind φ) : ℝ)⁻¹ by simp only [classOf, (mem_filter.1 h').2],
    sum_const, nsmul_eq_mul, Nat.cast_one]
  exact mul_inv_cancel₀ (card_classOf_pos kind h).ne'

/-- On average, one over the chance of agreement is the number of values that the class takes. -/
theorem sum_inv_agreement :
    ∑ φ ∈ maps, (agreement maps kind value φ)⁻¹ = ∑ φ ∈ maps, (#((classOf maps kind φ).image value) : ℝ) :=
  calc _ = ∑ φ ∈ maps, ∑ _ψ ∈ classOf maps kind φ, (#(classOf (classOf maps kind φ) value φ) : ℝ)⁻¹ :=
        sum_congr rfl fun φ _ => by rw [agreement, inv_div, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ = ∑ ψ ∈ maps, ∑ φ ∈ classOf maps kind ψ, (#(classOf (classOf maps kind φ) value φ) : ℝ)⁻¹ :=
        sum_comm' fun φ ψ => by simp only [classOf, mem_filter]; grind
    _ = _ := sum_congr rfl fun ψ _ => .trans
        (sum_congr rfl fun φ h => by simp only [classOf, (mem_filter.1 h).2]) (sum_inv_card_classOf _ _)

/-- If different maps agree at a random row with chance at most `γ`, then agreement is rare unless the classes are many. -/
theorem ex_sum_agreement_le {ι : Type} (row : Law ι) (value : ι → Φ → Y) {γ : ℝ} (nonneg : 0 ≤ γ)
    (apart : ∀ φ ∈ maps, ∀ φ' ∈ maps, φ ≠ φ' → row.pr (fun i => value i φ = value i φ') ≤ γ) :
    row.ex (fun i => ∑ φ ∈ maps, agreement maps kind (value i) φ) ≤ #(maps.image kind) + #maps * γ := by
  classical
  rw [Law.ex_sum, ← sum_inv_card_classOf, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun φ h => ?_
  have pos := card_classOf_pos kind h
  simp only [agreement]
  rw [Law.ex_div_const, div_le_iff₀ pos, add_mul, inv_mul_cancel₀ pos.ne']
  calc _ = ∑ φ' ∈ classOf maps kind φ, row.pr fun i => value i φ' = value i φ := Law.ex_card_filter _ _ _
    _ ≤ ∑ φ' ∈ classOf maps kind φ, ((if φ' = φ then 1 else 0) + γ) := sum_le_sum fun φ' h' => by
        split_ifs with same
        · linarith [row.pr_le_one fun i => value i φ' = value i φ]
        · linarith [apart φ' (mem_filter.1 h').1 φ h same]
    _ = _ := by rw [sum_add_distrib, sum_ite_eq', ite_eq_left (self_mem_classOf kind h), sum_const, nsmul_eq_mul, mul_comm]

end Classes

variable {ι : Type} {K d t : ℕ} {β : ℝ}

/-- The class of a map is what it becomes after hashing. -/
def hashed (H : Matrix (Fin t) (Fin d) F2) (φ : Str K →ₗ[F2] Str d) : Matrix (Fin t) (Fin K) F2 :=
  H * LinearMap.toMatrix' φ

/-- A class takes no more values at a row than there are entries in a bucket, and the buckets are small. -/
theorem ex_card_values_le {maps : Finset (Str K →ₗ[F2] Str d)} {list : Finset (Str d)} {v : Str K}
    (into : ∀ φ ∈ maps, φ v ∈ list) {φ : Str K →ₗ[F2] Str d} (h : φ ∈ maps) :
    (unif (Matrix (Fin t) (Fin d) F2)).ex (fun H => #((classOf maps (hashed H) φ).image (· v))) ≤ 1 + #list / 2 ^ t :=
  calc _ ≤ (unif (Matrix (Fin t) (Fin d) F2)).ex fun H => #{y ∈ list | H *ᵥ y = H *ᵥ φ v} :=
        Law.ex_mono _ fun H => Nat.cast_le.2 <| card_le_card <| image_subset_iff.2 fun φ' h' => by
          simp only [classOf, mem_filter] at h' ⊢
          exact ⟨into φ' h'.1, by simpa [hashed, ← mulVec_mulVec] using congrArg (· *ᵥ v) h'.2⟩
    _ = ∑ y ∈ list, (unif (Matrix (Fin t) (Fin d) F2)).pr fun H => H *ᵥ y = H *ᵥ φ v := Law.ex_card_filter _ _ _
    _ ≤ ∑ y ∈ list, ((if y = φ v then 1 else 0) + 1 / 2 ^ t) := sum_le_sum fun y _ => by
        split_ifs with same
        · exact le_add_of_le_of_nonneg (Law.pr_le_one _ _) (by positivity)
        · simpa using isUniversalHash_mulVec (m := Fin t) y (φ v) same
    _ = _ := by rw [sum_add_distrib, sum_ite_eq', ite_eq_left (into φ h), sum_const, nsmul_eq_mul, mul_one_div]

/-- With small buckets, maps of one class often agree. -/
theorem le_ex_sum_agreement {maps : Finset (Str K →ₗ[F2] Str d)} {list : Finset (Str d)} {v : Str K}
    (into : ∀ φ ∈ maps, φ v ∈ list) {γ : ℝ} (nonneg : 0 ≤ γ) (small : γ * (1 + #list / 2 ^ t) ≤ 1) :
    #maps * γ ≤ (unif (Matrix (Fin t) (Fin d) F2)).ex fun H => ∑ φ ∈ maps, agreement maps (hashed H) (· v) φ := by
  have inverse : (unif (Matrix (Fin t) (Fin d) F2)).ex (fun H => ∑ φ ∈ maps, (agreement maps (hashed H) (· v) φ)⁻¹) ≤
      #maps * (1 + #list / 2 ^ t) := by
    simp only [sum_inv_agreement]
    rw [Law.ex_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun φ h => ex_card_values_le into h
  -- Convexity, by way of the tangent of `1 / x` at `γ`.
  have tangent {x : ℝ} (pos : 0 < x) : 2 * γ ≤ x + γ ^ 2 * x⁻¹ := by
    have : x + γ ^ 2 * x⁻¹ - 2 * γ = (x - γ) ^ 2 / x := by field_simp; ring
    linarith [div_nonneg (sq_nonneg (x - γ)) pos.le]
  have := (unif (Matrix (Fin t) (Fin d) F2)).ex_mono fun H => sum_le_sum fun φ (h : φ ∈ maps) =>
    tangent (x := agreement maps (hashed H) (· v) φ)
      (div_pos (card_classOf_pos _ (self_mem_classOf _ h)) (card_classOf_pos _ h))
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, Law.ex_const, Law.ex_add, Law.ex_const_mul] at this
  linarith [mul_le_mul_of_nonneg_left inverse (sq_nonneg γ),
    mul_le_mul_of_nonneg_left small (mul_nonneg (#maps).cast_nonneg nonneg)]

/-- By Equation (2.1), a map of rank at least `log (1 / β)` kills at most a fraction `5/2 · β` of the rows. -/
theorem pr_agree_le [Fintype ι] [Nonempty ι] {A : Matrix ι (Fin K) F2} (bias : BiasAtMost A β) (nonneg : 0 ≤ β)
    {φ φ' : Str K →ₗ[F2] Str d} (rank : 2⁻¹ ^ finrank F2 (LinearMap.range (φ - φ')) ≤ β) :
    (unif ι).pr (fun i => φ (A i) = φ' (A i)) ≤ 5 / 2 * β := by
  have flat := bias.flat_rows nonneg (LinearMap.ker (φ - φ'))
  rw [codim, ← (φ - φ').finrank_range_add_finrank_ker, Nat.add_sub_cancel] at flat
  simp only [pr_law, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Nat.card_eq_fintype_card, ZMod.card,
    Nat.cast_ofNat] at flat
  linarith

end Crowded

open Crowded in
/-- **Lemma 2.1.** -/
theorem crowdedMaps : CrowdedMaps := by
  intro ι _ _ K d s A β hK hs pos small bias maps list count into far
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have rank (φ) (h : φ ∈ maps) (φ') (h' : φ' ∈ maps) (ne : φ ≠ φ') : 2⁻¹ ^ finrank F2 (LinearMap.range (φ - φ')) ≤ β := by
    have := (Real.logb_le_iff_le_rpow one_lt_two (one_div_pos.2 pos)).1 (far φ h φ' h' ne)
    rw [Real.rpow_natCast, one_div] at this
    rw [inv_pow]
    exact inv_le_of_inv_le₀ pos this
  by_contra short
  have buckets : 4 * β * (1 + #list / 2 ^ t) ≤ 1 := by
    rw [not_lt, le_div_iff₀ (by linarith), pow_succ, ← div_le_iff₀' (by positivity), mul_div_right_comm] at short
    linarith
  have classes : (Fintype.card (Matrix (Fin t) (Fin K) F2) : ℝ) ≤ #maps * β := by
    obtain ⟨φ, h, φ', h', ne⟩ := one_lt_card.1 (count ▸ Nat.one_lt_pow (by omega) (Nat.one_lt_two_pow t.succ_ne_zero))
    have : (2⁻¹ : ℝ) ^ K ≤ β := le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by simpa using Nat.le.intro (φ - φ').finrank_range_add_finrank_ker)) (rank φ h φ' h' ne)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (#maps).cast_nonneg)
    rw [← Fintype.card_congr (of (m := Fin t) (n := Fin K) (α := F2)), count]
    push_cast
    rw [← mul_pow, pow_succ, mul_inv_cancel_right₀ two_ne_zero, pow_right_comm]
    simp
  have often := (unif ι).const_le_ex fun i => le_ex_sum_agreement (into · · i) (by linarith) buckets
  rw [Law.ex_comm] at often
  have rarely := often.trans <| Law.ex_le_const _ (c := #maps * β + #maps * (5 / 2 * β)) fun H =>
    (ex_sum_agreement_le maps (hashed H) (unif ι) (fun i φ => φ (A i)) (by linarith)
      fun φ h φ' h' ne => pr_agree_le bias pos.le (rank φ h φ' h' ne)).trans
      (add_le_add ((Nat.cast_le.2 (card_le_univ _)).trans classes) le_rfl)
  linarith [(Nat.cast_pos.2 Fintype.card_pos).trans_le classes]

end RandomShortening
