import PermutedCodes.FunctionField.Places

/-!
# A function has at most `[F : K(x)]` zeros

Distinct places are independent: a function can have a given order at one of them and vanish to high order at finitely
many others. So each zero `P` of `x` contributes its own `ord x * deg P` functions that are independent modulo `x`, and
the total is at most `[F : K(x)]` (Stichtenoth, Section 1.3). In particular there are finitely many zeros, and every
place has finite degree.
-/

noncomputable section

namespace PermutedCodes

open Finset Module
open IsLocalRing (ResidueField)
open scoped IntermediateField

variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] {x f : F}

/-- A space in which independent families have bounded size is finite-dimensional. -/
theorem finiteDimensional_of_bounded {M : Type} [AddCommGroup M] [Module K M] (n : ℕ)
    (h : ∀ d (v : Fin d → M), LinearIndependent K v → d ≤ n) : FiniteDimensional K M :=
  rank_lt_aleph0_iff.1 <| not_le.1 fun infinite =>
    let ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := n + 1) (Cardinal.natCast_le_aleph0.trans infinite)
    n.not_succ_le_self (h _ v hv)

namespace Place

variable (P : Place K F)

/-! ## Weak approximation -/

/-- If one valuation ring lies in another, then the valuations are proportional. -/
theorem exists_ratio {F' : Type} [Field F'] [Algebra K F'] (P' : Place K F') (φ : F →+* F')
    (h : ∀ f, 0 ≤ P.ord f → 0 ≤ P'.ord (φ f)) : ∃ e, 0 ≤ e ∧ ∀ f, P'.ord (φ f) = e * P.ord f := by
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq 1
  refine ⟨P'.ord (φ t), h t (by omega), fun f => ?_⟩
  by_cases f0 : f = 0
  · simp [f0]
  have unit : P.ord (f / t ^ P.ord f) = 0 := by simp [P.ord_div f0 (zpow_ne_zero _ t0), ht]
  have le := h _ unit.ge
  have ge := h (f / t ^ P.ord f)⁻¹ (by rw [ord_inv, unit, neg_zero])
  rw [map_inv₀, ord_inv] at ge
  rw [map_div₀, P'.ord_div (by simpa using f0) ((map_ne_zero φ).2 (zpow_ne_zero _ t0)), map_zpow₀, ord_zpow] at le ge
  linarith

variable {P} in
/-- A place is determined by the functions that have a pole there. -/
private theorem eq_of_poles {Q : Place K F} (h : ∀ f, P.ord f < 0 ↔ Q.ord f < 0) : P = Q := by
  obtain ⟨e, nonneg, he⟩ := P.exists_ratio Q (.id F) fun f => (le_iff_le_iff_lt_iff_lt.2 (h f)).1
  obtain ⟨t, -, ht⟩ := Q.exists_ord_eq 1
  obtain rfl : e = 1 := Int.eq_one_of_mul_eq_one_right nonneg ((he t).symm.trans ht)
  refine Place.ext (Valuation.ext fun f => ?_)
  by_cases f0 : f = 0
  · simp [f0]
  · rw [P.valuation_eq f0, Q.valuation_eq f0, show Q.ord f = _ from he f, one_mul]

/-- The absolute value `2 ^ -ord f`. -/
private def abs : AbsoluteValue F ℝ where
  toFun f := WithZeroMulInt.toNNReal two_ne_zero (P.valuation f)
  map_mul' := by simp
  nonneg' := by simp
  eq_zero' := by simp
  add_le' f g := by
    have mono := (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone
    exact_mod_cast ((mono (P.valuation.map_add f g)).trans_eq mono.map_max).trans (max_le le_self_add le_add_self)

private theorem one_lt_abs : 1 < P.abs f ↔ P.ord f < 0 := by
  rw [← not_le, ← not_le, ← P.mem_ring]
  exact (NNReal.coe_le_one.trans (WithZeroMulInt.toNNReal_le_one_iff one_lt_two)).not

private theorem exists_zero_and_poles (S : Finset (Place K F)) (hP : P ∈ S) :
    ∃ y, 0 < P.ord y ∧ ∀ Q ∈ S, Q ≠ P → Q.ord y < 0 := by
  obtain ⟨y, pole, zeros⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv (v := fun Q : S => Q.1.abs)
    (fun Q => let ⟨t, t0, ht⟩ := Q.1.exists_ord_eq (-1); ⟨t, t0, (Q.1.one_lt_abs.2 (by omega)).ne'⟩)
    (fun Q R ne same => ne (Subtype.ext (eq_of_poles fun f => by rw [← one_lt_abs, ← one_lt_abs, same.one_lt_iff]))) ⟨P, hP⟩
  replace pole := P.one_lt_abs.1 pole
  refine ⟨y⁻¹, by simpa using pole, fun Q hQ ne => Q.one_lt_abs.1 ?_⟩
  rw [map_inv₀, one_lt_inv₀ (Q.abs.pos (P.ne_zero_of_ord_ne_zero pole.ne))]
  exact zeros ⟨Q, hQ⟩ (by simpa using ne)

/-- **Weak approximation.** Some function has any given order at `P`, and as high an order as we like at finitely many other
places. -/
theorem exists_isolating (a : ℤ) (Q : ι → Place K F) (n : ι → ℤ) :
    ∃ h, h ≠ 0 ∧ P.ord h = a ∧ ∀ i, Q i ≠ P → n i ≤ (Q i).ord h := by
  classical
  obtain ⟨y, zero, poles⟩ := P.exists_zero_and_poles (insert P (univ.image Q)) (by simp)
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq a
  obtain ⟨ne, unit⟩ := ord_add_of_mem (P := P) (g := y) one_ne_zero (P.mem_of_le_ord (by rw [ord_one]; omega))
  let m := univ.sup fun i => (n i - (Q i).ord t).toNat
  refine ⟨t / (1 + y) ^ m, div_ne_zero t0 (pow_ne_zero _ ne), ?_, fun i hi => ?_⟩
  · simp [P.ord_div t0 (pow_ne_zero _ ne), unit, ht]
  have pole := poles (Q i) (by simp) hi
  have large : (n i - (Q i).ord t).toNat ≤ m := le_sup (f := fun i => (n i - (Q i).ord t).toNat) (mem_univ i)
  have : m * (Q i).ord y ≤ m * -1 := mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [(Q i).ord_div t0 (pow_ne_zero _ ne), ord_pow, add_comm,
    (ord_add_of_mem ((Q i).ne_zero_of_ord_ne_zero pole.ne) (mem_of_le (Q i).one_mem pole)).2]
  omega

end Place

/-! ## Counting the zeros -/

variable [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FunctionField K F]

/-- Let `x` vanish to order `e i` at distinct places `P i`, each with `d i` independent residues. The products of these with
functions of orders `0, …, e i - 1` that isolate `P i` are independent modulo `x`. -/
private theorem sum_mul_le_finrank (x0 : x ≠ 0) (P : ι → Place K F) (distinct : Function.Injective P) (e d : ι → ℕ)
    (he : ∀ i, (P i).ord x = e i) (hd : ∀ i, ∃ v : Fin (d i) → ResidueField (P i).ring, LinearIndependent K v) :
    ∑ i, e i * d i ≤ finrank K⟮x⟯ F := by
  classical
  choose v independent using hd
  choose s regular hs using fun i j => Subtype.exists.1 ((P i).residue_surjective (v i j))
  choose h h0 order high using fun i (k : ℕ) => (P i).exists_isolating k (fun p : ι × Fin (d i) => P p.1)
    fun p => e p.1 - (P p.1).ord (s i p.2)
  have here (i) (k : ℕ) (j) : h i k * s i j ∈ (P i).atLeast k :=
    Place.mul_mem (m := k) (n := 0) ((P i).mem_of_le_ord (order i k).ge) (regular i j)
  have elsewhere {i i'} (ne : i' ≠ i) (k j) : h i k * s i j ∈ (P i').atLeast (e i') := by
    simpa using Place.mul_mem ((P i').mem_of_le_ord (high i k (i', j) (distinct.ne ne)))
      ((P i').mem_of_le_ord (f := s i j) le_rfl)
  have key : IndependentMod K (⨅ i, (P i).ring.toSubring) x
      fun p : Σ p : Σ i, Fin (e i), Fin (d p.1) => h p.1.1 p.1.2 * s p.1.1 p.2 := by
    refine ⟨fun a => Subring.mem_iInf.2 fun i => (P i).const_mem a, fun ⟨⟨i, k⟩, j⟩ => Subring.mem_iInf.2 fun i' => ?_,
      fun c hc ⟨⟨i, k⟩, j⟩ => ?_⟩
    · obtain rfl | ne := eq_or_ne i' i
      exacts [Place.mem_of_le (m := 0) (here _ k j) (by omega), Place.mem_of_le (m := 0) (elsewhere ne k j) (by omega)]
    -- Modulo functions of order above `k` at `P i`, only the terms of index `(i, k)` are left.
    have total := Place.mul_mem (m := 0) (Subring.mem_iInf.1 hc i) ((P i).mem_of_le_ord (he i).ge)
    rw [div_mul_cancel₀ _ x0, zero_add, Fintype.sum_sigma] at total
    change Fin (d i) at j
    induction k using (InvImage.wf Fin.val wellFounded_lt).induction generalizing j with | _ k ih
    have left : ∑ j, c ⟨⟨i, k⟩, j⟩ • (h i k * s i j) ∈ (P i).atLeast (k + 1) := by
      rw [← add_sum_erase _ _ (mem_univ ⟨i, k⟩)] at total
      refine (Submodule.add_mem_iff_left _ (sum_mem fun ⟨i', k'⟩ other => sum_mem fun j _ => ?_)).1
        (Place.mem_of_le total (by omega))
      obtain rfl | ne := eq_or_ne i i'
      · obtain lt | gt : k'.1 < k ∨ k.1 < k' := Nat.lt_or_gt_of_ne (by simpa [Fin.val_inj] using other)
        · rw [ih k' lt j, zero_smul]; exact zero_mem _
        · exact Submodule.smul_mem _ _ (Place.mem_of_le (here i k' j) (by omega))
      · exact Submodule.smul_mem _ _ (Place.mem_of_le (elsewhere ne k' j) (by omega))
    simp only [← mul_smul_comm, ← mul_sum, Place.mul_mem_iff (h0 i k), order, add_sub_cancel_left] at left
    refine Fintype.linearIndependent_iff.1 (independent i) (fun j => c ⟨⟨i, k⟩, j⟩) ?_ j
    simp only [← hs, ← map_smul, ← map_sum, Place.residue_eq_zero]
    simpa using left
  simpa [Fintype.sum_sigma] using key.card_le (Subring.mem_iInf.2 fun i => (P i).mem_ring.2 (by simp [he])) x0

namespace Place

variable (P : Place K F)

instance : FiniteDimensional K (ResidueField P.ring) :=
  let ⟨t, t0, ht⟩ := P.exists_ord_eq 1
  finiteDimensional_of_bounded (finrank K⟮t⟯ F) fun d v hv => by
    simpa using sum_mul_le_finrank t0 (fun _ : Unit => P) (fun _ _ _ => rfl) 1 (fun _ => d) (fun _ => ht) fun _ => ⟨v, hv⟩

theorem degree_pos : 0 < P.degree := finrank_pos

end Place

/-- **A function has at most `[F : K(x)]` zeros,** counted with their orders and degrees. -/
theorem sum_zeros_le_finrank (S : Finset (Place K F)) (hS : ∀ P ∈ S, 0 < P.ord x) :
    ∑ P ∈ S, P.ord x * P.degree ≤ finrank K⟮x⟯ F := by
  by_cases x0 : x = 0
  · simp [x0]
  have nat (P : S) : P.1.ord x = (P.1.ord x).toNat := (Int.toNat_of_nonneg (hS P P.2).le).symm
  have := sum_mul_le_finrank x0 (fun P : S => P.1) Subtype.val_injective _ (fun P => P.1.degree) nat fun P =>
    ⟨_, (finBasis K (ResidueField P.1.ring)).linearIndependent⟩
  refine le_trans (le_of_eq ?_) (Int.ofNat_le.2 this)
  simp only [Nat.cast_sum, Nat.cast_mul, ← nat]
  exact (sum_coe_sort S _).symm

variable (K) in
/-- A function has finitely many zeros and poles. -/
theorem finite_ord_ne_zero (f : F) : {P : Place K F | P.ord f ≠ 0}.Finite := by
  have zeros (x : F) : {P : Place K F | 0 < P.ord x}.Finite := by
    by_contra infinite
    obtain ⟨S, hS, card⟩ := Set.Infinite.exists_subset_card_eq infinite (finrank K⟮x⟯ F + 1)
    have le : ∑ _ ∈ S, (1 : ℤ) ≤ ∑ P ∈ S, P.ord x * P.degree :=
      sum_le_sum fun P hP => Int.mul_pos (hS hP) (Int.natCast_pos.2 P.degree_pos)
    simpa [card] using le.trans (sum_zeros_le_finrank S fun P hP => hS hP)
  exact ((zeros f).union (zeros f⁻¹)).subset fun P (hP : _ ≠ _) => by simp; omega

end PermutedCodes
