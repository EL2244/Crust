import ThresholdCircuits.Linear.Profiles
import ThresholdCircuits.Linear.Many

/-!
# The binary expansion of a counterexample, and its powers

We round the coefficients of a counterexample to rationals. Each digit then splits into integer pieces: one multiple of
each short network, and a remainder. The condition on `θ` becomes a bound on an exponential moment, which multiplies
under tensor powers. Nothing in this file depends on the plane.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Matrix

section

variable {α J : Type} [Fintype α] [Fintype J] {D : ℕ} {Γ δ θ : ℝ}

/-- The base of the exponential moment balances the large parts against the small ones. -/
theorem exists_base (δ0 : 0 < δ) (le : δ ≤ Γ) (h : 4 * Γ ^ θ * δ ^ (1 - θ) ≤ 1) :
    ∃ t ≥ (1 : ℝ), t ^ (θ - 1) * Γ ≤ 1 / 4 ∧ t ^ θ * δ ≤ 1 / 4 := by
  have Γ0 := δ0.trans_le le
  have small : (Γ / δ) ^ θ * δ ≤ 1 / 4 := by
    rw [Real.rpow_sub δ0, Real.rpow_one] at h
    rw [Real.div_rpow Γ0.le δ0.le]
    simp only [div_eq_mul_inv] at h ⊢
    linarith
  exact ⟨Γ / δ, (one_le_div δ0).2 le,
    le_of_eq_of_le (by rw [Real.rpow_sub (by positivity), Real.rpow_one]; field_simp) small, small⟩

/-- A multiple of a point of the span is within a fixed distance of an integer combination. -/
theorem exists_integer_combination {G : Fin D → Matrix α α ℝ} {Y} (span : Y ∈ Submodule.span ℝ (Set.range G)) (Q : ℝ) :
    ∃ a : Fin D → ℤ, (Q • Y - ∑ s, (a s : ℝ) • G s).opNorm ≤ ∑ s, (G s).opNorm := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 span
  refine ⟨fun s => ⌊Q * c s⌋, ?_⟩
  simp only [smul_sum, smul_smul, ← sum_sub_distrib, ← sub_smul]
  refine (opNorm_sum_le ..).trans (sum_le_sum fun s _ => (opNorm_smul ..).trans_le ?_)
  exact mul_le_of_le_one_left (opNorm_nonneg _) ((abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)

/-- With a large enough denominator `Q`, rounding raises the moment only from `1/2` to `3/4`. -/
theorem exists_rounded {G : Fin D → Matrix α α ℝ} {Y Z : J → Matrix α α ℝ}
    (span : ∀ j, Y j ∈ Submodule.span ℝ (Set.range G)) (hΓ : ∑ j, (Y j).opNorm ≤ Γ) (hδ : ∑ j, (Z j - Y j).opNorm ≤ δ)
    (δ0 : 0 < δ) (le : δ ≤ Γ) (h : 4 * Γ ^ θ * δ ^ (1 - θ) ≤ 1) :
    ∃ t ≥ (1 : ℝ), ∃ Q > 0, ∃ a : J → Fin D → ℤ, ∑ j, (t ^ (θ - 1) * (∑ s, (a j s : ℝ) • G s).opNorm +
      t ^ θ * (((Q : ℕ) : ℝ) • Z j - ∑ s, (a j s : ℝ) • G s).opNorm) ≤ Q * (3 / 4) := by
  obtain ⟨t, t1, large, small⟩ := exists_base δ0 le h
  refine ⟨t, t1, ?_⟩
  have u0 : 0 ≤ t ^ θ := Real.rpow_nonneg (by linarith) _
  have v0 : 0 ≤ t ^ (θ - 1) := Real.rpow_nonneg (by linarith) _
  generalize t ^ θ = u at *
  generalize t ^ (θ - 1) = v at *
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max 0 (4 * ((u + v) * (Fintype.card J * ∑ s, (G s).opNorm))))
  obtain ⟨Q0, hQ⟩ := max_lt_iff.1 hQ
  choose a close using fun j => exists_integer_combination (span j) Q
  refine ⟨Q, Nat.cast_pos.1 Q0, a, ?_⟩
  have scaled (A : Matrix α α ℝ) : ((Q : ℝ) • A).opNorm = Q * A.opNorm := by simp [opNorm_smul]
  have combination (j : J) : (∑ s, (a j s : ℝ) • G s).opNorm ≤ Q * (Y j).opNorm + ∑ s, (G s).opNorm :=
    le_of_eq_of_le (congrArg _ (by abel)) ((opNorm_sub_le ..).trans (add_le_add (scaled _).le (close j)))
  have remainder (j : J) :
      ((Q : ℝ) • Z j - ∑ s, (a j s : ℝ) • G s).opNorm ≤ Q * (Z j - Y j).opNorm + ∑ s, (G s).opNorm :=
    le_of_eq_of_le (congrArg _ (by rw [smul_sub]; abel)) ((opNorm_add_le ..).trans (add_le_add (scaled _).le (close j)))
  refine (sum_le_sum fun j _ => add_le_add (mul_le_mul_of_nonneg_left (combination j) v0)
    (mul_le_mul_of_nonneg_left (remainder j) u0)).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have half := add_le_add ((mul_le_mul_of_nonneg_left hδ u0).trans small)
    ((mul_le_mul_of_nonneg_left hΓ v0).trans large)
  linarith only [hQ, mul_le_mul_of_nonneg_left half Q0.le]

end

variable {β : Type} [Fintype β] [DecidableEq β] {D j₀ Q : ℕ} {θ t : ℝ}

/-- The identity matrix has binary digits, and the digit `j` is the sum of the `piece j s / Q`. A piece is a function of
the input and the output bits. The remainder (`none`) has slack `θ`, and the other pieces have slack `θ - 1`. -/
structure IsSplitting (piece : Fin j₀ → Option (Fin D) → (β ⊕ β → Bool) → ℤ) (Q : ℕ) (θ t : ℝ) : Prop where
  denominator_pos : 0 < Q
  one_le_base : 1 ≤ t
  digits : ∃ Z : Fin j₀ → (β → Bool) → (β → Bool) → ℤ, (∀ r c, ∑ j, 2 ^ j.1 * Z j r c = if r = c then 1 else 0) ∧
    ∀ j r c, ∑ s, piece j s (Sum.elim c r) = Q * Z j r c
  moment : ∑ j, ∑ b : Bool,
    t ^ (θ - b.toNat) * intNorm (gather Option.isSome (fun s r c => piece j s (Sum.elim c r)) b) ≤ Q * (3 / 4)

/-- The hypotheses of the theorem on crossings give a splitting whose large pieces are multiples of the networks. -/
theorem exists_splitting {G : Fin D → Matrix (β → Bool) (β → Bool) ℝ} {T : Fin D → (β ⊕ β → Bool) → ℤ}
    {Z : Fin j₀ → Matrix (β → Bool) (β → Bool) ℤ} {Y : Fin j₀ → Matrix (β → Bool) (β → Bool) ℝ} {Γ δ : ℝ}
    (value : ∀ s r c, G s r c = T s (Sum.elim c r)) (digits : ∑ j : Fin j₀, (2 : ℤ) ^ j.1 • Z j = 1)
    (span : ∀ j, Y j ∈ Submodule.span ℝ (Set.range G)) (hΓ : ∑ j, (Y j).opNorm ≤ Γ)
    (hδ : ∑ j, ((Z j).map (Int.cast : ℤ → ℝ) - Y j).opNorm ≤ δ) (δ0 : 0 < δ) (le : δ ≤ Γ)
    (h : 4 * Γ ^ θ * δ ^ (1 - θ) ≤ 1) :
    ∃ (piece : _) (Q : ℕ) (t : ℝ) (a : Fin j₀ → Fin D → ℤ),
      IsSplitting piece Q θ t ∧ ∀ j s x, piece j (some s) x = a j s * T s x := by
  obtain ⟨t, t1, Q, Q0, a, moment⟩ := exists_rounded span hΓ hδ δ0 le h
  refine ⟨fun j s x => s.elim (Q * Z j (fun i => x (.inr i)) (fun i => x (.inl i)) - ∑ s, a j s * T s x)
    fun s => a j s * T s x, Q, t, a, ⟨Q0, t1, ⟨Z, fun r c => ?_, fun j r c => ?_⟩, ?_⟩, fun _ _ _ => rfl⟩
  · simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using congrFun (congrFun digits r) c
  · simp [Fintype.sum_option]
  · refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) moment
    simp only [Fintype.sum_bool, intNorm, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, sub_zero]
    congr 3 <;> ext r c <;> simp [gather, Fintype.sum_option, Matrix.sum_apply, value]

variable {piece : Fin j₀ → Option (Fin D) → (β ⊕ β → Bool) → ℤ}

/-- The moment of `N` copies is at most the `N`-th power of the moment. -/
theorem IsSplitting.moment_pow (h : IsSplitting piece Q θ t) (N : ℕ) :
    ∑ p : (Fin N → Fin j₀) × (Fin N → Bool), t ^ (∑ i, (θ - (p.2 i).toNat)) *
      intNorm (gather (fun (s : Fin N → Option (Fin D)) i => (s i).isSome)
        (fun s (r c : Fin N → β → Bool) => ∏ i, piece (p.1 i) (s i) (Sum.elim (c i) (r i))) p.2) ≤
      (Q ^ N : ℕ) * (3 / 4) ^ N := by
  have t0 : 0 < t := by linarith [h.one_le_base]
  rw [Nat.cast_pow, ← mul_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg t0.le _) (opNorm_nonneg _)) h.moment N)
  rw [← Fin.prod_const, Fintype.prod_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => ?_
  rw [Fintype.prod_sum]
  refine sum_le_sum fun b _ => ?_
  rw [prod_mul_distrib, ← Real.rpow_sum_of_pos t0]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg opNorm ?_) (opNorm_tensor_le _)) (by positivity)
  ext r c
  simp only [tensor, gather, of_apply, ← Int.cast_prod, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  by_cases kinds : ∀ i, (s i).isSome = b i <;> simp [funext_iff, kinds]

/-- `N` copies of the identity split into their polynomially many profiles. -/
theorem IsSplitting.splits (h : IsSplitting piece Q θ t) (N : ℕ) {Good : ℝ → _ → Prop}
    (good : ∀ e (s : Fin N → Option (Fin D)), Good (∑ i, (θ - (s i).isSome.toNat))
      fun r c : Fin N → β → Bool => withProfile piece e s fun i => Sum.elim (c i) (r i)) :
    Splits (fun r c => if r = c then 1 else 0) ((3 / 4) ^ N) ((N * j₀ + 1) * (N + 1) ^ (D + 1)) Good := by
  obtain ⟨Z, digits, parts⟩ := h.digits
  let profile (q : (Fin N → Fin j₀) × (Fin N → Option (Fin D))) := (∑ i, (q.1 i).1, histogram q.2)
  choose rep _ hrep using fun o : univ.image profile => mem_image.1 o.2
  refine splits_of_digits (J := Fin N → Fin j₀) (State := Fin N → Option (Fin D)) (Kind := Fin N → Bool)
    (O := univ.image profile) (Z := fun j r c => ∏ i, Z (j i) (r i) (c i))
    (place := fun j => ∑ i, (j i).1) (M := fun q r c => ∏ i, piece (q.1 i) (q.2 i) (Sum.elim (c i) (r i)))
    (kind := fun s i => (s i).isSome) (slack := fun b => ∑ i, (θ - (b i).toNat))
    (name := fun q => ⟨_, mem_image_of_mem profile (mem_univ q)⟩) (place' := (·.1.1))
    (slack' := fun o => ∑ i, (θ - ((rep o).2 i).isSome.toNat)) (pow_pos h.denominator_pos N) h.one_le_base ?_
    (fun r c => ?_) (fun j r c => ?_) (h.moment_pow N) (fun q => ⟨rfl, ?_⟩) fun o => ?_
  · rw [Fintype.card_coe]
    refine (card_le_card (t := range (N * j₀ + 1) ×ˢ Fintype.piFinset fun _ => range (N + 1))
      (image_subset_iff.2 fun q _ => ?_)).trans (by simp)
    simp only [mem_product, Fintype.mem_piFinset, mem_range_succ_iff, profile, histogram]
    refine ⟨(sum_le_sum (g := fun _ => j₀) fun i _ => (q.1 i).2.le).trans ?_, fun s => (card_le_univ _).trans ?_⟩
    all_goals simp
  · simp only [← prod_pow_eq_pow_sum, ← prod_mul_distrib,
      ← Fintype.prod_sum fun i (j : Fin j₀) => 2 ^ j.1 * Z j (r i) (c i), digits, Fintype.prod_boole]
    simp only [← funext_iff]
  · refine (Fintype.prod_sum fun i s => piece (j i) s (Sum.elim (c i) (r i))).symm.trans ?_
    simp only [parts, prod_mul_distrib, Fin.prod_const, Nat.cast_pow]
  · exact sum_of_histogram (congrArg Prod.snd (hrep ⟨profile q, _⟩)) fun s : Option (Fin D) => θ - s.isSome.toNat
  · refine Eq.subst (motive := Good _) (funext₂ fun r c => ?_) (good o.1.1 (rep o).2)
    have states : o.1.2 = histogram (rep o).2 := congrArg Prod.snd (hrep o).symm
    simp only [withProfile, withStates, gather, sum_filter, Fintype.sum_prod_type_right, Subtype.ext_iff, Prod.ext_iff,
      states, profile]
    refine sum_congr rfl fun s _ => ?_
    by_cases e : histogram s = histogram (rep o).2 <;>
      simp only [e, and_true, and_false, ite_true, ite_false, sum_const_zero]

end ThresholdCircuits
