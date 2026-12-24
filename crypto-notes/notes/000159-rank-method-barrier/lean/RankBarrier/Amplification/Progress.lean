import RankBarrier.Amplification.Derivatives
import RankBarrier.Amplification.GenericLine

/-!
# Small exponents can be removed (Proposition 5.2)

If no step from `f` in a direction from the cone lowers the total deficit by more than `γ`, then few exponents at `f` are
small and positive. Indeed the equations of the limit graphs then vary slowly in the directions of the cone (Lemma A.1(b)),
hence in every direction (Lemma A.2). And in the direction `z` itself, their variation counts the exponents (Lemma A.1(a)
and (c)).

The paper has a separate argument for characteristic zero or large. Here that is just the case of derivatives of order one.
-/

noncomputable section

namespace RankBarrier

open Module Filter Finset

variable {F n : Type} [Field F] [Fintype n] {h J : ℕ}

local notation "K" => RationalFn F h

/-- The amount by which the score `r₁(f) + ⋯ + r_J(f)` falls short of its largest possible value. -/
def totalDeficit (N : Matrix n n (MvPolynomial (Fin h) F)) (J : ℕ) (f : Fin h → F) : ℕ :=
  ∑ j ∈ Icc 1 J, deficit (onGenericLine N f) j

variable {N : Matrix n n (MvPolynomial (Fin h) F)} {f : Fin h → F} {X : Set (Fin h → F)} {I : Finset ℕ} {v γ c : ℝ}

/-- The derivative of order `θ` *detects* the exponent `j`: the lowest term of `(1 + s)^j - 1` has degree `θ`. -/
def Detects (L : Type) [Field L] (θ j : ℕ) : Prop :=
  ∃ q : PowerSeries L, PowerSeries.constantCoeff q ≠ 0 ∧ (1 + PowerSeries.X) ^ j = 1 + PowerSeries.X ^ θ * q

theorem detects_mul {L : Type} [Field L] {θ l : ℕ} (hθ : (1 + PowerSeries.X : PowerSeries L) ^ θ = 1 + PowerSeries.X ^ θ)
    (hl : (l : L) ≠ 0) : Detects L θ (θ * l) := by
  refine ⟨∑ i ∈ range l, (1 + PowerSeries.X ^ θ) ^ i, ?_, ?_⟩
  · simpa [← hθ] using hl
  · rw [pow_mul, hθ]
    linear_combination -geom_sum_mul (1 + PowerSeries.X ^ θ : PowerSeries L) l

/-- If the equations are nearly invariant under the derivative of order `θ` in the direction `z`, then there are few
exponents that this order detects. -/
theorem sum_exponentsEqual_le_of_nearlyInvariant {θ : ℕ} (detects : ∀ j : I, Detects K θ j)
    (near : NearlyInvariant (blockSum fun j : I => graphEquations N f j) (lineDeriv genericPoint θ) c) :
    (∑ j ∈ I, exponentsEqual (onGenericLine N f) j : ℕ) ≤ c := by
  choose q ne hq using detects
  set H := blockSum fun j : I => graphEquations N f j
  obtain ⟨S, T, hS, hT, close, maps⟩ := near
  -- Modulo `H`, the derivative is `-π`, where `π` is a nonzero multiple of the projection on each block.
  let π := blockMap fun j : I => PowerSeries.constantCoeff (q j) • (secondHalf : (n ⊕ n → K) →ₗ[K] _)
  have image : H ⊔ S.map π ≤ T := sup_le hT <| by
    rintro _ ⟨u, hu, rfl⟩
    have : lineDeriv genericPoint θ u + π u ∈ H := fun j => lineDeriv_add_secondHalf_mem (hq j) (hS hu j)
    exact (T.add_mem_iff_right (maps u hu)).1 (hT this)
  have kernel : S ⊓ H.comap π ≤ blockSum fun j : I => graphEquations N f j ⊓ (graphEquations N f j).comap secondHalf :=
    fun u hu j => ⟨hS hu.1 j, ((graphEquations N f j).smul_mem_iff (ne j)).1 (hu.2 j)⟩
  have count := sum_le_sum (s := univ) fun (j : I) _ => exponentsEqual_add_finrank_equations_le N f j
  rw [sum_add_distrib, ← finrank_blockSum, ← finrank_blockSum, sum_coe_sort I] at count
  have : ∑ j ∈ I, exponentsEqual (onGenericLine N f) j + finrank K S ≤ finrank K T := by
    have : _ ≤ finrank K H := count
    have := Submodule.finrank_mono image
    have := Submodule.finrank_mono kernel
    have := finrank_sup_map_add_finrank_inf_comap π S H
    omega
  have := (Nat.cast_le (α := ℝ)).2 this
  rw [Nat.cast_add] at this
  linarith

variable [Infinite F]

/-- If no direction from the cone gains more than `γ`, the equations of the limit graphs vary slowly. -/
theorem variesSlowly_graphEquations (cone : IsCone F X) (gain : ∀ x ∈ X, totalDeficit N J f ≤ totalDeficit N J (f + x) + γ)
    (hI : I ⊆ Icc 1 J) : VariesSlowly X (blockSum fun j : I => graphEquations N f j) γ := by
  intro x hx
  obtain ⟨τ, hτ⟩ := ((eventually_all_finset (Icc 1 J)).2 fun j _ => eventually_equations_sweep N f x j).exists
  choose! T small sweeps using hτ
  refine ⟨blockSum fun j : I => T j, ?_, fun u hu k j => sweeps j (hI j.2) _ (hu j) k⟩
  have contains (j) (hj : j ∈ Icc 1 J) : graphEquations N f j ≤ T j := fun φ hφ => by
    convert sweeps j hj φ hφ 0 using 1
    exact funext fun _ => by simp [lineDeriv]
  rw [finrank_blockSum, finrank_blockSum, ← sub_le_iff_le_add', Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  calc _ = ∑ j ∈ I, (finrank K (T j) - finrank K (graphEquations N f j) : ℝ) :=
        sum_coe_sort I fun j => (finrank K (T j) - finrank K (graphEquations N f j) : ℝ)
    _ ≤ ∑ j ∈ Icc 1 J, (finrank K (T j) - finrank K (graphEquations N f j) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hI fun j hj _ => sub_nonneg.2 (Nat.cast_le.2 (Submodule.finrank_mono (contains j hj)))
    _ ≤ ∑ j ∈ Icc 1 J, (deficit (onGenericLine N f) j - deficit (onGenericLine N (f + τ • x)) j : ℝ) :=
        sum_le_sum fun j hj => sub_le_sub_iff.2 (by exact_mod_cast (small j hj).trans_eq (add_comm _ _))
    _ ≤ γ := by
        rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sub_le_iff_le_add']
        exact gain _ (cone τ x hx)

/-- **Proposition 5.2(a).** In characteristic zero or above `J`, the first derivative detects all small exponents. -/
theorem small_exponents_le_of_large_char (cone : IsCone F X) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v)
    (gain : ∀ x ∈ X, totalDeficit N J f ≤ totalDeficit N J (f + x) + γ) (char : ringChar F = 0 ∨ J < ringChar F) :
    (∑ j ∈ Icc 1 J, exponentsEqual (onGenericLine N f) j : ℕ) ≤ v * γ := by
  refine sum_exponentsEqual_le_of_nearlyInvariant (fun ⟨j, hj⟩ => ?_)
    ((variesSlowly_graphEquations cone gain subset_rfl).nearlyInvariant_one ratio hv _)
  have : (j : F) ≠ 0 := fun zero => by
    obtain ⟨pos, le⟩ := mem_Icc.1 hj
    have dvd := (ringChar.spec F j).1 zero
    have := Nat.le_of_dvd pos dvd
    have := Nat.pos_of_dvd_of_pos dvd pos
    omega
  simpa using detects_mul (L := K) (θ := 1) (by simp) (map_natCast (algebraMap F K) j ▸ (map_ne_zero _).2 this)

private theorem sum_sq_pow_le {p : ℝ} (hp : 2 ≤ p) (k : ℕ) : ∑ i ∈ range (k + 1), (p ^ i) ^ 2 ≤ 4 / 3 * (p ^ k) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have : (p ^ k * 2) ^ 2 ≤ (p ^ k * p) ^ 2 := by gcongr
    rw [sum_range_succ, pow_succ p k]
    linarith

/-- **Proposition 5.2(b).** In characteristic `p`, an exponent is detected by the largest power of `p` that divides it. -/
theorem small_exponents_le_of_pos_char (cone : IsCone F X) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v) (hγ : 0 ≤ γ)
    (gain : ∀ x ∈ X, totalDeficit N J f ≤ totalDeficit N J (f + x) + γ) (hJ : J ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    [CharP F p] : (∑ j ∈ Icc 1 J, exponentsEqual (onGenericLine N f) j : ℕ) ≤ 4 * J ^ 2 * (v * γ) := by
  have := charP_of_injective_ringHom (algebraMap F K).injective p
  have := charP_of_injective_ringHom (PowerSeries.C (R := K)).injective p
  choose! order rest coprime factor using fun j (pos : 0 < j) =>
    Nat.exists_eq_pow_mul_and_not_dvd pos.ne' p hp.out.ne_one
  have each (i : ℕ) : (∑ j ∈ Icc 1 J with order j = i, exponentsEqual (onGenericLine N f) j : ℕ) ≤
      8 / 3 * ((p : ℝ) ^ i) ^ 2 * (v * γ) := by
    refine sum_exponentsEqual_le_of_nearlyInvariant (fun ⟨j, hj⟩ => ?_)
      ((variesSlowly_graphEquations cone gain (filter_subset _ _)).nearlyInvariant_pow ratio hv p i _)
    obtain ⟨⟨pos, -⟩, rfl⟩ : (1 ≤ j ∧ j ≤ J) ∧ order j = i := by simpa using hj
    simpa only [← factor j pos] using detects_mul (L := K) (θ := p ^ order j) (by rw [add_pow_char_pow, one_pow])
      (mt (CharP.cast_eq_zero_iff K p _).1 (coprime j pos))
  have bounded (j) (hj : j ∈ Icc 1 J) : order j ∈ range (Nat.log p J + 1) :=
    have ⟨pos, le⟩ := mem_Icc.1 hj
    mem_range_succ_iff.2 (Nat.le_log_of_pow_le hp.out.one_lt ((Nat.le_of_dvd pos ⟨_, factor j pos⟩).trans le))
  rw [← sum_fiberwise_of_maps_to bounded, Nat.cast_sum]
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [← sum_mul, ← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hv hγ)
  have : ((p : ℝ) ^ Nat.log p J) ^ 2 ≤ J ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (Nat.pow_log_le_self p hJ) 2
  linarith [sum_sq_pow_le (p := p) (by exact_mod_cast hp.out.two_le) (Nat.log p J), sq_nonneg (J : ℝ)]

end RankBarrier
