import ConcreteGap.Extraction.Field
import ConcreteGap.Extraction.Excess
import ConcreteGap.Extraction.Hash.Expander

/-!
# The condenser loses almost nothing

Up to powers of the Frobenius map, the outputs of the condenser are the values at `ξ` of the polynomials of an expander.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Polynomial

/-- A string is determined by the field elements into which it is cut. -/
theorem Modulus.eq_of_elements_eq {P : Modulus} {d : ℕ} {x y : ℕ → F2}
    (same : ∀ h < d, P.ofBits (skip (h * P.degree) x) = P.ofBits (skip (h * P.degree) y)) {i : ℕ} (hi : i < d * P.degree) :
    x i = y i := by
  have pos : 0 < P.degree := Nat.pos_of_ne_zero fun zero => by simp [zero] at hi
  have := P.ofBits_inj.1 (same (i / P.degree) ((Nat.div_lt_iff_lt_mul pos).2 hi)) _ (Nat.mod_lt i pos)
  rwa [skip, skip, Nat.div_add_mod'] at this

namespace Hash
variable (H : Hash) (d : ℕ)

/-- The `k`-th polynomial of the input `Y`. -/
def twisted (Y : ℕ → H.F.Residue) (k : ℕ) : H.F.Residue[X] :=
  ∑ h ∈ range d, monomial (2 ^ ((H.F.degree - H.η) * k) * h % H.C) (Y h ^ 2 ^ ((H.F.degree - H.η) * k))

theorem eval_twisted (le : H.η ≤ H.F.degree) (field : H.F.IsField) (Y : ℕ → H.F.Residue) (k : ℕ) (ξ : H.F.Residue) :
    (H.twisted d Y k).eval ξ = H.condense d ξ Y k ^ 2 ^ ((H.F.degree - H.η) * k) := by
  have : Fact (Irreducible H.F.poly) := ⟨field⟩
  have back : (ξ ^ 2 ^ (H.η * k)) ^ 2 ^ ((H.F.degree - H.η) * k) = ξ := by
    rw [← pow_mul, ← pow_add, ← add_mul, Nat.add_sub_cancel' le, pow_mul 2, ← H.F.card_residue]
    exact FiniteField.pow_card_pow k ξ
  rw [twisted, condense, sum_pow_char_pow, eval_finsetSum]
  exact sum_congr rfl fun h _ => by rw [eval_monomial, mul_pow, pow_right_comm (ξ ^ _), back]

theorem aeval_twisted {L : Type} [CommRing L] [CharP L 2] [Algebra H.F.Residue L] {ϑ : L} (root : ϑ ^ H.C = 1)
    (Y : ℕ → H.F.Residue) (k : ℕ) :
    aeval ϑ (H.twisted d Y k) = aeval ϑ (∑ h ∈ range d, monomial h (Y h)) ^ (2 ^ (H.F.degree - H.η)) ^ k := by
  rw [twisted, map_sum, map_sum, ← pow_mul, sum_pow_char_pow]
  exact sum_congr rfl fun h _ => by
    rw [aeval_monomial, aeval_monomial, ← pow_eq_pow_mod _ root, mul_pow, map_pow, pow_mul' ϑ]

/-- The paper's `ε'`, the fraction of any set that the condenser may lose. -/
def smallLoss : ℚ := H.C * (H.f - 1 : ℕ) / 2 ^ H.η

/-- The paper's `ε''`, the further fraction that it may lose for each element of the set. -/
def crowding : ℚ := H.C / (2 ^ H.F.degree * (2 ^ (H.F.degree - H.η)) ^ (H.f - 1))

/-- The condenser, between strings of fixed lengths. -/
def condenser (ξ : H.F.Residue) (Y : Fin (d * H.F.degree) → F2) (i : Fin (H.f * H.F.degree)) : F2 :=
  H.condenseBits d (H.F.toBits ξ) (pad Y) i

variable {H d} {ℓ : ℕ}

theorem le_sum_card_image (field : H.F.IsField) (fits : H.Fits d ℓ) (f0 : 0 < H.f) (A : Finset (Fin (d * H.F.degree) → F2))
    {D : ℕ} (small : D + H.C * ((H.f - 1) * 2 ^ (H.F.degree - H.η) + (#A - 1) / (2 ^ (H.F.degree - H.η)) ^ (H.f - 1)) ≤
      2 ^ H.F.degree) : #A * D ≤ ∑ ξ, #(A.image (H.condenser d ξ)) := by
  classical
  have : Fact (Irreducible H.F.poly) := ⟨field⟩
  have pos := field.degree_pos
  obtain ⟨C3, short, -, η⟩ := fits
  obtain ⟨c, hc⟩ : ∃ c, H.C = 3 ^ (c + 1) := ⟨H.logC - 1, by rw [C, Nat.sub_add_cancel C3]⟩
  -- A root of unity whose degree is at least `d`.
  obtain ⟨g, irreducible, divides, large⟩ := exists_large_factor H.F.card_residue
    (fun three => one_ne_zero (α := H.F.Residue) (by linear_combination three - H.F.two_eq_zero)) c
  have : Fact (Irreducible g) := ⟨irreducible⟩
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap' H.F.Residue 2
  rw [show 2 * H.C / 3 = 2 * 3 ^ c by rw [hc, pow_succ]; omega] at short
  replace large : d ≤ g.natDegree := Nat.le_of_mul_le_mul_right (short.trans large) (Nat.gcd_pos_of_pos_left _ (by positivity))
  have root : AdjoinRoot.root g ^ H.C = 1 := by simpa [hc, sub_eq_zero] using AdjoinRoot.mk_eq_zero.2 divides
  let input (y : Fin #A) : Fin (d * H.F.degree) → F2 := A.equivFin.symm y
  let elements (y : Fin #A) (h : ℕ) := H.F.ofBits (skip (h * H.F.degree) (pad (input y)))
  refine (le_card_graphs (f := H.f - 1) (Nat.two_pow_pos (H.F.degree - H.η)) (fun y k => H.twisted d (elements y) k)
    (fun y k => natDegree_sum_le_of_forall_le _ _ fun h _ => (natDegree_monomial_le _).trans
      (Nat.mod_lt _ (by rw [hc]; positivity)).le) (AdjoinRoot.root g) (fun y k => ?_) (fun y y' same => ?_)
    (H.F.card_residue ▸ small)).trans (sum_le_sum fun ξ _ => ?_)
  · rw [H.aeval_twisted d root, H.aeval_twisted d root, Fin.val_zero, pow_zero, pow_one]
  · -- Different inputs have different values at the root.
    simp only [H.aeval_twisted d root, Fin.val_zero, pow_zero, pow_one] at same
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_mk] at same
    have low (y) : (∑ h ∈ range d, monomial h (elements y h)).natDegree ≤ g.natDegree - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun h hh => (natDegree_monomial_le _).trans (by have := mem_range.1 hh; omega)
    have equal := sub_eq_zero.1 <| eq_zero_of_dvd_of_natDegree_lt same <|
      ((natDegree_sub_le _ _).trans (max_le (low y) (low y'))).trans_lt (Nat.sub_lt irreducible.natDegree_pos Nat.one_pos)
    refine A.equivFin.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa using H.F.eq_of_elements_eq (x := pad (input y)) (y := pad (input y'))
      (fun h hh => by simpa [finsetSum_coeff, coeff_monomial, hh] using congrArg (coeff · h) equal) i.2
  · -- The output of the condenser determines the point of the graph.
    refine (card_le_card (image_subset_iff.2 fun y _ => mem_image.2 ⟨_, mem_image_of_mem _ (A.equivFin.symm y).2, ?_⟩)).trans
      (card_image_le (f := fun x (k : Fin (H.f - 1 + 1)) =>
        H.F.ofBits (skip (k * H.F.degree) (pad x)) ^ 2 ^ ((H.F.degree - H.η) * k)))
    funext k
    rw [H.eval_twisted d η field]
    congr 1
    refine H.F.ofBits_eq_iff.2 fun i hi => ?_
    have : (k + 1) * H.F.degree ≤ H.f * H.F.degree := Nat.mul_le_mul_right _ (by omega)
    rw [skip, pad_of_lt _ (by linarith), condenser, condenseBits, Modulus.ofBits_toBits]
    simp only [add_comm _ i, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi,
      Nat.mod_eq_of_lt hi, zero_add, elements, input]

/-- **The condenser is nearly injective on every small set.** -/
theorem condenser_expands (field : H.F.IsField) (fits : H.Fits d ℓ) (f0 : 0 < H.f) (A : Finset (Fin (d * H.F.degree) → F2)) :
    (1 - H.smallLoss - (#A - 1) * H.crowding : ℝ) * #A ≤ (unif H.F.Residue).ex fun ξ => #(A.image (H.condenser d ξ)) := by
  rcases A.eq_empty_or_nonempty with rfl | nonempty
  · simp
  obtain ⟨lost, hlost⟩ : ∃ lost, lost =
    H.C * ((H.f - 1) * 2 ^ (H.F.degree - H.η) + (#A - 1) / (2 ^ (H.F.degree - H.η)) ^ (H.f - 1)) := ⟨_, rfl⟩
  have count : #A * 2 ^ H.F.degree ≤ ∑ ξ, #(A.image (H.condenser d ξ)) + #A * lost := by
    rcases le_total lost (2 ^ H.F.degree) with le | le
    · have := le_sum_card_image field fits f0 A (D := 2 ^ H.F.degree - lost) (by omega)
      rw [Nat.mul_sub] at this
      omega
    · exact le_add_left (Nat.mul_le_mul_left _ le)
  have few : (lost : ℝ) ≤ (H.smallLoss + (#A - 1) * H.crowding) * 2 ^ H.F.degree :=
    calc (lost : ℝ) ≤ H.C * ((H.f - 1 : ℕ) * 2 ^ (H.F.degree - H.η) + (#A - 1) / (2 ^ (H.F.degree - H.η)) ^ (H.f - 1)) := by
          rw [hlost]
          push_cast
          gcongr
          exact Nat.cast_div_le.trans_eq (by push_cast [Nat.cast_sub nonempty.card_pos]; rfl)
      _ = _ := by
          unfold smallLoss crowding
          push_cast
          rw [← pow_sub_mul_pow (2 : ℝ) fits.2.2.2]
          field_simp
  replace count : (#A * 2 ^ H.F.degree : ℝ) ≤ ∑ ξ, (#(A.image (H.condenser d ξ)) : ℝ) + #A * lost := by exact_mod_cast count
  rw [ex_unif, H.F.card_residue, le_div_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left few (Nat.cast_nonneg #A)]

/-- So it adds little to the excess of any source. -/
theorem ex_excess_condenser (field : H.F.IsField) (fits : H.Fits d ℓ) (f0 : 0 < H.f) (μ : Law (Fin (d * H.F.degree) → F2))
    {s : ℝ} (s0 : 0 < s) :
    (unif H.F.Residue).ex (fun ξ => excess (μ.map (H.condenser d ξ)) s) ≤ excess μ s + H.smallLoss + H.crowding / s :=
  ex_excess_le_of_expands μ _ _ (by unfold smallLoss; positivity) (by unfold crowding; positivity)
    (condenser_expands field fits f0) s0

end Hash
end ConcreteGap
