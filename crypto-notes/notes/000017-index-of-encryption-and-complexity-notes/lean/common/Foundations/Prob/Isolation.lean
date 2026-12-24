import Mathlib
import Foundations.Prob.Part
import Foundations.Program.Closure

/-! The Valiant–Vazirani isolation lemma. -/

noncomputable section

namespace Pke

/-- The indicator function of the set where all affine functions with coefficients `h` vanish. -/
noncomputable def zeroSet {γ ι : Type} [Bits γ] [Fintype ι] (h : ι → Option (Idx γ) → F2) (x : γ) : F2 :=
  ∏ i, (1 + affForm (h i) (bits x))

/-- If the expected number of occurring events in a pairwise independent family lies in `[1/4, 1/2]`, then
often exactly one of them occurs. -/
private theorem le_pr_card_eq_one {Ω γ : Type} (μ : Law Ω) (Z : Finset γ) (E : γ → Ω → Prop) [∀ x, DecidablePred (E x)]
    {p : ℝ} (h1 : ∀ x, μ.pr (E x) = p) (h2 : ∀ x y, x ≠ y → (μ.pr fun ω => E x ω ∧ E y ω) = p ^ 2)
    (hlow : 1 / 4 ≤ Z.card * p) (hup : Z.card * p ≤ 1 / 2) :
    1 / 8 ≤ μ.pr fun ω => (Z.filter fun x => E x ω).card = 1 := by
  classical
  let I (x : γ) (ω : Ω) : ℝ := if E x ω then 1 else 0
  have first (x) : μ.ex (I x) = p := (μ.pr_eq _).symm.trans (h1 x)
  have second (x y) : (μ.ex fun ω => I x ω * I y ω) ≤ p ^ 2 + if x = y then p else 0 := by
    split_ifs with h
    · subst h
      have : (fun ω => I x ω * I x ω) = I x := funext fun ω => by by_cases h : E x ω <;> simp [I, h]
      rw [this, first]
      nlinarith [sq_nonneg p]
    · rw [add_zero, ← h2 x y h, μ.pr_eq]
      exact μ.ex_mono fun ω => by by_cases h : E x ω <;> by_cases h' : E y ω <;> simp [I, h, h']
  -- if N is the number of events that occur, 2 N - N ^ 2 is a lower bound for the indicator of N = 1
  have pointwise (ω) : 2 * ∑ x ∈ Z, I x ω - ∑ x ∈ Z, ∑ y ∈ Z, I x ω * I y ω ≤
      if (Z.filter fun x => E x ω).card = 1 then 1 else 0 := by
    rw [← Finset.sum_mul_sum, Finset.sum_boole]
    generalize (Z.filter fun x => E x ω).card = N
    rcases N with _ | _ | N
    · simp
    · norm_num
    · have : (0 : ℝ) ≤ N := N.cast_nonneg
      rw [ite_eq_right (by omega)]
      push_cast
      nlinarith
  have mean := μ.ex_mono pointwise
  simp only [μ.ex_sub, μ.ex_const_mul, μ.ex_sum, first, Finset.sum_const, nsmul_eq_mul, ← μ.pr_eq] at mean
  have pairs : ∑ x ∈ Z, ∑ y ∈ Z, (μ.ex fun ω => I x ω * I y ω) ≤ (Z.card * p) ^ 2 + Z.card * p := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => second x y).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun x hx => by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx, Finset.sum_const, nsmul_eq_mul]]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  nlinarith

section Affine
variable {γ ι : Type} [Bits γ] [Fintype ι]

/-- The map from coefficients of affine functions to the values of these functions at `x`. -/
private noncomputable def values (ι : Type) (x : γ) : (ι → Option (Idx γ) → F2) →+ ι → F2 :=
  AddMonoidHom.mk' (fun h i => affForm (h i) (bits x)) fun _ _ => funext fun _ => affForm_add ..

private theorem zeroSet_eq [DecidableEq ι] (h : ι → Option (Idx γ) → F2) (x : γ) :
    zeroSet h x = if values ι x h = 0 then 1 else 0 :=
  (F2.prod_eq_ite _ _ (by simp [values, funext_iff])).symm

private theorem pr_values (x : γ) : ((unif _).pr fun h => values ι x h = 0) = 1 / 2 ^ Fintype.card ι := by
  classical
  have surj : Function.Surjective (values ι x) := fun s =>
    ⟨fun i => Pi.single none (s i), funext fun i => by simp [values, affForm_single]⟩
  simpa [← law_of_surjective _ surj] using pr_unif_eq (0 : ι → F2)

private theorem pr_values_pair [Faithful γ] {x y : γ} (hxy : x ≠ y) :
    ((unif _).pr fun h => values ι x h = 0 ∧ values ι y h = 0) = (1 / 2 ^ Fintype.card ι) ^ 2 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, bit j x ≠ bit j y := Function.ne_iff.1 (Faithful.inj.ne hxy)
  have solve : ∀ a b s t : F2, a ≠ b → s + (s + t) * a + (s + t) * a = s ∧ s + (s + t) * a + (s + t) * b = t := by
    decide
  have surj : Function.Surjective ((values ι x).prod (values ι y)) := fun s =>
    ⟨fun i o => o.elim (s.1 i + (s.1 i + s.2 i) * bit j x) (Pi.single j (s.1 i + s.2 i)), by
      ext i
      · simpa [values, affForm_eq, bits, Pi.single_apply] using (solve _ _ _ _ hj).1
      · simpa [values, affForm_eq, bits, Pi.single_apply] using (solve _ _ _ _ hj).2⟩
  simpa [← law_of_surjective _ surj, sq] using pr_unif_eq (0 : (ι → F2) × (ι → F2))

/-- Isolation when the number of affine functions matches the size of the set. -/
private theorem le_pr_unique_zero [Faithful γ] (Z : Finset γ) (hlow : 2 ^ Fintype.card ι ≤ 4 * Z.card)
    (hup : 2 * Z.card ≤ 2 ^ Fintype.card ι) :
    1 / 8 ≤ (unif (ι → Option (Idx γ) → F2)).pr fun h => (Z.filter (zeroSet h · = 1)).card = 1 := by
  classical
  have hlow' : (2 : ℝ) ^ Fintype.card ι ≤ 4 * Z.card := by exact_mod_cast hlow
  have hup' : (2 : ℝ) * Z.card ≤ 2 ^ Fintype.card ι := by exact_mod_cast hup
  refine (le_pr_card_eq_one _ Z (fun x h => values ι x h = 0) pr_values (fun _ _ => pr_values_pair) ?_ ?_).trans
    (Law.pr_mono _ fun h hh => ?_)
  · rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  · simpa [zeroSet_eq] using hh

end Affine

/-- Isolation lemma: with probability at least `1 / (8 (len γ + 1))`, a random family of affine functions has
exactly one common zero in a given nonempty set. -/
theorem exists_isolation_unique (γ : Type) [AddCommGroup γ] [Bits γ] [LinearBits γ] [Fintype γ] :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (h : Ω → Fin (len γ + 1) → Option (Idx γ) → F2),
      ∀ Z : Finset γ, Z.Nonempty →
        1 / (8 * (len γ + 1) : ℝ) ≤ (unif Ω).pr fun ω => (Z.filter (zeroSet (h ω) · = 1)).card = 1 := by
  classical
  -- guess how many functions to use and set the others to zero
  refine ⟨Fin (len γ + 1) × (Fin (len γ + 1) → Option (Idx γ) → F2), inferInstance, inferInstance,
    fun ω i => if i ≤ ω.1 then ω.2 i else 0, fun Z hZ => ?_⟩
  have hm : Nat.clog 2 Z.card ≤ len γ :=
    (Nat.clog_le_iff_le_pow one_lt_two).2 (Z.card_le_univ.trans card_le_two_pow_len)
  let m : Fin (len γ + 1) := ⟨Nat.clog 2 Z.card, by omega⟩
  have card : Fintype.card (Finset.Iic m) = Nat.clog 2 Z.card + 1 := (Fintype.card_coe _).trans (Fin.card_Iic m)
  have good := le_pr_unique_zero (ι := Finset.Iic m) Z ?_ ?_
  · rw [← law_restrict (Subtype.val_injective (p := (· ∈ Finset.Iic m))), pr_law] at good
    have same (a : Fin (len γ + 1) → Option (Idx γ) → F2) (x : γ) :
        zeroSet (fun i => if i ≤ m then a i else 0) x = zeroSet (fun i : Finset.Iic m => a i) x := by
      simp only [zeroSet_eq, values, funext_iff, AddMonoidHom.mk'_apply, Subtype.forall, Finset.mem_Iic]
      refine if_congr (forall_congr' fun i => ?_) rfl rfl
      by_cases hi : i ≤ m <;> simp [hi, affForm]
    rw [unif_prod, Law.pr_bind, Law.ex_eq_sum]
    refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ => mul_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)) (Finset.mem_univ m))
    simp only [Law.pr_map, same]
    rw [pr_unif_eq, Fintype.card_fin, mul_comm 8, ← one_div_mul_one_div, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left good (by positivity)
  · rw [card]
    rcases (Nat.one_le_iff_ne_zero.2 hZ.card_ne_zero).eq_or_lt with h | h
    · rw [← h, show Nat.clog 2 1 = 0 from Nat.le_zero.1 ((Nat.clog_le_iff_le_pow one_lt_two).2 (le_refl 1))]
      decide
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos one_lt_two h).ne'
      rw [hn, Nat.pred_succ] at this
      rw [hn, pow_succ, pow_succ]
      omega
  · have := Nat.le_pow_clog one_lt_two Z.card
    rw [card, pow_succ]
    omega

/-- The same lower bound holds for the probability that the set contains an odd number of common zeros. -/
theorem exists_isolation (γ : Type) [AddCommGroup γ] [Bits γ] [LinearBits γ] [Fintype γ] :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (h : Ω → Fin (len γ + 1) → Option (Idx γ) → F2),
      ∀ Z : Finset γ, Z.Nonempty →
        1 / (8 * (len γ + 1) : ℝ) ≤ (unif Ω).pr fun ω => ∑ x ∈ Z, zeroSet (h ω) x = 1 :=
  let ⟨Ω, fin, ne, h, unique⟩ := exists_isolation_unique γ
  ⟨Ω, fin, ne, h, fun Z hZ => (unique Z hZ).trans (Law.pr_mono _ fun _ one => by
    rw [F2.sum_eq_card, one, Nat.cast_one])⟩

end Pke
