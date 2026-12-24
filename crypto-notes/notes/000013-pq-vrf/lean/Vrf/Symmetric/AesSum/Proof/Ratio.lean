import Common.Tools.Law
/-! # A permutation against a function on few points -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Function Finset
open scoped ENNReal
variable {X : Type} [Fintype X]

theorem card_perm_agree (D : Finset X) (g : X → X) :
    (univ.filter fun π : Equiv.Perm X => ∀ u ∈ D, π u = g u).card ≤ (Fintype.card X - D.card).factorial := by
  by_cases h : ∃ π₀ : Equiv.Perm X, ∀ u ∈ D, π₀ u = g u
  swap
  · rw [filter_eq_empty_iff.2 fun π _ e => h ⟨π, e⟩]; exact Nat.zero_le _
  obtain ⟨π₀, h₀⟩ := h
  have c : Fintype.card {u // u ∉ D} = Fintype.card X - D.card := by simp [Fintype.card_subtype_compl]
  rw [← c, ← Fintype.card_perm, ← card_univ, ← card_image_of_injective _ (mul_right_injective π₀⁻¹),
    ← card_image_of_injective univ (Equiv.Perm.ofSubtype_injective (p := (· ∉ D)))]
  refine card_le_card fun ρ hρ => ?_
  obtain ⟨π, hπ, rfl⟩ := mem_image.1 hρ
  have fix : ∀ u ∈ D, (π₀⁻¹ * π) u = u := fun u hu => by
    simp [(mem_filter.1 hπ).2 u hu, ← h₀ u hu]
  generalize π₀⁻¹ * π = ρ at fix
  have keep : ∀ u, ρ u ∉ D ↔ u ∉ D := fun u =>
    not_congr ⟨fun e => by rwa [ρ.injective (fix _ e)] at e, fun e => by rwa [fix u e]⟩
  exact mem_image.2 ⟨ρ.subtypePerm keep, mem_univ _,
    Equiv.Perm.ofSubtype_subtypePerm keep fun u hu e => hu (fix u e)⟩
theorem perm_agree (D : Finset X) (g : X → X) : mean (unif (Equiv.Perm X)) (fun π => ind (∀ u ∈ D, π u = g u)) ≤
    ((Fintype.card X).descFactorial D.card : ℝ≥0∞)⁻¹ := by
  have le : D.card ≤ Fintype.card X := card_le_univ D
  refine (mean_unif_set {π : Equiv.Perm X | ∀ u ∈ D, π u = g u} (Fintype.card X - D.card).factorial ?_).trans (le_of_eq ?_)
  · rw [← coe_filter_univ, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_perm_agree D g
  · rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial le, Nat.cast_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (.inl (by simp [Nat.factorial_ne_zero])) (.inl (by simp)), mul_right_comm,
      ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]
variable [Nonempty X]
theorem mean_update {ι : Type} [Fintype ι] (u : ι) (F : (ι → X) → ℝ≥0∞) :
    mean (unif (ι → X)) F = mean (unif X) fun v => mean (unif (ι → X)) fun f => F (update f u v) := by
  let e : X × (ι → X) ≃ X × (ι → X) := Involutive.toPerm (fun a => (a.2 u, update a.2 u a.1)) fun a => by simp
  have := mean_unif_equiv e fun a => F a.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact ((mean_const _ _).symm.trans this.symm)
theorem fun_agree (D : Finset X) (g : X → X) : mean (unif (X → X)) (fun f => ind (∀ u ∈ D, f u = g u)) =
    (Fintype.card X : ℝ≥0∞)⁻¹ ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp [ind_pos]
  | insert a D ha ih =>
    rw [mean_update a, card_insert_of_notMem ha, pow_succ, ← ih, ← unif_apply (g a), ← mean_ind_eq, ← mean_mul]
    refine mean_congr _ fun v _ => ?_
    rw [← mean_mul_const]
    refine mean_congr _ fun f _ => ?_
    rw [← ind_and]
    refine ind_congr ?_
    simp only [mem_insert, forall_eq_or_imp, update_self]
    rw [and_comm]
    exact and_congr_left fun _ => forall₂_congr fun u hu => by rw [update_of_ne (fun e : u = a => ha (e ▸ hu))]
/-- The ratio N^m / (N (N - 1) ... (N - m + 1)). -/
def rho (X : Type) [Fintype X] (m : ℕ) : ℝ≥0∞ := (Fintype.card X : ℝ≥0∞) ^ m / (Fintype.card X).descFactorial m
theorem rho_mono {a b : ℕ} (l : a ≤ b) : rho X a ≤ rho X b := by
  induction l with
  | refl => rfl
  | @step b _ ih =>
    refine ih.trans ?_
    by_cases z : Fintype.card X - b = 0
    · have : (Fintype.card X : ℝ≥0∞) ^ (b + 1) ≠ 0 := by simp
      simp only [rho, Nat.descFactorial_succ, z, zero_mul, Nat.cast_zero, ENNReal.div_zero this, le_top]
    · rw [rho, rho, Nat.descFactorial_succ, Nat.cast_mul, pow_succ',
        ← ENNReal.mul_div_mul_left (c := ((Fintype.card X - b : ℕ) : ℝ≥0∞)) _ _ (by exact_mod_cast z) (by simp)]
      gcongr; exact Nat.sub_le _ _
/-- A property that reads at most m points is at most rho m times as likely under a permutation. -/
theorem perm_le_fun (D : Finset X) {m : ℕ} (hm : D.card ≤ m) (P : (X → X) → Prop)
    (hP : ∀ f f', P f → (∀ u ∈ D, f' u = f u) → P f') :
    mean (unif (Equiv.Perm X)) (fun π => ind (P π)) ≤ rho X m * mean (unif (X → X)) fun f => ind (P f) := by
  let cut (f : X → X) : X → X := fun u => if u ∈ D then f u else Classical.arbitrary X
  have split (f : X → X) : ind (P f) = ∑ g ∈ univ.filter (fun g => cut g = g ∧ P g), ind (∀ u ∈ D, f u = g u) := by
    have c : ∀ u ∈ D, cut f u = f u := fun u hu => if_pos hu
    by_cases h : P f
    · rw [ind_pos h, sum_eq_single_of_mem (cut f), ind_pos fun u hu => (c u hu).symm]
      · exact mem_filter.2 ⟨mem_univ _, funext fun u => by by_cases u ∈ D <;> simp [cut, *], hP _ _ h c⟩
      · refine fun g hg ne => ind_neg fun e => ne ?_
        rw [← (mem_filter.1 hg).2.1]; funext u; by_cases hu : u ∈ D <;> simp [cut, hu, e]
    · rw [ind_neg h, sum_eq_zero fun g hg => ind_neg fun e => h (hP _ _ (mem_filter.1 hg).2.2 e)]
  simp only [split, mean_sum, mul_sum]
  refine sum_le_sum fun g _ => (perm_agree D g).trans ?_
  rw [fun_agree]
  refine le_trans (le_of_eq ?_) (mul_le_mul_left (rho_mono hm) _)
  rw [rho, ENNReal.div_eq_inv_mul, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, mul_one]
end Vrf.Symmetric.AesSum
