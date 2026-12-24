import Vrf.Math.LeftoverSide
/-! # Rules for the fraction of a finite type on which an event holds -/
noncomputable section
namespace Vrf.Math
open Classical Finset
open scoped BigOperators
variable {Ω Ω' ι : Type} [Fintype Ω] [Fintype Ω'] [Fintype ι]

theorem frac_nonneg (E : Ω → Prop) : 0 ≤ frac E := expect_nonneg fun _ _ => by positivity
theorem frac_mono {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : frac E ≤ frac E' :=
  expect_le_expect fun ω _ => by by_cases e : E ω <;> simp [e, h ω]; positivity
theorem frac_congr {E E' : Ω → Prop} (h : ∀ ω, E ω ↔ E' ω) : frac E = frac E' := by
  rw [show E = E' from funext fun ω => propext (h ω)]
theorem frac_le_one (E : Ω → Prop) : frac E ≤ 1 := by
  cases isEmpty_or_nonempty Ω
  · simp [frac]
  · exact expect_le univ_nonempty fun ω _ => by split_ifs <;> norm_num
theorem frac_eq_zero {E : Ω → Prop} (h : ∀ ω, ¬ E ω) : frac E = 0 := by simp [frac, h]
theorem frac_not [Nonempty Ω] (E : Ω → Prop) : frac (fun ω => ¬ E ω) = 1 - frac E := by
  rw [eq_sub_iff_add_eq, frac, frac, ← expect_add_distrib, ← Fintype.expect_const (ι := Ω) (1 : ℝ)]
  exact expect_congr rfl fun ω _ => by by_cases E ω <;> simp [*]
theorem frac_equiv (e : Ω ≃ Ω') (E : Ω' → Prop) : frac (fun ω => E (e ω)) = frac E :=
  Fintype.expect_equiv e _ _ fun _ => rfl
theorem frac_prod (E : Ω × Ω' → Prop) : frac E = 𝔼 ω, frac fun ω' => E (ω, ω') := by
  simp only [frac, ← univ_product_univ, expect_product]
theorem frac_prod' (E : Ω × Ω' → Prop) : frac E = 𝔼 ω', frac fun ω => E (ω, ω') := by
  rw [← frac_equiv (Equiv.prodComm _ _), frac_prod]; rfl
theorem frac_prod_le [Nonempty Ω] {E : Ω × Ω' → Prop} {c : ℝ} (h : ∀ ω, frac (fun ω' => E (ω, ω')) ≤ c) :
    frac E ≤ c := by rw [frac_prod]; exact expect_le univ_nonempty fun ω _ => h ω
theorem frac_prod_le' [Nonempty Ω'] {E : Ω × Ω' → Prop} {c : ℝ} (h : ∀ ω', frac (fun ω => E (ω, ω')) ≤ c) :
    frac E ≤ c := by rw [frac_prod']; exact expect_le univ_nonempty fun ω _ => h ω
theorem frac_fst [Nonempty Ω'] (E : Ω → Prop) : frac (fun z : Ω × Ω' => E z.1) = frac E := by
  rw [frac_prod']; simp
theorem frac_or_le (E E' : Ω → Prop) : frac (fun ω => E ω ∨ E' ω) ≤ frac E + frac E' := by
  rw [frac, frac, frac, ← expect_add_distrib]
  exact expect_le_expect fun ω _ => by by_cases E ω <;> by_cases E' ω <;> simp [*]
theorem frac_exists_le {κ : Type} (s : Finset κ) (E : κ → Ω → Prop) :
    frac (fun ω => ∃ k ∈ s, E k ω) ≤ ∑ k ∈ s, frac (E k) := by
  simp only [frac, ← expect_sum_comm]
  refine expect_le_expect fun ω _ => ?_
  split_ifs with h
  · obtain ⟨k, hk, e⟩ := h
    exact le_trans (by simp [e]) (single_le_sum (f := fun k => if E k ω then (1 : ℝ) else 0) (fun _ _ => by positivity) hk)
  · positivity
theorem frac_mem {κ : Type} (s : Finset κ) (f : Ω → κ) :
    frac (fun ω => f ω ∈ s) = ∑ k ∈ s, frac (fun ω => f ω = k) := by
  simp only [frac, ← expect_sum_comm]
  exact expect_congr rfl fun ω _ => by simp

variable [DecidableEq ι]
theorem expect_pi {α : ι → Type} [∀ i, Fintype (α i)] (g : (i : ι) → α i → ℝ) :
    𝔼 f : (i : ι) → α i, ∏ i, g i (f i) = ∏ i, 𝔼 x, g i x := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]
theorem frac_pi {α : ι → Type} [∀ i, Fintype (α i)] (E : (i : ι) → α i → Prop) :
    frac (fun f : (i : ι) → α i => ∀ i, E i (f i)) = ∏ i, frac (E i) := by
  simp only [frac, ← expect_pi]
  exact expect_congr rfl fun f _ => by simp [Fintype.prod_ite_zero]

/-- One function where `p` holds and another elsewhere. -/
def merge {α : Type} (p : ι → Prop) (f g : ι → α) : ι → α := fun i => if p i then f i else g i
theorem frac_merge {α : Type} [Fintype α] [Nonempty α] (p : ι → Prop) (E : (ι → α) → Prop) :
    frac E = frac fun z : (ι → α) × (ι → α) => E (merge p z.1 z.2) := by
  have inv : Function.Involutive fun z : (ι → α) × (ι → α) => (merge p z.1 z.2, merge p z.2 z.1) := fun z => by
    ext i <;> simp only [merge] <;> split_ifs <;> rfl
  rw [← frac_fst (Ω' := ι → α) E, ← frac_equiv inv.toPerm]; rfl

theorem frac_restrict {α : Type} [Fintype α] [Nonempty α] (U : Finset ι) (E : (U → α) → Prop) :
    frac (fun f : ι → α => E fun i => f i) = frac E := by
  rw [← frac_fst (Ω' := {i // ¬ i ∈ U} → α) E, ← frac_equiv (Equiv.piEquivPiSubtypeProd (· ∈ U) fun _ => α)]; rfl

/-- The number of successes among independent trials is binomial. -/
theorem frac_card_mem {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) [d : DecidablePred E] (s : Finset ℕ) :
    frac (fun f : ι → α => #{i | E (f i)} ∈ s) =
      ∑ k ∈ s, (Fintype.card ι).choose k * frac E ^ k * (1 - frac E) ^ (Fintype.card ι - k) := by
  obtain rfl : d = fun _ => propDecidable _ := Subsingleton.elim _ _
  rw [frac_mem]
  refine sum_congr rfl fun k _ => ?_
  rw [frac_congr (E' := fun f => ({i | E (f i)} : Finset ι) ∈ powersetCard k univ) (by simp), frac_mem, mul_assoc,
    ← card_univ, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [frac_congr (E' := fun f => ∀ i, if i ∈ S then E (f i) else ¬ E (f i))
    (fun f => by rw [Finset.ext_iff]; exact forall_congr' fun i => by by_cases i ∈ S <;> simp [*]),
    frac_pi fun i x => if i ∈ S then E x else ¬ E x,
    prod_congr rfl (g := fun i => if i ∈ S then frac E else 1 - frac E)
      fun i _ => by by_cases i ∈ S <;> simp [*, frac_not], prod_ite]
  simp [filter_not, card_sdiff, (mem_powersetCard.1 hS).2]

end Vrf.Math
