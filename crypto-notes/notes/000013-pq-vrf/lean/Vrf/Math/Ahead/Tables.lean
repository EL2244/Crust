import Common.Tools.Product
import Common.Tools.Given
/-! Uniform tables on finite types: overwriting, mixing and programming. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Ahead
open Classical Common Function Common.Subgaussian
open scoped ENNReal
variable {α β J P Y Z : Type}

/-- The uniform distribution, with no choice of instance. -/
def U (α : Type) [Finite α] [Nonempty α] : PMF α := @unif α (Fintype.ofFinite α) _
theorem U_eq (α : Type) [Fintype α] [Nonempty α] : U α = unif α := by unfold U; congr; exact Subsingleton.elim _ _
variable [Finite α] [Nonempty α] [Finite β] [Nonempty β] [Finite J] [Finite P] [Finite Y] [Nonempty Y] [Finite Z]
theorem U_apply (a : α) : U α a = (Nat.card α : ℝ≥0∞)⁻¹ := by
  have := Fintype.ofFinite α
  rw [U_eq, PMF.uniformOfFintype_apply, Nat.card_eq_fintype_card]
theorem U_equiv (e : α ≃ β) (g : β → ℝ≥0∞) : mean (U α) (fun a => g (e a)) = mean (U β) g := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [U_eq, U_eq]; exact mean_unif_congr e g
theorem U_prod (g : α × β → ℝ≥0∞) : mean (U (α × β)) g = mean (U α) fun a => mean (U β) fun b => g (a, b) := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [U_eq, U_eq, U_eq]; exact mean_unif_prod g
theorem U_invol (f : α × β → α × β) (hf : Involutive f) (g : α × β → ℝ≥0∞) :
    (mean (U α) fun a => mean (U β) fun b => g (f (a, b))) = mean (U α) fun a => mean (U β) fun b => g (a, b) := by
  rw [← U_prod fun u => g (f u), ← U_prod]; exact U_equiv hf.toPerm g
/-- Fresh values at distinct points keep a table uniform. -/
theorem U_extend {pt : J → P} (h : Injective pt) (g : (P → Y) → ℝ≥0∞) :
    (mean (U (P → Y)) fun T => mean (U (J → Y)) fun u => g (extend pt u T)) = mean (U (P → Y)) g := by
  refine (U_invol (fun v : (P → Y) × (J → Y) => (extend pt v.2 v.1, v.1 ∘ pt)) (fun v => ?_) fun v => g v.1).trans (by simp)
  refine Prod.ext (funext fun p => ?_) (funext fun j => by simp [h.extend_apply])
  by_cases e : ∃ j, pt j = p
  · obtain ⟨j, rfl⟩ := e; simp [h.extend_apply]
  · simp [extend_apply' _ _ _ e]
theorem U_update [DecidableEq P] (p : P) (g : (P → Y) → ℝ≥0∞) :
    (mean (U (P → Y)) fun T => mean (U Y) fun u => g (update T p u)) = mean (U (P → Y)) g :=
  (U_invol (fun v : (P → Y) × Y => (update v.1 p v.2, v.1 p)) (fun v => by simp) fun v => g v.1).trans (by simp)
theorem U_eval (p : P) (g : Y → ℝ≥0∞) : (mean (U (P → Y)) fun T => g (T p)) = mean (U Y) g := by
  rw [← U_update p]; simp
theorem U_comp {pt : J → P} (h : Injective pt) (g : (J → Y) → ℝ≥0∞) :
    (mean (U (P → Y)) fun T => g (T ∘ pt)) = mean (U (J → Y)) g := by
  rw [← U_extend h]; simp [extend_comp h]
theorem U_sum (g : (J → Y) → (P → Y) → ℝ≥0∞) : (mean (U (J ⊕ P → Y)) fun T => g (T ∘ .inl) (T ∘ .inr)) =
    mean (U (J → Y)) fun a => mean (U (P → Y)) fun b => g a b := by
  rw [← U_prod fun u : (J → Y) × (P → Y) => g u.1 u.2]
  exact U_equiv (Equiv.sumArrowEquivProdArrow J P Y) fun u => g u.1 u.2
theorem U_two {p q : P} (h : p ≠ q) : (mean (U (P → Y)) fun T => ind (T p = T q)) = (Nat.card Y : ℝ≥0∞)⁻¹ := by
  rw [← U_update p]; simp only [update_self, update_of_ne h.symm, mean_ind_eq, U_apply, mean_const]
theorem U_pi [Fintype P] : U (P → Y) = pi fun _ : P => U Y := by
  ext T; simp [pi_apply, U_apply, Nat.card_fun, ENNReal.inv_pow]

/-- **Programming.** Each table H has one list of values y with H (pt y z) = y z. Apart from coinciding points, drawing the values
first and programming the table gives the same game. -/
theorem program (pt : (Z → Y) → Z → P) (sol : (P → Y) → Z → Y) (hs : ∀ H y, H ∘ pt y = y ↔ y = sol H)
    (F : (P → Y) → (Z → Y) → ℝ≥0∞) (hF : ∀ H y, F H y ≤ 1) :
    (mean (U (P → Y)) fun H => F H (sol H)) ≤
      (mean (U (Z → Y)) fun y => mean (U (P → Y)) fun T => ind (Injective (pt y)) * F (extend (pt y) y T) y) +
      mean (U (Z → Y)) fun y => ind (¬ Injective (pt y)) := by
  have := Fintype.ofFinite (Z → Y)
  have key : ∀ G : (P → Y) → (Z → Y) → ℝ≥0∞, (mean (U (P → Y)) fun H => ind (Injective (pt (sol H))) * G H (sol H)) =
      mean (U (Z → Y)) fun y => mean (U (P → Y)) fun T => ind (Injective (pt y)) * G (extend (pt y) y T) y := fun G => by
    have a : ∀ H, ind (Injective (pt (sol H))) * G H (sol H) =
        ∑ y, ind (H ∘ pt y = y) * (ind (Injective (pt y)) * G H y) := fun H => by
      rw [Finset.sum_eq_single (sol H) (fun y _ n => by rw [ind_neg fun e => n ((hs H y).1 e), zero_mul]) (by simp),
        ind_pos ((hs H _).2 rfl), one_mul]
    simp only [a, mean_sum]
    rw [show ∀ g, mean (U (Z → Y)) g = ∑ y, U (Z → Y) y * g y from fun g => tsum_fintype _]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases i : Injective (pt y)
    · rw [← U_extend i, ← mean_mul]
      refine mean_congr _ fun T _ => ?_
      rw [mul_comm, ← mean_ind_eq, ← mean_mul]
      refine mean_congr _ fun u _ => ?_
      rw [extend_comp i]
      by_cases e : u = y
      · subst e; rw [mul_comm]
      · simp [ind_neg e]
    · simp [ind_neg i]
  have bad : (mean (U (P → Y)) fun H => ind (¬ Injective (pt (sol H)))) = mean (U (Z → Y)) fun y => ind (¬ Injective (pt y)) := by
    have k := key fun _ _ => 1
    simp only [mul_one, mean_const] at k
    have a := mean_ind_add_not (U (P → Y)) fun H => Injective (pt (sol H))
    rw [k, ← mean_ind_add_not (U (Z → Y)) fun y => Injective (pt y)] at a
    exact (ENNReal.add_right_inj (mean_ind_ne_top _ _)).1 a
  rw [← key, ← bad, ← mean_add]
  refine mean_mono _ fun H _ => ?_
  by_cases i : Injective (pt (sol H))
  · simp [ind_pos i]
  · simp [ind_neg i, ind_pos i, hF]
omit [Finite P] [Finite Y] in
/-- Points that read values of lower rank alone give each table one list of values. -/
theorem solves (pt : (Z → Y) → Z → P) (rank : Z → ℕ)
    (h : ∀ y y' z, (∀ z', rank z' < rank z → y z' = y' z') → pt y z = pt y' z) (H : P → Y) : ∃! y, H ∘ pt y = y := by
  have one : ∀ y y', H ∘ pt y = y → H ∘ pt y' = y' → y = y' := fun y y' a b => funext fun z => by
    induction' n : rank z using Nat.strong_induction_on with k ih generalizing z
    rw [← congrFun a z, ← congrFun b z, comp_apply, comp_apply, h y y' z fun z' l => ih _ (n ▸ l) z' rfl]
  let f : ℕ → Z → Y := fun n => (fun y => H ∘ pt y)^[n] fun _ => Classical.arbitrary Y
  have st : ∀ k z n, rank z = k → k < n → f n z = f (n + 1) z := fun k => by
    induction' k using Nat.strong_induction_on with k ih
    rintro z (_ | n) rfl l
    · omega
    · simp only [f, iterate_succ_apply', comp_apply]
      congr 1
      exact h _ _ z fun z' l' => by simpa only [f, iterate_succ_apply'] using ih _ l' z' n rfl (by omega)
  obtain ⟨b, hb⟩ := (Set.finite_range rank).bddAbove
  have fix : H ∘ pt (f (b + 1)) = f (b + 1) := funext fun z => by
    rw [st _ z (b + 1) rfl (Nat.lt_succ_of_le (hb ⟨z, rfl⟩))]; simp only [f, iterate_succ_apply' _ (b + 1)]
  exact ⟨_, fix, fun y e => one _ _ e fix⟩

/-- A value outside A, to stand for one in A. -/
def other (A : Set Y) : PMF Y := given (U Y) (· ∉ A)
theorem other_mix (A : Set Y) : ((U Y).bind fun b => (other A).map fun z => if b ∈ A then b else z) = U Y := by
  refine ext_mean fun g => ?_
  have k := mul_mean_given (U Y) (· ∉ A) g
  rw [← mean_ind, ← mean_mul_const] at k
  have e : mean (U Y) g = mean (U Y) fun b => (if b ∈ A then g b else 0) + if b ∉ A then g b else 0 :=
    mean_congr _ fun b _ => by by_cases b ∈ A <;> simp [*]
  replace k : _ = mean (U Y) fun b => if b ∉ A then g b else 0 := k.trans (mean_congr _ fun b _ => by congr)
  rw [e, mean_add, ← k, ← mean_add, mean_bind]
  refine mean_congr _ fun b _ => ?_
  by_cases h : b ∈ A <;> simp [h, other, ind]
theorem other_table [Fintype P] (A : P → Set Y) (g : (P → Y) → ℝ≥0∞) :
    (mean (U (P → Y)) fun B => mean (pi fun p => other (A p)) fun T => g fun p => if B p ∈ A p then B p else T p) =
      mean (U (P → Y)) g := by
  have e : (pi fun _ : P => U Y) = pi fun p => (U Y).bind fun b => (other (A p)).map fun z => if b ∈ A p then b else z := by
    simp only [other_mix]
  conv_rhs => rw [U_pi, e, pi_bind]
  simp only [U_pi, pi_map, mean_bind, mean_map]
theorem other_avoids [Fintype P] {A : P → Set Y} (h : ∀ p, ∃ y, y ∉ A p) {T : P → Y}
    (hT : T ∈ (pi fun p => other (A p)).support) (p : P) : T p ∉ A p := by
  refine given_passes (p := U Y) (test := (· ∉ A p)) (event_ne_zero_iff.2 ⟨_, (h p).choose_spec, ?_⟩) fun z => hT ?_
  · simp [U_apply]
  · exact Finset.prod_eq_zero (Finset.mem_univ p) z
end Vrf.Ahead
