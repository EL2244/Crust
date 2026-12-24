import Reproof.Law
/-! Calculus of expectations. -/
open Finset Classical
noncomputable section
namespace Reproofs
namespace Law
variable {α β γ : Type}

theorem E_lin (μ : Law α) (f : α → ℝ) : μ.E f = Finsupp.linearCombination ℝ f μ.w := by
  simp [E, Finsupp.linearCombination_apply, Finsupp.sum]

theorem E_sup (μ : Law α) (f : α → ℝ) {s : Finset α} (hs : μ.w.support ⊆ s) :
    μ.E f = ∑ a ∈ s, μ.w a * f a :=
  sum_subset hs fun a _ ha => by simp [Finsupp.notMem_support_iff.mp ha]

theorem E_fin [Fintype α] (μ : Law α) (f : α → ℝ) : μ.E f = ∑ a, μ.w a * f a :=
  μ.E_sup f (subset_univ _)

@[simp] theorem bind_eq (μ : Law α) (f : α → Law β) : (μ >>= f) = μ.bind f := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Law α) = ret a := rfl
@[simp] theorem E_ret (a : α) (f : α → ℝ) : (ret a).E f = f a := by simp [E_lin, ret]
@[simp] theorem E_bind (μ : Law α) (g : α → Law β) (f : β → ℝ) :
    (μ.bind g).E f = μ.E fun a => (g a).E f := by
  rw [E_lin]; simp only [bind, map_sum, map_smul, ← E_lin]; rfl
@[simp] theorem E_map (μ : Law α) (g : α → β) (f : β → ℝ) :
    (μ.map g).E f = μ.E fun a => f (g a) := by simp [map]
theorem sum_w (μ : Law α) : ∑ a ∈ μ.w.support, μ.w a = 1 := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using μ.total
@[simp] theorem E_const (μ : Law α) (c : ℝ) : (μ.E fun _ => c) = c := by
  simp [E, ← sum_mul, sum_w]
theorem E_add (μ : Law α) (f g : α → ℝ) : (μ.E fun a => f a + g a) = μ.E f + μ.E g := by
  simp [E, mul_add, sum_add_distrib]
theorem E_sub (μ : Law α) (f g : α → ℝ) : (μ.E fun a => f a - g a) = μ.E f - μ.E g := by
  simp [E, mul_sub, sum_sub_distrib]
theorem E_mul (μ : Law α) (c : ℝ) (f : α → ℝ) : (μ.E fun a => c * f a) = c * μ.E f := by
  simp [E, mul_sum, mul_left_comm]
theorem E_mul' (μ : Law α) (c : ℝ) (f : α → ℝ) : (μ.E fun a => f a * c) = μ.E f * c := by
  simp [E, sum_mul, mul_assoc]
theorem E_div (μ : Law α) (c : ℝ) (f : α → ℝ) : (μ.E fun a => f a / c) = μ.E f / c := by
  simp only [div_eq_mul_inv, E_mul']
theorem E_sum {ι : Type} (μ : Law α) (s : Finset ι) (f : ι → α → ℝ) :
    (μ.E fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E, mul_sum]; exact sum_comm
theorem E_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    (μ.E fun a => ν.E (f a)) = ν.E fun b => μ.E fun a => f a b := by
  simp only [E, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
theorem E_mono' (μ : Law α) {f g : α → ℝ} (h : ∀ a, μ.w a ≠ 0 → f a ≤ g a) : μ.E f ≤ μ.E g :=
  sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (h a (Finsupp.mem_support_iff.mp ha)) (μ.nonneg a)
theorem E_mono (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : μ.E f ≤ μ.E g :=
  μ.E_mono' fun a _ => h a
theorem E_congr' (μ : Law α) {f g : α → ℝ} (h : ∀ a, μ.w a ≠ 0 → f a = g a) : μ.E f = μ.E g :=
  le_antisymm (μ.E_mono' fun a ha => (h a ha).le) (μ.E_mono' fun a ha => (h a ha).ge)
theorem E_congr (μ : Law α) {f g : α → ℝ} (h : ∀ a, f a = g a) : μ.E f = μ.E g :=
  μ.E_congr' fun a _ => h a
theorem E_le (μ : Law α) {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : μ.E f ≤ c := by
  simpa using μ.E_mono (g := fun _ => c) h
theorem E_nonneg (μ : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.E f := by
  simpa using μ.E_mono (f := fun _ => 0) h
theorem w_pos (μ : Law α) {a : α} (h : μ.w a ≠ 0) : 0 < μ.w a := lt_of_le_of_ne (μ.nonneg a) h.symm
theorem exists_w (μ : Law α) : ∃ a, μ.w a ≠ 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (μ.sum_w.symm ▸ one_ne_zero :
    ∑ a ∈ μ.w.support, μ.w a ≠ 0)
  exact ⟨a, ha⟩
theorem E_pos (μ : Law α) {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < μ.E f := by
  obtain ⟨a, ha⟩ := μ.exists_w
  exact sum_pos' (fun a _ => mul_nonneg (μ.nonneg a) (h a).le)
    ⟨a, Finsupp.mem_support_iff.mpr ha, mul_pos (μ.w_pos ha) (h a)⟩
theorem E_ind (μ : Law α) (a : α) (f : α → ℝ) :
    (μ.E fun b => if b = a then f b else 0) = μ.w a * f a := by
  rw [μ.E_sup _ (subset_insert a _)]; simp
theorem w_eq (μ : Law α) (a : α) : μ.w a = μ.E fun b => if b = a then 1 else 0 := by
  simp [E_ind]
theorem w_le_E (μ : Law α) (a : α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : μ.w a * f a ≤ μ.E f := by
  rw [← E_ind]; exact μ.E_mono fun b => by split_ifs <;> simp [h]
theorem ext_E {μ ν : Law α} (h : ∀ f, μ.E f = ν.E f) : μ = ν := by
  ext a; rw [w_eq, w_eq, h]
theorem w_map (μ : Law α) (g : α → β) (b : β) : (μ.map g).w b = μ.Pr fun a => g a = b := by
  rw [w_eq, E_map]; rfl
theorem w_bind (μ : Law α) (g : α → Law β) (b : β) :
    (μ.bind g).w b = μ.E fun a => (g a).w b := by
  rw [w_eq, E_bind]; simp only [← w_eq]
theorem E_ne_zero (μ : Law α) {f : α → ℝ} (h : μ.E f ≠ 0) : ∃ a, μ.w a ≠ 0 ∧ f a ≠ 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, mul_ne_zero_iff.mp ha⟩
theorem supp_bind {μ : Law α} {g : α → Law β} {b : β} (h : (μ.bind g).w b ≠ 0) :
    ∃ a, μ.w a ≠ 0 ∧ (g a).w b ≠ 0 := by rw [w_bind] at h; exact μ.E_ne_zero h
theorem supp_ret {a b : α} (h : (ret a).w b ≠ 0) : a = b := by
  by_contra hn; simp [ret, hn] at h
theorem supp_map {μ : Law α} {g : α → β} {b : β} (h : (μ.map g).w b ≠ 0) :
    ∃ a, μ.w a ≠ 0 ∧ g a = b := by
  obtain ⟨a, h1, h2⟩ := supp_bind h; exact ⟨a, h1, supp_ret h2⟩
theorem Pr_nonneg (μ : Law α) (p : α → Prop) : 0 ≤ μ.Pr p :=
  μ.E_nonneg fun a => by split_ifs <;> norm_num
theorem Pr_le_one (μ : Law α) (p : α → Prop) : μ.Pr p ≤ 1 :=
  μ.E_le fun a => by split_ifs <;> norm_num
theorem Pr_mono (μ : Law α) {p q : α → Prop} (h : ∀ a, μ.w a ≠ 0 → p a → q a) : μ.Pr p ≤ μ.Pr q :=
  μ.E_mono' fun a ha => by
    by_cases hp : p a
    · simp [hp, h a ha hp]
    · simp only [hp, ite_false]; split_ifs <;> norm_num
theorem Pr_not (μ : Law α) (p : α → Prop) : (μ.Pr fun a => ¬ p a) = 1 - μ.Pr p := by
  unfold Pr; rw [← μ.E_const 1, ← E_sub, E_const]
  exact μ.E_congr fun a => by by_cases h : p a <;> simp [h]

@[simp] theorem w_unif [Finite α] [Nonempty α] (a : α) : (unif α).w a = (Nat.card α : ℝ)⁻¹ := by
  simp [unif]
theorem E_unif [Fintype α] [Nonempty α] (f : α → ℝ) :
    (unif α).E f = (∑ a, f a) / Fintype.card α := by
  rw [E_fin]; simp [← mul_sum, div_eq_inv_mul]
theorem E_unif_equiv [Finite α] [Nonempty α] [Finite β] [Nonempty β] (e : α ≃ β) (f : β → ℝ) :
    ((unif α).E fun a => f (e a)) = (unif β).E f := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [E_unif, E_unif, Equiv.sum_comp e f, Fintype.card_congr e]
theorem E_unif_inj [Finite α] [Nonempty α] {g : α → α} (hg : Function.Injective g) (f : α → ℝ) :
    ((unif α).E fun a => f (g a)) = (unif α).E f :=
  E_unif_equiv (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)) f
theorem E_unif_add [Finite α] [AddGroup α] (c : α) (f : α → ℝ) :
    ((unif α).E fun a => f (c + a)) = (unif α).E f := E_unif_equiv (Equiv.addLeft c) f
theorem E_unif_add' [Finite α] [AddGroup α] (c : α) (f : α → ℝ) :
    ((unif α).E fun a => f (a + c)) = (unif α).E f := E_unif_equiv (Equiv.addRight c) f
theorem E_unif_prod [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : α × β → ℝ) :
    (unif (α × β)).E f = (unif α).E fun a => (unif β).E fun b => f (a, b) := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  simp only [E_unif, Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, Nat.cast_mul]
  rw [div_div, mul_comm]
/-- a law invariant under all translations is uniform -/
theorem eq_unif_of_inv [Finite α] [AddGroup α] (μ : Law α)
    (h : ∀ c f, (μ.E fun a => f (a + c)) = μ.E f) : μ = unif α := by
  refine ext_E fun f => ?_
  rw [← (unif α).E_const (μ.E f)]
  rw [(unif α).E_congr (g := fun c => μ.E fun a => f (a + c)) (fun c => (h c f).symm), E_comm]
  simp only [E_unif_add, E_const]

section pi
variable {ι : Type} [Fintype ι] {A B : ι → Type}
@[simp] theorem w_pi (μ : ∀ i, Law (A i)) (x) : (pi μ).w x = ∏ i, (μ i).w (x i) := rfl
theorem E_pi_prod (μ : ∀ i, Law (A i)) (g : ∀ i, A i → ℝ) :
    ((pi μ).E fun x => ∏ i, g i (x i)) = ∏ i, (μ i).E (g i) := by
  rw [(pi μ).E_sup _ (s := Fintype.piFinset fun i => (μ i).w.support)
    (fun x hx => Fintype.mem_piFinset.mpr fun i => Finsupp.mem_support_iff.mpr
      (prod_ne_zero_iff.mp (Finsupp.mem_support_iff.mp hx) i (mem_univ i)))]
  simp only [w_pi, ← prod_mul_distrib, E]
  rw [prod_univ_sum]
theorem E_pi_coord (μ : ∀ i, Law (A i)) (i : ι) (g : A i → ℝ) :
    ((pi μ).E fun x => g (x i)) = (μ i).E g := by
  have := E_pi_prod μ (Function.update (fun _ _ => 1) i g)
  rw [prod_eq_single i (fun j _ hj => by simp [Function.update_of_ne hj]) (by simp)] at this
  rw [Function.update_self] at this
  rw [← this]
  refine E_congr _ fun x => ?_
  rw [prod_eq_single i (fun j _ hj => by simp [Function.update_of_ne hj]) (by simp)]
  simp
theorem pi_bind (μ : ∀ i, Law (A i)) (f : ∀ i, A i → Law (B i)) :
    pi (fun i => (μ i).bind (f i)) = (pi μ).bind fun x => pi fun i => f i (x i) := by
  ext y; simp only [w_pi, w_bind]; exact (E_pi_prod μ fun i a => (f i a).w (y i)).symm
theorem pi_ret (x : ∀ i, A i) : pi (fun i => ret (x i)) = ret x := by
  ext y
  simp only [w_pi, ret, Finsupp.single_apply]
  rw [Fintype.prod_ite_zero]; simp [funext_iff]
theorem pi_map (μ : ∀ i, Law (A i)) (f : ∀ i, A i → B i) :
    pi (fun i => (μ i).map (f i)) = (pi μ).map fun x i => f i (x i) := by
  simp only [map, pi_bind, pi_ret]
theorem pi_unif [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    pi (fun i => unif (A i)) = unif (∀ i, A i) := by
  ext y; simp [Nat.card_pi]
end pi

theorem resample {ι : Type} [Fintype ι] {A : ι → Type} (μ : ∀ i, Law (A i)) (S : ι → Prop)
    (f : (∀ i, A i) → ℝ) :
    (pi μ).E f = (pi μ).E fun x => (pi μ).E fun y => f fun i => if S i then x i else y i := by
  have e : μ = fun i => (μ i).bind fun x => (μ i).map fun y => if S i then x else y := by
    funext i; refine ext_E fun g => ?_
    by_cases c : S i <;> simp [c]
  conv_lhs => rw [e, pi_bind]
  simp only [E_bind, pi_map, E_map]

/-- conditional law of a given g a = b (μ itself if b is impossible) -/
def cond (μ : Law α) (g : α → β) (b : β) : Law α :=
  if h : (μ.map g).w b = 0 then μ else
  { w := ((μ.map g).w b)⁻¹ • μ.w.filter (fun a => g a = b)
    nonneg := fun a => by
      have := (μ.map g).nonneg b; have := μ.nonneg a
      simp only [Finsupp.smul_apply, Finsupp.filter_apply, smul_eq_mul]
      split_ifs <;> positivity
    total := by
      rw [map_smul, smul_eq_mul, inv_mul_eq_one₀ h, w_map]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.support_filter, Pr, E,
        sum_filter, Finsupp.filter_apply]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp }

theorem disint (μ : Law α) (g : α → β) :
    μ.map (fun a => (g a, a)) = (μ.map g).bind fun b => (μ.cond g b).map fun a => (b, a) := by
  ext ⟨b, a⟩
  have e1 : (μ.map fun a => (g a, a)).w (b, a) = μ.w a * if g a = b then 1 else 0 := by
    rw [w_map, ← E_ind μ a fun a => if g a = b then 1 else 0]
    exact μ.E_congr fun x => by by_cases h : x = a <;> simp [h]
  have e2 : ∀ b', ((μ.cond g b').map fun a => (b', a)).w (b, a)
      = if b' = b then (μ.cond g b').w a else 0 := fun b' => by
    rw [w_map, w_eq]; by_cases h : b' = b <;> simp [h, Pr]
  rw [e1, w_bind]; simp only [e2, E_ind]
  by_cases h : (μ.map g).w b = 0
  · rw [h, zero_mul]
    have := μ.w_le_E a (f := fun a => if g a = b then 1 else 0) (fun a => by split_ifs <;> norm_num)
    rw [w_map] at h
    exact le_antisymm (this.trans h.le) (mul_nonneg (μ.nonneg a) (by split_ifs <;> norm_num))
  · simp only [cond, h, dite_false, Finsupp.smul_apply, Finsupp.filter_apply, smul_eq_mul]
    split_ifs <;> field_simp
    simp
end Law
end Reproofs
