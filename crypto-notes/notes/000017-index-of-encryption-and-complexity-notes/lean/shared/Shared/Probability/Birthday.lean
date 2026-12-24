import Shared.Probability.Basic

/-! # Random functions, random permutations and the birthday bound -/

noncomputable section

open Function

variable {α β ι : Type*}

/-! ## Collisions among independent samples -/

/-- **The birthday bound,** for independent samples from any law. -/
theorem Law.pr_iid_not_injective_le [Fintype ι] (μ : Law α) :
    ((μ.iid ι).pr fun x => ¬Injective x) ≤ (Fintype.card ι).choose 2 * μ.collision := by
  classical
  have pair (i j : ι) (ne : j ≠ i) : ((μ.iid ι).pr fun x => x i = x j) = μ.collision := by
    rw [pr_pi_update _ i]
    simp only [update_self, update_of_ne ne]
    exact ex_pi_apply (fun _ : ι => μ) j μ.mass
  suffices ∀ S : Finset ι, ((μ.iid ι).pr fun x => ∃ i ∈ S, ∃ j ∈ S, x i = x j ∧ i ≠ j) ≤ S.card.choose 2 * μ.collision by
    simpa [not_injective_iff] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have new := (μ.iid ι).pr_exists_mem_le_card_mul S fun j hj => (pair i j fun e => hi (e ▸ hj)).le
    rw [Finset.card_insert_of_notMem hi, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_mul]
    refine (pr_le_add _ fun x => ?_).trans (add_le_add new ih)
    simp only [Finset.mem_insert]
    rintro ⟨a, rfl | ha, b, rfl | hb, e, ne⟩
    exacts [absurd rfl ne, .inl ⟨b, hb, e⟩, .inl ⟨a, ha, e.symm⟩, .inr ⟨a, ha, b, hb, e, ne⟩]

theorem collision_unif [Fintype α] [Nonempty α] : (unif α).collision = 1 / Fintype.card α :=
  ((unif α).ex_congr mass_unif).trans (Law.ex_const _ _)

theorem pr_not_injective_le_choose [Fintype ι] [Fintype α] [Nonempty α] :
    ((unif (ι → α)).pr fun x => ¬Injective x) ≤ (Fintype.card ι).choose 2 / Fintype.card α := by
  simpa only [unif_fun, collision_unif, mul_one_div] using (unif α).pr_iid_not_injective_le (ι := ι)

theorem pr_not_injective [Fintype ι] [Fintype α] [Nonempty α] :
    ((unif (ι → α)).pr fun x => ¬Injective x) ≤ Fintype.card ι ^ 2 / Fintype.card α := by
  refine pr_not_injective_le_choose.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [Nat.cast_choose_two]
  nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]

/-! ## Prescribed values -/

/-- The probability that a random function has prescribed values at distinct points. -/
theorem pr_fun_forall_eq [Finite α] [Fintype β] [Nonempty β] [Fintype ι] {x : ι → α} (hx : Injective x) (y : ι → β) :
    ((unif (α → β)).pr fun f => ∀ i, f (x i) = y i) = 1 / Fintype.card β ^ Fintype.card ι := by
  have h := congrArg (Law.pr · fun z : ι → β => ∀ i, z i = y i) (Law.pi_map_comp (fun _ : α => unif β) hx)
  simp only [Law.pr_map, Law.pr_pi_forall _ fun i b => b = y i, pr_unif_eq] at h
  rw [unif_fun, h, Finset.prod_const, Finset.card_univ, one_div_pow]

variable [Fintype α]

/-- Given the values of a random permutation at some points, its value at a new point is uniform on the rest. -/
theorem pr_perm_next {S : Finset ι} {x y : ι → α} (hy : Set.InjOn y S) {a b : α} (ha : ∀ i ∈ S, x i ≠ a)
    (hb : ∀ i ∈ S, y i ≠ b) :
    ((Fintype.card α - S.card : ℕ) * (unif (Equiv.Perm α)).pr fun π => π a = b ∧ ∀ i ∈ S, π (x i) = y i) =
      (unif (Equiv.Perm α)).pr fun π => ∀ i ∈ S, π (x i) = y i := by
  classical
  symm
  rw [Law.pr_eq_sum_fiber _ _ fun π : Equiv.Perm α => π a, ← Finset.sum_subset (Finset.subset_univ (S.image y)ᶜ),
    ← nsmul_eq_mul, ← Finset.card_image_of_injOn hy, ← Finset.card_compl, ← Finset.sum_const]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have fix (i) (hi : i ∈ S) : Equiv.swap b c (y i) = y i :=
      Equiv.swap_apply_of_ne_of_ne (hb i hi) fun e => Finset.mem_compl.1 hc (Finset.mem_image.2 ⟨i, hi, e⟩)
    rw [← pr_unif_comp (law_mul_left (Equiv.swap b c))]
    refine Law.pr_congr _ fun π => ?_
    simp +contextual only [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, fix]
  · refine fun c _ hc => Law.pr_eq_zero _ fun π h => hc (Finset.mem_compl.2 fun mem => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 mem
    exact ha i hi (π.injective ((h.2 i hi).trans h.1.symm))

/-- The probability that a random permutation has prescribed values at some points. -/
theorem pr_perm_forall_mem_eq (S : Finset ι) {x y : ι → α} (hx : Set.InjOn x S) (hy : Set.InjOn y S) :
    ((unif (Equiv.Perm α)).pr fun π => ∀ i ∈ S, π (x i) = y i) = 1 / (Fintype.card α).descFactorial S.card := by
  classical
  refine eq_one_div_of_mul_eq_one_right ?_
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have sub : (S : Set ι) ⊆ (insert j S : Finset ι) := fun i hi => Finset.mem_insert_of_mem hi
    have new {z : ι → α} (hz : Set.InjOn z (insert j S : Finset ι)) (i) (hi : i ∈ S) : z i ≠ z j :=
      fun e => hj (hz (sub hi) (Finset.mem_insert_self j S) e ▸ hi)
    rw [← ih (hx.mono sub) (hy.mono sub), ← pr_perm_next (hy.mono sub) (new hx) (new hy),
      Finset.card_insert_of_notMem hj, Nat.descFactorial_succ, Nat.cast_mul]
    simp only [Finset.forall_mem_insert]
    ring

theorem pr_perm_forall_eq [Fintype ι] {x y : ι → α} (hx : Injective x) (hy : Injective y) :
    ((unif (Equiv.Perm α)).pr fun π => ∀ i, π (x i) = y i) = 1 / (Fintype.card α).descFactorial (Fintype.card ι) := by
  simpa using pr_perm_forall_mem_eq Finset.univ hx.injOn hy.injOn

theorem law_perm_apply [Nonempty α] (a : α) : (law fun π : Equiv.Perm α => π a) = unif α := by
  classical
  exact law_eq_unif_of_symm fun b c => ⟨Equiv.mulLeft (Equiv.swap b c), fun π => by simp [Equiv.swap_apply_eq_iff]⟩

theorem mass_law_perm_comp [Fintype ι] {x : ι → α} (hx : Injective x) (y : ι → α) [Decidable (Injective y)] :
    (law fun (π : Equiv.Perm α) i => π (x i)).mass y =
      if Injective y then 1 / ((Fintype.card α).descFactorial (Fintype.card ι) : ℝ) else 0 := by
  split_ifs with hy
  · exact (Law.pr_congr _ fun _ => funext_iff).trans (pr_perm_forall_eq hx hy)
  · exact (unif (Equiv.Perm α)).pr_eq_zero fun π e => hy (e ▸ π.injective.comp hx)

variable [Nonempty α] [Fintype ι]

/-- The exact probability that uniform samples are distinct. -/
theorem pr_unif_injective : (unif (ι → α)).pr Injective =
    (Fintype.card α).descFactorial (Fintype.card ι) / Fintype.card α ^ Fintype.card ι := by
  classical
  rcases lt_or_ge (Fintype.card α) (Fintype.card ι) with lt | le
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 lt, Nat.cast_zero, zero_div]
    exact Law.pr_eq_zero _ fun x hx => not_le.2 lt (Fintype.card_le_of_injective x hx)
  obtain ⟨x⟩ := Embedding.nonempty_of_card_le le
  have total := (law fun (π : Equiv.Perm α) i => π (x i)).sum_mass
  simp only [mass_law_perm_comp x.injective, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div] at total
  rw [pr_unif, eq_of_div_eq_one total, Fintype.card_fun, Nat.cast_pow]

/-- The values of a random permutation at distinct points are uniform samples, conditioned to be distinct. -/
theorem law_perm_comp {x : ι → α} (hx : Injective x) :
    (law fun (π : Equiv.Perm α) i => π (x i)) = (unif (ι → α)).cond Injective := by
  classical
  refine Law.ext_mass fun y => ?_
  rw [mass_law_perm_comp hx, Law.mass_cond (pr_unif_pos ⟨x, hx⟩), pr_unif_injective, mass_unif, Fintype.card_fun,
    Nat.cast_pow, div_div_div_cancel_right₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))]

/-- Sampling without replacement is close to sampling with replacement. -/
theorem close_perm_comp {x : ι → α} (hx : Injective x) :
    Close ((Fintype.card ι).choose 2 / Fintype.card α) (law fun (π : Equiv.Perm α) i => π (x i)) (unif (ι → α)) :=
  law_perm_comp hx ▸ ((close_cond _ _).mono pr_not_injective_le_choose).symm

/-- The birthday bound in the other direction. -/
theorem pr_unif_injective_le_exp :
    (unif (ι → α)).pr Injective ≤ Real.exp (-((Fintype.card ι).choose 2 / Fintype.card α)) := by
  rw [pr_unif_injective]
  have pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  generalize Fintype.card α = n at pos
  induction Fintype.card ι with
  | zero => simp
  | succ q ih =>
    have step : ((n - q : ℕ) : ℝ) / n ≤ Real.exp (-(q / n)) := by
      rcases le_total n q with h | h
      · simp [Nat.sub_eq_zero_of_le h, (Real.exp_pos _).le]
      · rw [Nat.cast_sub h, sub_div, div_self pos.ne']
        linarith [Real.add_one_le_exp (-(q / n))]
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', mul_div_mul_comm, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add, add_div, neg_add, Real.exp_add]
    exact mul_le_mul step ih (by positivity) (Real.exp_pos _).le
