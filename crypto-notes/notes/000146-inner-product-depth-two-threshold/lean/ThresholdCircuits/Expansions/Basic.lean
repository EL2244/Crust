import ThresholdCircuits.Expansions.Counters

/-!
# Expansions can be added, multiplied and composed

In a sum the masses add up. In a product the counters add up and the masses multiply. When each term is expanded again,
the new rounds come after the old ones. And a large mass can always be traded for lower weights (`Expands.shift`). These
rules take the place of the paper's lemmas on substituting and composing schemes, and they have no error terms.
-/

noncomputable section

namespace ThresholdCircuits.Expands

open Finset Counters

variable {α O O' : Type} [Fintype O] [Fintype O'] {n n' : ℕ} {a b : ℤ} {κ : O → Counters} {κ' : O' → Counters}
  {val : O → ℤ} {val' : O' → ℤ} {μ μ' : ℝ}

theorem nonneg_of_bound {φ : Counters → ℝ} {c : ℝ} {r : ℕ} (h : ∀ k : Counters, |φ k| ≤ c * 2 ^ k r .weight) :
    0 ≤ c := by
  simpa using (abs_nonneg _).trans (h 0)

theorem mono (h : Expands n a κ val μ) (hμ : μ ≤ μ') : Expands n a κ val μ' :=
  ⟨h.nonneg.trans hμ, h.sum_eq, h.integral, fun r hr φ hφ c hc =>
    (h.small r hr φ hφ c hc).trans (mul_le_mul_of_nonneg_left hμ (nonneg_of_bound hc))⟩

/-- Terms with the same counters can be merged or split, and terms that are zero can be dropped. -/
theorem regroup (h : Expands n a κ val μ)
    (e : ∀ φ : Counters → ℝ, (∀ k k' : Counters, (∀ i < n, k i = k' i) → φ k = φ k') →
      ∑ o, φ (κ' o) * val' o = ∑ o, φ (κ o) * val o) : Expands n a κ' val' μ := by
  have key {r ks} (hr : r < n) {φ : Counters → ℝ} (hφ : KnownAt r ks φ) :
      digitSum n r κ' val' φ = digitSum n r κ val φ :=
    e (fun k => φ k * 2 ^ (exponent r n k - k r .place)) fun k k' h => by
      simp only [exponent_congr h, h r hr, hφ k k' (fun i hi => h i (by omega)) fun _ _ => by rw [h r hr]]
  refine ⟨h.nonneg, (e (fun k => 2 ^ exponent 0 n k) fun _ _ h => by simp only [exponent_congr h]).trans h.sum_eq,
    fun r hr φ hφ => ?_, fun r hr φ hφ => key hr hφ ▸ h.small r hr φ hφ⟩
  rw [key hr fun k k' h₁ h₂ => congrArg Int.cast (hφ k k' h₁ h₂)]
  exact h.integral r hr φ hφ

theorem equiv (h : Expands n a κ val μ) (e : O ≃ O') (hκ : ∀ o, κ' (e o) = κ o) (hv : ∀ o, val' (e o) = val o) :
    Expands n a κ' val' μ :=
  h.regroup fun φ _ => (Fintype.sum_equiv e _ _ fun o => by rw [hκ, hv]).symm

/-- An integer is its own only term. -/
theorem refl [Unique O] (n : ℕ) (a : ℤ) : Expands n a (fun _ : O => 0) (fun _ => a) |(a : ℝ)| where
  nonneg := abs_nonneg _
  sum_eq := by simp
  integral r _ φ _ := ⟨φ 0 * a, by simp [digitSum]⟩
  small r _ φ _ c hc := by simpa [digitSum, abs_mul] using mul_le_mul_of_nonneg_right (hc 0) (abs_nonneg (a : ℝ))

theorem zero (hμ : 0 ≤ μ) (ha : a = 0) (h : ∀ o, val o = 0) : Expands n a κ val μ :=
  ⟨hμ, by simp [ha, h], fun _ _ _ _ => ⟨0, by simp [digitSum, h]⟩,
    fun _ _ _ _ _ hc => by simpa [digitSum, h] using mul_nonneg (nonneg_of_bound hc) hμ⟩

/-- With no rounds, an expansion is just a sum. -/
theorem zero_rounds (hμ : 0 ≤ μ) (h : ∑ o, val o = a) : Expands 0 a κ val μ :=
  ⟨hμ, by simp [exponent, ← h], by simp, by simp⟩

/-- An exact identity with powers of 2 is a round. -/
theorem of_eq (x : O → ℤ) (h : ∑ o, (2 : ℝ) ^ x o * val o = a) :
    Expands 1 a (fun o => only .exponent (x o)) val |(a : ℝ)| := by
  have key {ks} {φ : Counters → ℝ} (hφ : KnownAt 0 ks φ) (hk : Counter.exponent ∉ ks) :
      digitSum 1 0 (fun o => only .exponent (x o)) val φ = φ 0 * a := by
    rw [← h, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [hφ _ 0 (by simp) fun k h => ite_eq_right (ne_of_mem_of_not_mem h hk)]
    simp [exponent, only, mul_assoc]
  refine ⟨abs_nonneg _, by simpa [exponent, only] using h, fun r hr φ hφ => ⟨φ 0 * a, ?_⟩, fun r hr φ hφ c hc => ?_⟩ <;>
    obtain rfl : r = 0 := by omega
  · rw [key (fun k k' h₁ h₂ => congrArg Int.cast (hφ k k' h₁ h₂)) (by simp), Int.cast_mul]
  · simpa [key hφ (by simp), abs_mul] using mul_le_mul_of_nonneg_right (hc 0) (abs_nonneg (a : ℝ))

/-- Lowering the weights lowers the mass. -/
theorem shift (H : ℕ) (h : Expands n a κ val (2 ^ H * μ)) : Expands n a (fun o => κ o + only .weight (-H)) val μ := by
  have key (r φ) : digitSum n r (fun o => κ o + only .weight (-H)) val φ =
      digitSum n r κ val fun k => φ (k + only .weight (-H)) := by
    simp only [digitSum, exponent_add, exponent_only_weight]; simp [only]
  refine ⟨nonneg_of_mul_nonneg_right h.nonneg (by positivity), by simpa [exponent_add] using h.sum_eq,
    fun r hr φ hφ => key r _ ▸ h.integral r hr _ (hφ.add_right _), fun r hr φ hφ c hc => ?_⟩
  rw [key]
  refine (h.small r hr _ (hφ.add_right _) (c / 2 ^ H) fun k => (hc _).trans_eq ?_).trans_eq (by field_simp)
  simp [only, zpow_add₀ (two_ne_zero (α := ℝ))]
  ring

/-- A linear combination of expansions with the same counters. -/
theorem linear [Fintype α] {a : α → ℤ} {val : α → O → ℤ} (c : α → ℤ) (h : ∀ i, Expands n (a i) κ (val i) μ) :
    Expands n (∑ i, c i * a i) κ (fun o => ∑ i, c i * val i o) (∑ i, |(c i : ℝ)| * μ) := by
  have key (w : O → ℝ) : ∑ o, w o * (∑ i, c i * val i o : ℤ) = ∑ i, c i * ∑ o, w o * val i o := by
    push_cast
    simp only [mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  refine ⟨sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (h i).nonneg, ?_, fun r hr φ hφ => ?_,
    fun r hr φ hφ b hb => ?_⟩
  · rw [key]; simp [(h _).sum_eq]
  · choose z hz using fun i => (h i).integral r hr φ hφ
    exact ⟨∑ i, c i * z i, (key _).trans (by push_cast; exact sum_congr rfl fun i _ => by rw [← hz]; rfl)⟩
  · rw [digitSum, key, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((h i).small r hr φ hφ b hb) (abs_nonneg _)

theorem const_mul (h : Expands n a κ val μ) (c : ℤ) : Expands n (c * a) κ (fun o => c * val o) (|(c : ℝ)| * μ) := by
  simpa only [Fintype.sum_unique] using linear (fun _ : Unit => c) fun _ => h

/-- A sum of expansions, with all their terms. -/
theorem sigma [Fintype α] {O : α → Type} [∀ i, Fintype (O i)] {a : α → ℤ} {κ : ∀ i, O i → Counters} {val : ∀ i, O i → ℤ}
    {μ : α → ℝ} (h : ∀ i, Expands n (a i) (κ i) (val i) (μ i)) :
    Expands n (∑ i, a i) (fun o : Σ i, O i => κ o.1 o.2) (fun o => val o.1 o.2) (∑ i, μ i) := by
  have key (r φ) : digitSum n r (fun o : Σ i, O i => κ o.1 o.2) (fun o => val o.1 o.2) φ =
      ∑ i, digitSum n r (κ i) (val i) φ := Fintype.sum_sigma _
  refine ⟨sum_nonneg fun i _ => (h i).nonneg, by simp [Fintype.sum_sigma, (h _).sum_eq], fun r hr φ hφ => ?_,
    fun r hr φ hφ b hb => ?_⟩
  · choose z hz using fun i => (h i).integral r hr φ hφ
    exact ⟨∑ i, z i, by simp [key, hz]⟩
  · rw [key, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).small r hr φ hφ b hb)

/-- In a product, the counters add. -/
theorem mul (h : Expands n a κ val μ) (h' : Expands n b κ' val' μ') :
    Expands n (a * b) (fun o : O × O' => κ o.1 + κ' o.2) (fun o => val o.1 * val' o.2) (μ * μ') := by
  have key (r φ) : digitSum n r (fun o : O × O' => κ o.1 + κ' o.2) (fun o => val o.1 * val' o.2) φ =
      digitSum n r κ val fun k => digitSum n r κ' val' fun k' => φ (k + k') := by
    simp only [digitSum, Fintype.sum_prod_type, sum_mul, exponent_add, Pi.add_apply, add_sub_add_comm,
      zpow_add₀ (two_ne_zero (α := ℝ)), Int.cast_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have known {r ks} {φ : Counters → ℝ} (hφ : KnownAt r ks φ) :
      KnownAt r ks fun k => digitSum n r κ' val' fun k' => φ (k + k') :=
    fun k₁ k₂ h₁ h₂ => congrArg _ (funext fun k' => hφ.add_right k' k₁ k₂ h₁ h₂)
  refine ⟨mul_nonneg h.nonneg h'.nonneg, ?_, fun r hr φ hφ => ?_, fun r hr φ hφ c hc => ?_⟩
  · rw [Int.cast_mul, ← h.sum_eq, ← h'.sum_eq, sum_mul_sum, Fintype.sum_prod_type]
    simp only [exponent_add, zpow_add₀ (two_ne_zero (α := ℝ)), Int.cast_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · choose z hz using fun k => h'.integral r hr _ (hφ.add_left k)
    simp only [key, hz]
    refine h.integral r hr z fun k k' h₁ h₂ => ?_
    have := known (φ := (φ ·)) (fun k k' h₁ h₂ => congrArg Int.cast (hφ k k' h₁ h₂)) k k' h₁ h₂
    simpa only [hz, Int.cast_inj] using this
  · rw [key]
    refine (h.small r hr _ (known hφ) (c * μ') fun k => ?_).trans_eq (by ring)
    refine (h'.small r hr _ (hφ.add_left k) (c * 2 ^ k r .weight) fun k' => (hc _).trans_eq ?_).trans_eq (by ring)
    simp only [Pi.add_apply, zpow_add₀ (two_ne_zero (α := ℝ)), mul_assoc]

theorem prod_fin {k : ℕ} {O : Fin k → Type} [∀ i, Fintype (O i)] {a : Fin k → ℤ} {κ : ∀ i, O i → Counters}
    {val : ∀ i, O i → ℤ} {μ : Fin k → ℝ} (h : ∀ i, Expands n (a i) (κ i) (val i) (μ i)) :
    Expands n (∏ i, a i) (fun o : ∀ i, O i => ∑ i, κ i (o i)) (fun o => ∏ i, val i (o i)) (∏ i, μ i) := by
  induction k with
  | zero => simpa using refl (O := ∀ i, O i) n 1
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact ((h 0).mul (ih fun i => h i.succ)).equiv (Fin.consEquiv O)
      (fun o => by simp [Fin.sum_univ_succ, Fin.consEquiv_apply])
      fun o => by simp [Fin.prod_univ_succ, Fin.consEquiv_apply]

/-- Any number of factors can be expanded at once. -/
theorem prod [Fintype α] [DecidableEq α] {O : α → Type} [∀ i, Fintype (O i)] {a : α → ℤ} {κ : ∀ i, O i → Counters}
    {val : ∀ i, O i → ℤ} {μ : α → ℝ} (h : ∀ i, Expands n (a i) (κ i) (val i) (μ i)) :
    Expands n (∏ i, a i) (fun o : ∀ i, O i => ∑ i, κ i (o i)) (fun o => ∏ i, val i (o i)) (∏ i, μ i) := by
  let e := (Fintype.equivFin α).symm
  rw [← e.prod_comp, ← e.prod_comp]
  refine (prod_fin fun i => h (e i)).regroup fun φ _ => Fintype.sum_equiv (e.piCongrLeft O).symm _ _ fun o => ?_
  rw [← e.prod_comp, ← e.sum_comp]
  simp only [Equiv.piCongrLeft_symm_apply]

/-- **Composition.** Expand each term again. The digits of the early rounds are unchanged, since the late rounds are
exact, and a digit of a late round is a sum of digits of the terms. -/
theorem comp {O' : O → Type} [∀ o, Fintype (O' o)] {κ' : ∀ o, O' o → Counters} {val' : ∀ o, O' o → ℤ} {μ' : O → ℝ}
    (h : Expands n a κ val μ) (h' : ∀ o, Expands n' (val o) (κ' o) (val' o) (μ' o)) (hμ : ∑ o, μ' o ≤ μ) :
    Expands (n + n') a (fun o : Σ o, O' o => append n (κ o.1) (κ' o.1 o.2)) (fun o => val' o.1 o.2) μ := by
  have early {r ks} (hr : r < n) {φ : Counters → ℝ} (hφ : KnownAt r ks φ) :
      digitSum (n + n') r (fun o : Σ o, O' o => append n (κ o.1) (κ' o.1 o.2)) (fun o => val' o.1 o.2) φ =
        digitSum n r κ val φ := by
    simp only [digitSum, Fintype.sum_sigma, ← (h' _).sum_eq, mul_sum, exponent_append hr.le, append_of_lt hr]
    refine sum_congr rfl fun o _ => sum_congr rfl fun o' _ => ?_
    rw [hφ _ (κ o) (fun i hi => append_of_lt (by omega)) fun _ _ => by rw [append_of_lt hr], add_sub_right_comm,
      zpow_add₀ two_ne_zero]
    ring
  have late (r φ) :
      digitSum (n + n') (n + r) (fun o : Σ o, O' o => append n (κ o.1) (κ' o.1 o.2)) (fun o => val' o.1 o.2) φ =
        ∑ o, digitSum n' r (κ' o) (val' o) fun k => φ (append n (κ o) k) := by
    simp only [digitSum, Fintype.sum_sigma, exponent_append_add, append_add]
  have cases {r} (hr : r < n + n') : r < n ∨ ∃ r' < n', r = n + r' :=
    (lt_or_ge r n).imp_right fun _ => ⟨r - n, by omega, by omega⟩
  refine ⟨h.nonneg, ?_, fun r hr φ hφ => ?_, fun r hr φ hφ c hc => ?_⟩
  · simp only [Fintype.sum_sigma, exponent_append (Nat.zero_le n), zpow_add₀ (two_ne_zero (α := ℝ)), mul_assoc,
      ← mul_sum, (h' _).sum_eq, h.sum_eq]
  · replace hr := cases hr
    obtain hr | ⟨r, hr, rfl⟩ := hr
    · rw [early hr fun k k' h₁ h₂ => congrArg Int.cast (hφ k k' h₁ h₂)]
      exact h.integral r hr φ hφ
    · choose z hz using fun o => (h' o).integral r hr _ (hφ.append (κ o))
      exact ⟨∑ o, z o, by simp [late, hz]⟩
  · replace hr := cases hr
    obtain hr | ⟨r, hr, rfl⟩ := hr
    · exact early hr hφ ▸ h.small r hr φ hφ c hc
    · rw [late]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun o _ =>
        (h' o).small r hr _ (hφ.append _) c fun k => by simpa using hc (append n (κ o) k)).trans ?_)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hμ (nonneg_of_bound hc)

end ThresholdCircuits.Expands
