import PrivacyLifting.ReopenDerivation
open Finset Classical
noncomputable section
namespace SearchSampler
variable {S Y : Type}

/-- Hoeffding's lemma for one bit. -/
theorem bern {q θ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (hθ : 0 ≤ θ) :
    Real.log (1 + (Real.exp θ - 1) * q) ≤ θ * q + θ ^ 2 / 8 := by
  have pos : ∀ x : ℝ, 0 < 1 + (Real.exp x - 1) * q := fun x => by
    have := Real.exp_pos x
    rcases q0.eq_or_lt with h | h
    · rw [← h]; simp
    · nlinarith [mul_pos this h]
  have dM : ∀ x : ℝ, HasDerivAt (fun x => 1 + (Real.exp x - 1) * q) (Real.exp x * q) x := fun x =>
    (((Real.hasDerivAt_exp x).sub_const 1).mul_const q).const_add 1
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => q + x / 4 - Real.exp x * q / (1 + (Real.exp x - 1) * q))
      (1 / 4 - (Real.exp x * q * (1 + (Real.exp x - 1) * q) - Real.exp x * q * (Real.exp x * q)) /
        (1 + (Real.exp x - 1) * q) ^ 2) x := fun x =>
    (((hasDerivAt_id x).div_const 4).const_add q).sub (((Real.hasDerivAt_exp x).mul_const q).div (dM x) (pos x).ne')
  have m2 : Monotone (fun x => q + x / 4 - Real.exp x * q / (1 + (Real.exp x - 1) * q)) :=
    monotone_of_deriv_nonneg (fun x => (d2 x).differentiableAt) fun x => by
      rw [(d2 x).deriv, sub_nonneg, div_le_iff₀ (pow_pos (pos x) 2)]
      nlinarith [sq_nonneg (1 + (Real.exp x - 1) * q - 2 * (Real.exp x * q))]
  have d1 : ∀ x : ℝ, HasDerivAt (fun x => x * q + x * x / 8 - Real.log (1 + (Real.exp x - 1) * q))
      (1 * q + (1 * x + x * 1) / 8 - Real.exp x * q / (1 + (Real.exp x - 1) * q)) x := fun x =>
    (((hasDerivAt_id x).mul_const q).add (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 8)).sub ((dM x).log (pos x).ne')
  have m1 : MonotoneOn (fun x => x * q + x * x / 8 - Real.log (1 + (Real.exp x - 1) * q)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (d1 x).continuousAt.continuousWithinAt)
      (fun x _ => (d1 x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(d1 x).deriv]
        have := m2 (show (0 : ℝ) ≤ x from interior_subset hx)
        simp only [Real.exp_zero, sub_self, zero_mul, add_zero, div_one, one_mul, zero_div] at this
        linarith
  have := m1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hθ) hθ
  simp only [Real.exp_zero, sub_self, zero_mul, add_zero, Real.log_one, zero_div] at this
  linarith

theorem gibbs [Fintype Y] {p q M : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hM : ∀ y, 1 ≤ M y) (ac : ∀ y, q y = 0 → p y = 0) :
    ∑ y, p y * Real.log (M y) ≤ ∑ y, p y * Real.log (p y / q y) + Real.log (∑ y, q y * M y) := by
  have Z1 : 1 ≤ ∑ y, q y * M y := hq.2 ▸ sum_le_sum fun y _ => le_mul_of_one_le_right (hq.1 y) (hM y)
  set Z := ∑ y, q y * M y with hZ
  have Z0 : 0 < Z := by linarith
  have pt : ∀ y, p y * Real.log (M y) ≤ p y * Real.log (p y / q y) + p y * Real.log Z + (q y * M y / Z - p y) := fun y => by
    have M0 : 0 < M y := by linarith [hM y]
    rcases (hp.1 y).eq_or_lt with h | h
    · rw [← h]; have := hq.1 y; simp only [zero_mul, zero_add, sub_zero]; positivity
    have qy : 0 < q y := (hq.1 y).lt_of_ne fun e => h.ne' (ac y e.symm)
    have a := Real.log_le_sub_one_of_pos (show 0 < q y * M y / Z / p y by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_div (by positivity) Z0.ne', Real.log_mul qy.ne' M0.ne'] at a
    rw [Real.log_div h.ne' qy.ne']
    have b := mul_le_mul_of_nonneg_left a h.le
    have c : p y * (q y * M y / Z / p y - 1) = q y * M y / Z - p y := by field_simp
    rw [c] at b
    linarith
  refine (sum_le_sum fun y _ => pt y).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, hp.2, ← hZ, div_self Z0.ne']
  ring

theorem chain [Fintype Y] (next : S → Y → S) (out bad : S → Prop) (K D : S → Y → ℝ) {δ θ : ℝ} (hδ : 0 ≤ δ) (hθ : 0 ≤ θ)
    (hK : ∀ s, IsLaw (K s)) (hD : ∀ s, IsLaw (D s))
    (hc : ∀ s, ¬ bad s → (∀ y, D s y = 0 → K s y = 0) ∧ ∑ y, K s y * Real.log (K s y / D s y) ≤ δ) (n : ℕ) :
    ∀ s, θ * run next ⊥ out K n s ≤
      n * δ + Real.log (1 + (Real.exp θ - 1) * run next ⊥ out D n s) + θ * run next bad ⊥ K n s := by
  have e0 : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
  have M1 : ∀ n s, 1 ≤ 1 + (Real.exp θ - 1) * run next ⊥ out D n s := fun n s =>
    le_add_of_nonneg_right (mul_nonneg e0 (run_mem next ⊥ out D hD n s).1)
  induction n with
  | zero => intro s; by_cases h : out s <;> simp [run, h]
  | succ n ih =>
    intro s
    by_cases hb : bad s
    · have a := mul_le_mul_of_nonneg_left (run_mem next ⊥ out K hK (n + 1) s).2 hθ
      have c : run next bad ⊥ K (n + 1) s = 1 := by simp [run, hb]
      have d : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) * δ := by positivity
      have := Real.log_nonneg (M1 (n + 1) s)
      rw [c]; linarith
    · have g := gibbs (hK s) (hD s) (fun y => M1 n (next s y)) (hc s hb).1
      have e1 : run next ⊥ out K (n + 1) s = ∑ y, K s y * run next ⊥ out K n (next s y) := by simp [run]
      have e2 : run next ⊥ out D (n + 1) s = ∑ y, D s y * run next ⊥ out D n (next s y) := by simp [run]
      have e3 : run next bad ⊥ K (n + 1) s = ∑ y, K s y * run next bad ⊥ K n (next s y) := by simp [run, hb]
      have e4 : ∑ y, D s y * (1 + (Real.exp θ - 1) * run next ⊥ out D n (next s y)) =
          1 + (Real.exp θ - 1) * ∑ y, D s y * run next ⊥ out D n (next s y) := by
        simp only [mul_add, mul_one, sum_add_distrib, (hD s).2, mul_sum, mul_left_comm]
      have u := sum_le_sum fun y (_ : y ∈ univ) => mul_le_mul_of_nonneg_left (ih (next s y)) ((hK s).1 y)
      simp only [mul_add (K s _), sum_add_distrib, mul_left_comm (K s _) θ, ← mul_sum, ← sum_mul, (hK s).2, one_mul] at u
      rw [e4] at g
      rw [e1, e2, e3]
      push_cast
      linarith [(hc s hb).2]

theorem run_compl [Fintype Y] (next : S → Y → S) (out : S → Prop) (K : S → Y → ℝ) (hK : ∀ s, IsLaw (K s)) (n : ℕ) :
    ∀ s, run next ⊥ (fun s => ¬ out s) K n s = 1 - run next ⊥ out K n s := by
  induction n with
  | zero => intro s; by_cases h : out s <;> simp [run, h]
  | succ n ih => intro s; simp [run, ih, mul_sub, (hK s).2]

theorem swapKL1 [Fintype Y] (next : S → Y → S) (out bad : S → Prop) (K D : S → Y → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ s, IsLaw (K s)) (hD : ∀ s, IsLaw (D s))
    (hc : ∀ s, ¬ bad s → (∀ y, D s y = 0 → K s y = 0) ∧ ∑ y, K s y * Real.log (K s y / D s y) ≤ δ) (n : ℕ) (s : S) :
    run next ⊥ out K n s - run next ⊥ out D n s ≤ √(n * δ / 2) + run next bad ⊥ K n s := by
  by_contra c
  have c := not_le.mp c
  have r0 := Real.sqrt_nonneg (n * δ / 2)
  have rr := Real.mul_self_sqrt (show 0 ≤ n * δ / 2 by positivity)
  set x := run next ⊥ out K n s - run next ⊥ out D n s - run next bad ⊥ K n s with hx
  have x0 : 0 ≤ 4 * x := by linarith
  have a := chain next out bad K D hδ x0 hK hD hc n s
  have b := bern (run_mem next ⊥ out D hD n s).1 (run_mem next ⊥ out D hD n s).2 x0
  have d : √(n * δ / 2) < x := by linarith
  have e : 4 * x * x ≤ n * δ + (4 * x) ^ 2 / 8 := by
    have : 4 * x * x = 4 * x * run next ⊥ out K n s - 4 * x * run next ⊥ out D n s - 4 * x * run next bad ⊥ K n s := by
      rw [← mul_sub, ← mul_sub]
    linarith
  nlinarith

theorem swapKL [Fintype Y] (next : S → Y → S) (out bad : S → Prop) (K D : S → Y → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ s, IsLaw (K s)) (hD : ∀ s, IsLaw (D s))
    (hc : ∀ s, ¬ bad s → (∀ y, D s y = 0 → K s y = 0) ∧ ∑ y, K s y * Real.log (K s y / D s y) ≤ δ) (n : ℕ) (s : S) :
    |run next ⊥ out K n s - run next ⊥ out D n s| ≤ √(n * δ / 2) + run next bad ⊥ K n s := by
  have a := swapKL1 next out bad K D hδ hK hD hc n s
  have b := swapKL1 next (fun s => ¬ out s) bad K D hδ hK hD hc n s
  rw [run_compl next out K hK, run_compl next out D hD] at b
  exact abs_le.mpr ⟨by linarith, a⟩

theorem run_bot [Fintype Y] (next : S → Y → S) (K : S → Y → ℝ) (n : ℕ) : ∀ s, run next ⊥ ⊥ K n s = 0 := by
  induction n with
  | zero => intro s; simp [run]
  | succ n ih => intro s; simp [run, ih]

theorem run_stop [Fintype Y] (next : S → Y → S) (stop out : S → Prop) (K : S → Y → ℝ) (hK : ∀ s, IsLaw (K s)) (n : ℕ) :
    ∀ s, run next ⊥ out K n s ≤ run next stop out K n s ∧
      run next stop out K n s ≤ run next ⊥ out K n s + run next stop ⊥ K n s := by
  induction n with
  | zero => intro s; simp [run]
  | succ n ih =>
    intro s
    by_cases h : stop s
    · have a := run_mem next ⊥ out K hK (n + 1) s
      have b : run next stop out K (n + 1) s = 1 := by simp [run, h]
      have c : run next stop ⊥ K (n + 1) s = 1 := by simp [run, h]
      rw [b, c]; exact ⟨a.2, by linarith [a.1]⟩
    · have e1 : run next ⊥ out K (n + 1) s = ∑ y, K s y * run next ⊥ out K n (next s y) := by simp [run]
      have e2 : run next stop out K (n + 1) s = ∑ y, K s y * run next stop out K n (next s y) := by simp [run, h]
      have e3 : run next stop ⊥ K (n + 1) s = ∑ y, K s y * run next stop ⊥ K n (next s y) := by simp [run, h]
      rw [e1, e2, e3, ← sum_add_distrib]
      exact ⟨sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _).1 ((hK s).1 y),
        sum_le_sum fun y _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (ih _).2 ((hK s).1 y)⟩

/-- A halted run is an unhalted run that parks at its first stop state. -/
theorem run_park [Fintype Y] (next : S → Y → S) (stop out : S → Prop) (K D : S → Y → ℝ) (hD : ∀ s, IsLaw (D s)) (n : ℕ) :
    ∀ z : S × Prop, run (fun (z : S × Prop) y => if z.2 ∨ stop z.1 then (z.1, True) else (next z.1 y, False)) ⊥ (fun z => z.2 ∨ out z.1)
      (fun z => if z.2 ∨ stop z.1 then D z.1 else K z.1) n z = if z.2 then 1 else run next stop out K n z.1 := by
  induction n with
  | zero => intro z; by_cases h : z.2 <;> simp [run, h]
  | succ n ih =>
    intro z
    rw [run]
    simp only [ih]
    by_cases h : z.2 <;> by_cases h' : stop z.1 <;> simp [run, h, h', (hD z.1).2]

theorem lift_gen [Fintype Y] (C : (Y → ℝ) → (Y → ℝ) → Prop) (η : ℝ) (R : ℕ) (hr : ∀ p, C p p)
    (sw : ∀ (S : Type) (next : S → Y → S) (out bad : S → Prop) (K D : S → Y → ℝ), (∀ s, IsLaw (K s)) → (∀ s, IsLaw (D s)) →
      (∀ s, ¬ bad s → C (K s) (D s)) → ∀ s, |run next ⊥ out K R s - run next ⊥ out D R s| ≤ η + run next bad ⊥ K R s)
    (next : S → Y → S) (out bad bad' : S → Prop) (K K' D : S → Y → ℝ) (hK : ∀ s, IsLaw (K s)) (hK' : ∀ s, IsLaw (K' s))
    (hD : ∀ s, IsLaw (D s)) (h : ∀ s, (¬ bad s → C (K s) (D s)) ∧ (¬ bad' s → C (K' s) (D s))) (s : S) :
    |run next ⊥ out K R s - run next ⊥ out K' R s| -
      min (run next bad ⊥ K R s + run next bad' ⊥ K' R s) (run next (bad ⊔ bad') ⊥ K R s) ≤ 2 * η := by
  have park : ∀ (out : S → Prop) (K : S → Y → ℝ), (∀ s, IsLaw (K s)) → (∀ s, ¬ (bad ⊔ bad') s → C (K s) (D s)) →
      |run next (bad ⊔ bad') out K R s - run next (bad ⊔ bad') out D R s| ≤ η := fun out K hK hc => by
    have := sw (S × Prop) (fun (z : S × Prop) y => if z.2 ∨ (bad ⊔ bad') z.1 then (z.1, True) else (next z.1 y, False))
      (fun z => z.2 ∨ out z.1) ⊥ (fun z => if z.2 ∨ (bad ⊔ bad') z.1 then D z.1 else K z.1)
      (fun z => if z.2 ∨ (bad ⊔ bad') z.1 then D z.1 else D z.1)
      (fun z => by split_ifs; exacts [hD _, hK _]) (fun z => by split_ifs; exacts [hD _, hD _])
      (fun z _ => by split_ifs with c; exacts [hr _, hc _ fun d => c (Or.inr d)]) (s, False)
    rw [run_park next _ out K D hD, run_park next _ out D D hD, run_bot] at this
    simpa using this
  have one : ∀ out : S → Prop, run next ⊥ out K' R s ≤ run next ⊥ out K R s + run next (bad ⊔ bad') ⊥ K R s + 2 * η := fun out => by
    have a := abs_le.mp (park out K hK fun s c => (h s).1 fun d => c (Or.inl d))
    have b := abs_le.mp (park out K' hK' fun s c => (h s).2 fun d => c (Or.inr d))
    linarith [a.1, b.2, (run_stop next (bad ⊔ bad') out K hK R s).2, (run_stop next (bad ⊔ bad') out K' hK' R s).1]
  have u := one out
  have v := one fun s => ¬ out s
  rw [run_compl next out K hK, run_compl next out K' hK'] at v
  have a := abs_le.mp (sw S next out bad K D hK hD (fun s => (h s).1) s)
  have b := abs_le.mp (sw S next out bad' K' D hK' hD (fun s => (h s).2) s)
  rw [sub_le_iff_le_add, add_min]
  exact le_min (abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem lift : Lift := by
  intro S X Y _ next out bad bad' hdr D K K' δ R s hδ hD hK Near gap
  constructor
  · intro h
    rw [mul_assoc]
    exact lift_gen (fun p q => (∑ y, |p y - q y|) / 2 ≤ δ) (R * δ) R (fun p => by simpa using hδ)
      (fun S next out bad K D a b c => swap next out bad K D δ hδ a b c R)
      next out bad bad' K K' (fun s => D (hdr s)) (fun s => (hK s).1) (fun s => (hK s).2) (fun s => hD _) h s
  · intro h
    exact lift_gen (fun p q => (∀ y, q y = 0 → p y = 0) ∧ ∑ y, p y * Real.log (p y / q y) ≤ δ) _ R
      (fun p => ⟨fun _ e => e, le_of_eq_of_le (sum_eq_zero fun y _ => by by_cases e : p y = 0 <;> simp [e]) hδ⟩)
      (fun S next out bad K D a b c => swapKL next out bad K D hδ a b c R)
      next out bad bad' K K' (fun s => D (hdr s)) (fun s => (hK s).1) (fun s => (hK s).2) (fun s => hD _) h s
end SearchSampler
