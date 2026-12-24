import Vrf.Lattice.Proof.Claims.Pack
/-! # The chances of unclear claims and fragile values -/
namespace Vrf.Lattice.Claims
open Classical Common Finset
open scoped ENNReal

theorem split {Q N U m : ℕ} [NeZero Q] [NeZero N] [NeZero U] (h : Q = N * U) (F : (Fin m → ℤ) → (Fin m → ℤ) → ℝ≥0∞) :
    mean (unif (Fin m → ZMod Q)) (fun w => F (fun i => (w i).val / U) fun i => (w i).val % U) =
      mean (unif (Fin m → Fin N)) fun a => mean (unif (Fin m → Fin U)) fun b => F (fun i => (a i).val) fun i => (b i).val := by
  have u : 0 < U := Nat.pos_of_neZero U
  let f : ZMod Q → Fin N × Fin U := fun x =>
    (⟨x.val / U, (Nat.div_lt_iff_lt_mul u).2 (h ▸ ZMod.val_lt x)⟩, ⟨x.val % U, Nat.mod_lt _ u⟩)
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨fun x y e => ZMod.val_injective Q (by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    rw [← Nat.div_add_mod x.val U, e.1, e.2, Nat.div_add_mod]), by simp [← h]⟩
  let e := (Equiv.piCongrRight fun _ : Fin m => Equiv.ofBijective f hf).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← mean_unif_prod (fun x : (Fin m → Fin N) × (Fin m → Fin U) => F (fun i => (x.1 i).val) fun i => (x.2 i).val),
    ← mean_unif_congr e]
  rfl
theorem marginal {α : Type} [Fintype α] [Nonempty α] {m : ℕ} (i : Fin m) (g : α → ℝ≥0∞) :
    mean (unif (Fin m → α)) (fun a => g (a i)) = mean (unif α) g := by
  have := mean_unif_congr (Equiv.funSplitAt i α) fun x => g x.1
  simp only [mean_unif_prod, mean_const] at this
  exact this
theorem some_le {M m : ℕ} [NeZero M] {β : Type} (E : ℤ → Prop) (T : Finset β) (f : β → ℤ)
    (h : ∀ a : ℤ, 0 ≤ a → a < M → E a → ∃ x ∈ T, f x = a) :
    mean (unif (Fin m → Fin M)) (fun a => ind (∃ i, E (a i).val)) ≤ .ofReal (m * #T / M) := by
  have one : mean (unif (Fin M)) (fun a => ind (E a.val)) ≤ #T / Fintype.card (Fin M) := by
    refine mean_unif_set {a : Fin M | E a.val} #T ?_
    rw [← Function.Injective.encard_image (f := fun a : Fin M => (a.val : ℤ)) fun a b e => Fin.ext (by simpa using e),
      ← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le f _)
    rintro _ ⟨a, ha, rfl⟩
    exact h _ (by positivity) (Int.ofNat_lt.2 a.2) ha
  have := mean_ind_exists_le univ (unif (Fin m → Fin M)) fun i a => E (a i).val
  simp only [mem_univ, true_and] at this
  refine this.trans ((sum_le_sum fun i _ => (marginal i fun a : Fin M => ind (E a.val)).le.trans one).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_neZero M), ENNReal.ofReal_mul (by positivity)]
  simp [mul_div_assoc]

variable {P : Params} {n : ℕ}
theorem unclearAt (h : Fits P) (hn : n ≤ P.longest) (a : ℤ) (h0 : 0 ≤ a) (h1 : a < (2 ^ P.places n : ℕ)) (e : ¬ ClearAt P n a) :
    let N : ℤ := 2 ^ P.β * J; let U : ℤ := P.unit n
    ∃ x ∈ Ico 0 N ×ˢ Ico (0 : ℤ) (2 * P.G), ((x.1 * P.Q - N * (U / 2 - P.G * U) - 1) / (N * U) - x.2) % 2 ^ P.places n = a := by
  intro N U
  have u : 0 < U := by simp only [U]; exact_mod_cast h.unit_pos hn
  have hN : 0 < N := by simp only [N, J]; positivity
  have q : (P.Q : ℤ) = 2 ^ P.places n * U := by rw [h.Q hn]; push_cast; rfl
  have hQ : (0 : ℤ) < P.Q := by rw [q]; positivity
  have NU : 0 < N * U := by positivity
  have G : (0 : ℤ) ≤ P.G * U := by positivity
  change ¬ N * (a * U + U / 2 - P.G * U) / P.Q = N * (a * U + U / 2 + P.G * U) / P.Q at e
  set t := N * (a * U + U / 2 + P.G * U) / P.Q
  have t1 : t * P.Q ≤ N * (a * U + U / 2 + P.G * U) := Int.ediv_mul_le _ hQ.ne'
  have t2 : N * (a * U + U / 2 - P.G * U) < t * P.Q := (Int.ediv_lt_iff_lt_mul hQ).1
    (lt_of_le_of_ne (Int.ediv_le_ediv hQ (mul_le_mul_of_nonneg_left (by linarith) hN.le)) e)
  set c := (t * P.Q - N * (U / 2 - P.G * U) - 1) / (N * U) with hc
  have c1 : a ≤ c := (Int.le_ediv_iff_mul_le NU).2 (by linarith)
  have c2 : c < a + 2 * P.G := (Int.ediv_lt_iff_lt_mul NU).2 (by linarith)
  refine ⟨(t % N, c - a), by simp [Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, c1]; linarith, ?_⟩
  have : t % N * P.Q - N * (U / 2 - P.G * U) - 1 = t * P.Q - N * (U / 2 - P.G * U) - 1 + -(t / N) * 2 ^ P.places n * (N * U) := by
    rw [Int.emod_def, q]; ring
  simp only
  rw [this, Int.add_mul_ediv_right _ _ NU.ne', ← hc, show c + -(t / N) * 2 ^ P.places n - (c - a) = a + -(t / N) * 2 ^ P.places n by ring,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]
theorem one_nonneg (n : ℕ) : 0 ≤ one P n := by unfold one; positivity
theorem unclear_le (h : Fits P) (hn : n ≤ P.longest) :
    mean (unif (Value P)) (fun w => ind (∃ i, ¬ ClearAt P n (lift P w i / P.unit n))) ≤ .ofReal (P.m * one P n : ℚ) := by
  have : NeZero (P.unit n) := ⟨(h.unit_pos hn).ne'⟩
  have := split (h.Q hn) fun (a : Fin P.m → ℤ) _ => ind (∃ i, ¬ ClearAt P n (a i))
  simp only [mean_const] at this
  refine this.le.trans ((some_le _ _ _ (unclearAt h hn)).trans (ENNReal.ofReal_le_ofReal ?_))
  have e : (2 ^ P.β * (J : ℤ)).toNat = 2 ^ P.β * J := by exact_mod_cast Int.toNat_natCast (2 ^ P.β * J)
  have e' : (2 * (P.G : ℤ)).toNat = 2 * P.G := by exact_mod_cast Int.toNat_natCast (2 * P.G)
  simp only [card_product, Int.card_Ico, sub_zero, e, e', one]
  push_cast
  rw [mul_div_assoc]
  gcongr _ * (?_ / _)
  have : (0 : ℝ) ≤ 2 ^ P.β * J := by positivity
  nlinarith
theorem mass_le {α : Type} {p : PMF α} {E : α → Prop} {c : ℚ} (hc : 0 ≤ c) (h : mean p (fun a => ind (E a)) ≤ .ofReal c) :
    Core.mass p {a | E a} ≤ c := ENNReal.toReal_le_of_le_ofReal (by exact_mod_cast hc) (mean_ind p E ▸ h)
theorem not_clear (h : Fits P) (hn : n ≤ P.longest) (w : Value P) :
    ¬ Clear P (prefixClaim P (lift P w) n) ↔ ∃ i, ¬ ClearAt P n (lift P w i / P.unit n) := by
  rw [h.clear hn (lift_range w), not_forall]
theorem unclear : Unclear := fun P h => by
  have p (n) : 0 ≤ P.m * one P n := mul_nonneg (by positivity) (one_nonneg n)
  exact ⟨fun n hn => mass_le (p n) (by simpa only [not_clear h hn] using unclear_le h hn),
    mass_le (p _) ((mean_ind_mono _ fun w _ e => (not_clear h le_rfl w).1 (claimOf_none h e)).trans (unclear_le h le_rfl))⟩
theorem never (h : Fits P) (hn : n ≤ P.longest) (e : 2 ^ P.places n ≤ 2 * P.G * J * 2 ^ P.β) (a : ℤ) : ¬ ClearAt P n a := by
  have u : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos hn
  have q : (P.Q : ℤ) = 2 ^ P.places n * P.unit n := by rw [h.Q hn]; push_cast; rfl
  have hQ : (0 : ℤ) < P.Q := by rw [q]; positivity
  have e' : (2 : ℤ) ^ P.places n ≤ 2 * P.G * J * 2 ^ P.β := by exact_mod_cast e
  have := Int.ediv_le_ediv hQ (show 2 ^ P.β * J * (a * P.unit n + P.unit n / 2 - P.G * P.unit n) + 1 * P.Q ≤
    2 ^ P.β * J * (a * P.unit n + P.unit n / 2 + P.G * P.unit n) by rw [q]; nlinarith)
  rw [Int.add_mul_ediv_right _ _ hQ.ne'] at this
  simp only [ClearAt]; omega
/-- The claim reaches `n` bytes, and a scalar is near a multiple of its unit. -/
theorem term (h : Fits P) (h1 : 1 ≤ n) (hn : n ≤ P.longest) {B : ℚ} (hB : 0 ≤ B) :
    mean (unif (Value P)) (fun w => ind ((n = 1 ∨ ∃ i, ¬ ClearAt P (n - 1) (lift P w i / P.unit (n - 1))) ∧
      ∃ i, ∃ t : ℤ, |((lift P w i - t * P.unit n : ℤ) : ℝ)| ≤ B)) ≤
    .ofReal (min 1 (P.m * one P (n - 1)) * (P.m * (2 * B + 1) * 2 ^ P.places n / P.Q) : ℚ) := by
  have : NeZero (P.unit n) := ⟨(h.unit_pos hn).ne'⟩
  have u : (0 : ℤ) < P.unit n := by exact_mod_cast h.unit_pos hn
  obtain ⟨k, hk⟩ := h.dvd (Nat.sub_le n 1) hn
  let A (a : Fin P.m → ℤ) := n = 1 ∨ ∃ i, ¬ ClearAt P (n - 1) (a i / k)
  let E (r : ℤ) := ∃ t : ℤ, |((r - t * P.unit n : ℤ) : ℝ)| ≤ B
  have a1 (w : Value P) : A (fun i => (w i).val / P.unit n) ↔ n = 1 ∨ ∃ i, ¬ ClearAt P (n - 1) (lift P w i / P.unit (n - 1)) := by
    simp only [A, hk, Nat.cast_mul, ← Int.ediv_ediv_of_nonneg u.le, lift]
  have s1 := split (h.Q hn) fun a b => ind (A a) * ind (∃ i, E (b i))
  have s2 := split (h.Q hn) fun a _ => ind (A a)
  simp only [mean_mul, mean_mul_const, mean_const, a1] at s1 s2
  have m1 : (1 : ℚ) ≤ P.m := by exact_mod_cast Nat.pos_of_dvd_of_pos h.1 (by norm_num)
  have pA : mean (unif (Value P)) (fun w => ind (n = 1 ∨ ∃ i, ¬ ClearAt P (n - 1) (lift P w i / P.unit (n - 1)))) ≤
      .ofReal (min 1 (P.m * one P (n - 1)) : ℚ) := by
    rcases le_total 1 (P.m * one P (n - 1)) with c | c
    · rw [min_eq_left c]; simpa using mean_ind_le_one _ _
    · rw [min_eq_right c]
      by_cases e : n = 1
      · subst e
        refine (mean_ind_le_one _ _).trans (ENNReal.one_le_ofReal.2 ?_)
        have : (1 : ℚ) ≤ one P (1 - 1) := by
          simp only [one, Params.places, J, Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, div_one]
          exact one_le_mul_of_one_le_of_one_le (by push_cast; nlinarith [(Nat.cast_nonneg P.G : (0 : ℚ) ≤ _)]) (one_le_pow₀ one_le_two)
        exact_mod_cast one_le_mul_of_one_le_of_one_le m1 this
      · simpa only [e, false_or] using unclear_le h (n := n - 1) (by omega)
  have f0 : 0 ≤ ⌊B⌋ := Int.floor_nonneg.2 hB
  have pE := some_le (M := P.unit n) (m := P.m) E (Icc (-⌊B⌋) ⌊B⌋) (· % P.unit n) (by
    rintro r r0 r1 ⟨t, ht⟩
    refine ⟨r - t * P.unit n, mem_Icc.2 (abs_le.1 (Int.le_floor.2 (by exact_mod_cast ht))), ?_⟩
    simp [Int.emod_eq_of_lt r0 r1])
  calc _ ≤ mean (unif (Value P)) _ := mean_mono _ fun w _ => by
        rw [ind_and]
        refine mul_le_mul_right (ind_mono ?_) _
        rintro ⟨i, t, ht⟩
        exact (⟨i, t - lift P w i / P.unit n, by rw [Int.emod_def]; convert ht using 3; simp only [lift]; ring⟩ :
          ∃ i, E (((w i).val : ℤ) % P.unit n))
    _ = _ := s1
    _ ≤ _ := by
      rw [← s2, Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast le_min zero_le_one (mul_nonneg (by positivity) (one_nonneg _)))]
      refine mul_le_mul' pA (pE.trans (ENNReal.ofReal_le_ofReal ?_))
      have c : ((#(Icc (-⌊B⌋) ⌊B⌋) : ℤ) : ℝ) = 2 * ⌊B⌋ + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have fl : ((⌊B⌋ : ℤ) : ℝ) ≤ B := by exact_mod_cast Int.floor_le B
      have ur : (0 : ℝ) < P.unit n := by exact_mod_cast u
      rw [Int.cast_natCast] at c
      rw [c, h.Q hn]; push_cast
      rw [mul_comm ((2 : ℝ) ^ _), mul_comm _ ((2 : ℝ) ^ _), mul_comm _ ((2 : ℝ) ^ _), mul_div_mul_left _ _ (by positivity)]
      gcongr
theorem rare : Rare := fun P h B hB => by
  have p (n) : 0 ≤ P.m * one P n := mul_nonneg (by positivity) (one_nonneg n)
  have p' (n) : 0 ≤ if 2 ^ P.places n ≤ 2 * P.G * J * 2 ^ P.β then 0 else
      min 1 (P.m * one P (n - 1)) * (P.m * (2 * B + 1) * 2 ^ P.places n / P.Q) := by
    split_ifs; exacts [le_rfl, mul_nonneg (le_min zero_le_one (p _)) (by positivity)]
  refine mass_le (add_nonneg (p _) (sum_nonneg fun n _ => p' n)) ?_
  let T (n) (w : Value P) := ¬ 2 ^ P.places n ≤ 2 * P.G * J * 2 ^ P.β ∧
    (n = 1 ∨ ∃ i, ¬ ClearAt P (n - 1) (lift P w i / P.unit (n - 1))) ∧ ∃ i, ∃ t : ℤ, |((lift P w i - t * P.unit n : ℤ) : ℝ)| ≤ B
  refine (mean_ind_mono _ (E' := fun w => (∃ i, ¬ ClearAt P P.longest (lift P w i / P.unit P.longest)) ∨
    ∃ n ∈ Icc 1 P.longest, T n w) fun w _ hw => ?_).trans ((mean_ind_or_le ..).trans ?_)
  · cases e : claimOf P (lift P w) with
    | none => exact .inl ((not_clear h le_rfl w).1 (claimOf_none h e))
    | some c =>
      have near := hw c e
      obtain ⟨n, a, b, rfl, d, first⟩ := claimOf_iff.1 e
      rw [h.length] at near
      refine .inr ⟨n, mem_Icc.2 ⟨a, b⟩, fun x => ?_, ?_, near⟩
      · exact never h b x _ ((h.clear b (lift_range w)).1 d ⟨0, Nat.pos_of_dvd_of_pos h.1 (by norm_num)⟩)
      · exact or_iff_not_imp_left.2 fun x => (not_clear h (by omega) w).1 (first _ (by omega) (by omega))
  · rw [fragile, Rat.cast_add, Rat.cast_sum, ENNReal.ofReal_add (by exact_mod_cast p _) (sum_nonneg fun n _ => by exact_mod_cast p' n),
      ENNReal.ofReal_sum_of_nonneg fun n _ => by exact_mod_cast p' n]
    refine add_le_add (unclear_le h le_rfl) ((mean_ind_exists_le ..).trans (sum_le_sum fun n hn => ?_))
    split_ifs with c
    · exact (mean_le _ fun w _ => (ind_neg fun x => x.1 c).le).trans zero_le
    · simpa only [T, c, not_false_eq_true, true_and] using term h (mem_Icc.1 hn).1 (mem_Icc.1 hn).2 hB
end Vrf.Lattice.Claims
