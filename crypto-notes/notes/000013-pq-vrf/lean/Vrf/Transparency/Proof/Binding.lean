import Vrf.Transparency.Proof.Entries
/-! # Binding, and few keys -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal
variable {B K Q α σ : Type} {A : Q → Type} [Fintype B]

/-- The oracles with the permutation, and the list of its entries that were read. -/
def logged (h : Host A σ) (P : Equiv.Perm B) : Host (Two (fun _ : Bool × B => B) A) (List (B × B) × σ)
  | .inl z, s => .pure (both P z, entry z (both P z) :: s.1, s.2)
  | .inr c, s => (h c s.2).map fun r => (r.1, s.1, r.2)
/-- Two entries that were read stand in the relation `C`, which each answer meets with a given entry in at most `w` ways. -/
theorem clash_le (h : Host A σ) (C : B × B → B × B → Prop) (sy : ∀ a b, C a b → C b a) (ir : ∀ a, ¬ C a a) (w q : ℕ)
    (hw : ∀ z e, (Finset.univ.filter fun v => C (entry z v) e).card ≤ w) (hq : q < card B)
    (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) α) : ∀ m L s, Law.Calls Sum.isLeft D m → L.length + m ≤ q →
    part L (fun P => mean (lawWith (logged h P) D (L, s)) fun r => ind (∃ a ∈ r.2.1, ∃ b ∈ r.2.1, C a b)) ≤
      (ind (∃ a ∈ L, ∃ b ∈ L, C a b) + (m * L.length + m.choose 2 : ℕ) * (w / (card B - q : ℕ))) * weight L := by
  induction D with
  | ret a => intro m L s _ _; simp only [lawWith, mean_pure]; rw [part_const]; gcongr; exact le_self_add
  | draw l k ih =>
    intro m L s c e; simp only [lawWith, mean_bind, part_mean]; exact mean_le _ fun b hb => ih b m L s (c b hb) e
  | ask x k ih =>
    intro m L s c e
    rcases x with z | x
    swap
    · simp only [lawWith, mean_bind, logged, mean_map, part_mean]
      exact mean_le _ fun r _ => ih r.1 m L r.2 (c.2 r.1) e
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel c.1).symm⟩
    simp only [lawWith, mean_bind, logged, mean_pure]
    rw [part_read L z fun v P => mean (lawWith (logged h P) (k v) (entry z v :: L, s)) _]
    refine (Finset.sum_le_sum fun v _ => ih v m _ s (c.2 v) (by simp; omega)).trans ?_
    have q0 : ((card B - q : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hq).ne'
    have one : ∀ v, ind (∃ a ∈ entry z v :: L, ∃ b ∈ entry z v :: L, C a b) * weight (entry z v :: L) ≤
        ind (∃ a ∈ L, ∃ b ∈ L, C a b) * weight (entry z v :: L) +
          (L.map fun e => ind (C (entry z v) e)).sum * (weight L / (card B - q : ℕ)) := fun v => by
      by_cases o : ∃ a ∈ L, ∃ b ∈ L, C a b
      · rw [ind_pos o]; exact le_add_right (by gcongr; exact ind_le_one _)
      by_cases n : ∃ e ∈ L, C (entry z v) e
      · obtain ⟨e', he, hc⟩ := n
        refine le_add_left (mul_le_mul' ((ind_le_one _).trans ?_) ?_)
        · rw [← ind_pos hc]; exact List.single_le_sum (by simp) _ (List.mem_map_of_mem he)
        · rw [ENNReal.le_div_iff_mul_le (.inl q0) (.inl (by simp)), mul_comm]
          refine le_trans ?_ (weight_le fun m => o ⟨_, m, _, he, hc⟩)
          gcongr; omega
      · rw [ind_neg (by simp only [List.mem_cons]; grind)]; simp
    have two : ∑ v, (L.map fun e => ind (C (entry z v) e)).sum ≤ L.length * (w : ℝ≥0∞) := by
      clear one e ih
      induction L with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons, Nat.cast_succ, add_mul, one_mul]
        rw [add_comm]; gcongr
        simpa [ind] using hw z e
    rw [← choose_step, Nat.cast_add L.length]; simp only [List.length_cons]
    generalize m * (L.length + 1) + m.choose 2 = n
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, weight_read, ← add_assoc]
    gcongr
    refine (Finset.sum_le_sum fun v _ => one v).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, weight_read]
    refine add_le_add le_rfl ((mul_le_mul_left two _).trans_eq ?_)
    simp only [div_eq_mul_inv]; ring

variable [AddCommGroup B] [AddCommGroup K] [Fintype K] (inn out : K →+ B)
omit [Fintype B] [Fintype K] in
@[simp] theorem keyed_apply (P : Equiv.Perm B) (k : K) (h : B) : keyed inn out P k h = P (h + inn k) + out k := rfl
omit [Fintype B] in
theorem card_split : card K = Nat.card out.range * Nat.card out.ker := by
  rw [← Nat.card_eq_fintype_card, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup out.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange out).toEquiv]
omit [Fintype B] in
theorem fiber_le (c : B) : (Finset.univ.filter fun d => out d = c).card ≤ Nat.card out.ker := by
  rcases (Finset.univ.filter fun d => out d = c).eq_empty_or_nonempty with e | ⟨u, hu⟩
  · simp [e]
  · rw [Nat.card_eq_fintype_card, card_subtype]
    exact Finset.card_le_card_of_injOn (· - u) (fun d hd => by simp_all) fun _ _ _ _ h => sub_left_injective h

theorem binding : Binding := by
  intro B K Q A _ _ _ _ inn out E D q inj c lt ε
  have main : ε ≤ Nat.card out.ker * (q + 2).choose 2 / (card B - (q + 2)) := by
    let C (a b : B × B) := ∃ d, d ≠ 0 ∧ a.1 - b.1 = inn d ∧ b.2 - a.2 = out d
    let D' : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) Unit := D.bind fun r =>
      .ask (.inl (true, r.1 + inn r.2.1)) fun _ => .ask (.inl (true, r.1 + inn r.2.2)) fun _ => .ret ()
    have c' : Law.Calls Sum.isLeft D' (q + 2) := calls_bind c fun _ => by simp [Law.Calls]
    have hw : ∀ z e, (Finset.univ.filter fun v => C (entry z v) e).card ≤ Nat.card out.ker := by
      rintro ⟨_ | _, x⟩ e
      · refine le_trans ?_ (fiber_le out (e.2 - x))
        refine (Finset.card_le_card (t := (Finset.univ.filter fun d => out d = e.2 - x).image fun d => e.1 + inn d) ?_).trans
          Finset.card_image_le
        simp only [C, entry, Finset.subset_iff, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        rintro v ⟨d, -, h₁, h₂⟩; exact ⟨d, h₂.symm, by rw [← h₁]; simp⟩
      · refine le_trans (Finset.card_le_one.2 ?_) Nat.card_pos
        simp only [C, entry, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro v ⟨d, -, h₁, h₂⟩ v' ⟨d', -, h₁', h₂'⟩
        obtain rfl := inj (h₁.symm.trans h₁')
        exact sub_right_injective (h₂.trans h₂'.symm)
    have key := fun s => clash_le E.answer C (fun a b ⟨d, h₀, h₁, h₂⟩ => ⟨-d, by simpa, by simp [← h₁], by simp [← h₂]⟩)
      (fun a ⟨d, h₀, h₁, _⟩ => h₀ (inj (by simp [← h₁]))) _ (q + 2) (fun z e => by convert hw z e) lt D' _ [] s c' (by simp)
    have run : ∀ P s, Early.out E.answer ((fun r => r.2.1 ≠ r.2.2 ∧ keyed inn out P r.2.1 r.1 = keyed inn out P r.2.2 r.1) <$>
        fixing P D) s ind ≤ mean (lawWith (logged E.answer P) D' ([], s)) fun r => ind (∃ a ∈ r.2.1, ∃ b ∈ r.2.1, C a b) :=
      fun P s => by
      rw [out_map, out_fixing, abs (h := logged E.answer P) Prod.snd (fun _ => True) (by simp)
        (by rintro (z | c) s - ψ <;> simp [logged, beside]) D _ ([], s) trivial]
      simp only [D', ← Prog.bind_eq, mean_lawWith_seq, lawWith, logged, mean_bind, mean_pure, Early.out]
      refine mean_mono _ fun r _ => ind_mono fun ⟨h₁, h₂⟩ => ⟨_, .tail _ (.head _), _, .head _, r.1.2.1 - r.1.2.2,
        sub_ne_zero.2 h₁, by simp [entry], ?_⟩
      simp only [keyed_apply] at h₂
      simp only [entry, both, if_true, map_sub]; rw [sub_eq_sub_iff_add_eq_add, h₂.symm, add_comm]
    simp only [ε, pr_eq_out]
    rw [ideally_toReal _ fun P => mean_le_one _ fun s => out_le_one ..]
    refine (ENNReal.toReal_mono (b := ((q + 2).choose 2 : ℕ) * ((Nat.card out.ker : ℕ) / (card B - (q + 2) : ℕ))) ?_ ?_).trans_eq ?_
    · exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt lt).ne'))
    · rw [mean_comm]
      refine mean_le _ fun s _ => (mean_mono _ fun P _ => run P s).trans ?_
      simpa [part_nil] using key s
    · rw [ENNReal.toReal_mul, ENNReal.toReal_div]
      simp only [ENNReal.toReal_natCast, Nat.cast_sub lt.le]; push_cast; ring
  refine ⟨main, fun hq => ?_⟩
  have hq' : (q : ℝ) + 2 ≤ 2 ^ 319 := by exact_mod_cast hq
  have hc : ((q + 2).choose 2 : ℝ) ≤ (q + 2) ^ 2 / 2 := by simpa using Nat.choose_le_pow_div (α := ℝ) 2 (q + 2)
  have fin : ∀ κ j : ℕ, Sized κ inn out → 2 ^ κ = 2 ^ 128 * 2 ^ j → ε ≤ 2 ^ j * (q + 2) ^ 2 / 2 ^ 320 := fun κ j s e => by
    have hk : Nat.card out.ker = 2 ^ j := by
      have := card_split out; rw [s.key, s.image, e] at this; exact (Nat.eq_of_mul_eq_mul_left (by positivity) this).symm
    rw [hk, s.block] at main
    refine main.trans ?_
    push_cast
    calc _ ≤ (2 : ℝ) ^ j * ((q + 2) ^ 2 / 2) / 2 ^ 319 := by gcongr; linarith [show (2 : ℝ) ^ 320 = 2 * 2 ^ 319 by ring]
      _ = _ := by ring
  exact ⟨fun s => by simpa using fin _ 0 s (by simp), fun s => (fin _ 8 s (by norm_num)).trans_eq (by ring)⟩

theorem few : Few := by
  intro F K Sh _ _ _ _ _ inn out cut short inj ε
  have main : ∀ m, ε m ≤ card F ^ 2 * (card K).choose (m + 1) / (card F).descFactorial (m + 1) := fun m => by
    have one : ∀ (h y : F), ∀ S ∈ Finset.univ.powersetCard (m + 1), mean (unif (Equiv.Perm F))
        (fun P => ind (∀ k ∈ S, P (h + inn k) + out k = y)) ≤ ((card F).descFactorial (m + 1) : ℝ≥0∞)⁻¹ := fun h y S hS => by
      by_cases o : Set.InjOn out S
      · have i : Function.Injective fun k => (h + inn k, y - out k) := fun a b e => inj (by simpa using congrArg Prod.fst e)
        have := Ideal.perm_count (S.image fun k => (h + inn k, y - out k))
          (by simp only [Finset.coe_image]; rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ e; rw [inj (add_left_cancel e)])
          (by simp only [Finset.coe_image]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e; rw [o ha hb (sub_right_injective e)])
        rw [Finset.card_image_of_injective _ i, (Finset.mem_powersetCard.1 hS).2] at this
        simpa [eq_sub_iff_add_eq] using this.le
      · refine ((mean_ind_eq_zero ..).2 fun P _ f => o fun a ha b hb e => inj (add_left_cancel (a := h) (P.injective ?_))).trans_le
          zero_le
        exact add_right_cancel ((f a ha).trans (e ▸ f b hb).symm)
    refine (mass_le (ε := card F ^ 2 * ((card K).choose (m + 1) * ((card F).descFactorial (m + 1) : ℝ≥0∞)⁻¹)) ?_ ?_).trans_eq
      (by simp [div_eq_mul_inv, mul_assoc, -Nat.descFactorial_succ])
    · refine ENNReal.mul_ne_top (by simp) ?_
      by_cases z : (card F).descFactorial (m + 1) = 0
      · rw [Nat.choose_eq_zero_of_lt ((card_le_of_injective _ inj).trans_lt (Nat.descFactorial_eq_zero_iff_lt.1 z))]; simp
      · exact ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 z))
    calc _ ≤ mean (unif (Equiv.Perm F)) fun P => ind (∃ x ∈ (Finset.univ : Finset (F × F)) ×ˢ Finset.univ.powersetCard (m + 1),
          ∀ k ∈ x.2, P (x.1.1 + inn k) + out k = x.1.2) := mean_ind_mono _ fun P _ n => by
          simp only [Anchored.Cipher.Few, not_forall, not_le] at n
          obtain ⟨h, y, n⟩ := n
          obtain ⟨T, hT, e⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt n)
          refine ⟨((h, y), T.toFinset), ?_, fun k hk => hT (Set.mem_toFinset.1 hk)⟩
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          rw [Set.encard_eq_coe_toFinset_card] at e; exact_mod_cast e
      _ ≤ _ := by
          refine (mean_ind_exists_le ..).trans ((Finset.sum_le_sum fun x hx => one _ _ _ (Finset.mem_product.1 hx).2).trans_eq ?_)
          simp [sq, mul_assoc]
  have fin : ∀ κ j : ℕ, Sized κ inn out → (2 ^ 320 : ℝ) ^ 2 * ((2 ^ κ) ^ 5 / 120) / (2 ^ 320).descFactorial 5 ≤ 1 / 2 ^ j →
      ε 4 ≤ 1 / 2 ^ j := fun κ j s e => by
    refine (main 4).trans (le_trans ?_ e)
    have : ((2 ^ κ).choose 5 : ℝ) ≤ (2 ^ κ) ^ 5 / 120 := by simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 5 (2 ^ κ)
    rw [s.block, s.key, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
  exact ⟨main, fun s => fin _ _ s (by norm_num [Nat.descFactorial]), fun s => fin _ _ s (by norm_num [Nat.descFactorial])⟩
end Vrf.Transparency.Ideal
