import Support.TransversalLevelDefs

/-! Level lemmas for Lv. -/
open Polynomial Finset Module
namespace SampledLists
open PinProtocolCounts
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]
  {x : ι → F} {v : ι → R → F} {κ : ℕ} {T : Finset ι} {N N' : Submodule F[X] (PG F R)}

lemma Lv_mono {i j : ℕ} (h : i ≤ j) (hN : N ≤ N') : Lv x v κ T N i ≤ Lv x v κ T N' j :=
  fun _ a => ⟨Vs_mono h a.1, hN a.2⟩
lemma Rk2.mono {U U' : Submodule F (PG F R)} (h : Rk2 U) (hU : U ≤ U') : Rk2 U' :=
  let ⟨a, ha, b, hb, e⟩ := h; ⟨a, hU ha, b, hU hb, e⟩
lemma Rk2.ne_bot {U : Submodule F (PG F R)} (h : Rk2 U) : U ≠ ⊥ := by
  rintro rfl
  obtain ⟨a, ha, b, hb, e⟩ := h
  rw [Submodule.mem_bot] at ha
  exact e (by funext i; simp [cross, ha])
lemma lead_zeroN {j : ℕ} {π : PG F R} (h : π ∈ Lv x v κ T N (j + 1)) :
    lead κ j π = 0 ↔ π ∈ Lv x v κ T N j :=
  (lead_zero h.1).trans ⟨fun e => ⟨e, h.2⟩, fun e => e.1⟩
lemma sh_memN {j l : ℕ} {π : PG F R} (h : π ∈ Lv x v κ T N j) (hl : j ≤ l) :
    sh (l - j) π ∈ Lv x v κ T N l := ⟨sh_mem h.1 hl, N.smul_mem (X ^ (l - j)) h.2⟩
lemma Lv_fin (hT : Tr x T) {j : ℕ} (hc : κ + j ≤ T.card) : FiniteDimensional F (Lv x v κ T N j) :=
  have := (Vs_top (v := v) hT hc).1
  Submodule.finiteDimensional_of_le inf_le_left
lemma dl_le (hT : Tr x T) {j : ℕ} (hc : κ + j ≤ T.card) : dl x v κ T N j ≤ j :=
  have := (Vs_top (v := v) hT hc).1
  (Submodule.finrank_mono inf_le_left).trans (Vs_top hT hc).2
lemma Lv_zero (hT : Tr x T) (hc : κ ≤ T.card) : Lv x v κ T N 0 = ⊥ :=
  have := Lv_fin (v := v) (N := N) hT (j := 0) hc
  Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (dl_le hT hc))

lemma rank_oneN (hT : Tr x T) (hc : κ ≤ T.card) {l : ℕ}
    (H : ∀ a ∈ Lv x v κ T N (l + 1), ∀ b ∈ Lv x v κ T N (l + 1), lead κ l b ≠ 0 →
      ∃ c : F, lead κ l a = c • lead κ l b) :
    ∀ n i j, i + j ≤ n → i ≤ l + 1 → j ≤ l + 1 → ∀ a ∈ Lv x v κ T N i, ∀ b ∈ Lv x v κ T N j,
      cross a b = 0 := by
  have z : ∀ a b, b ∈ Lv x v κ T N 0 → cross a b = 0 := fun a b hb => by
    rw [Vs_det hT (j := 0) hc hb.1 (Polynomial.ext fun n => hb.1.1 n n.zero_le)]
    funext i; simp [cross]
  intro n
  induction n with
  | zero => intro i j h _ _ a _ b hb; obtain rfl : j = 0 := by omega
            exact z a b hb
  | succ n ih =>
    have key : ∀ i j, j ≤ i → i + j ≤ n + 1 → i ≤ l + 1 → ∀ a ∈ Lv x v κ T N i, ∀ b ∈ Lv x v κ T N j,
        cross a b = 0 := by
      intro i j hji h hi a ha b hb
      rcases j with _ | j
      · exact z a b hb
      rcases i with _ | i
      · omega
      by_cases e : lead κ j b = 0
      · exact ih (i + 1) j (by omega) hi (by omega) a ha b ((lead_zeroN hb).1 e)
      obtain ⟨c, hc⟩ := H _ (sh_memN ha hi) _ (sh_memN hb (hji.trans hi))
        (by rwa [lead_sh b (by omega)])
      rw [lead_sh a (by omega), lead_sh b (by omega)] at hc
      have m := (lead_zeroN (sub_mem ha (Submodule.smul_mem _ c (sh_memN hb hji)))).1
        (by rw [map_sub, map_smul, lead_sh b (by omega), hc, sub_self])
      rw [← ih i (j + 1) (by omega) (by omega) (by omega) _ m b hb]
      funext r
      simp only [cross, sh, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
        Pi.smul_apply, smul_eq_C_mul]
      ring
    intro i j h hi hj a ha b hb
    rcases le_total j i with e | e
    · exact key i j e h hi a ha b hb
    · funext r; rw [cross_swap, key j i e (by omega) hj b hb a ha]; simp

lemma dl_lead (hT : Tr x T) {l : ℕ} (hc : κ + (l + 1) ≤ T.card) :
    finrank F (LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)) + dl x v κ T N l =
      dl x v κ T N (l + 1) := by
  have := Lv_fin (v := v) (N := N) hT hc
  have e := LinearMap.finrank_range_add_finrank_ker (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)
  have k : LinearMap.ker (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype) =
      (Lv x v κ T N l).comap (Lv x v κ T N (l + 1)).subtype := Submodule.ext fun π => lead_zeroN π.2
  rwa [k, (Submodule.comapSubtypeEquivOfLe (Lv_mono l.le_succ le_rfl)).finrank_eq] at e

lemma dl_two (hT : Tr x T) {l : ℕ} (hc : κ + (l + 1) ≤ T.card) (h : Rk2 (Lv x v κ T N (l + 1))) :
    dl x v κ T N l + 2 ≤ dl x v κ T N (l + 1) := by
  have e := dl_lead (v := v) (N := N) hT hc
  obtain ⟨a, ha, b, hb, h⟩ := h
  by_contra hn
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 (show finrank F (LinearMap.range
    (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)) ≤ 1 by omega)
  refine h (rank_oneN hT (by omega) (l := l) (fun a ha b hb e0 => ?_) _ _ _ le_rfl le_rfl le_rfl a ha b hb)
  obtain ⟨c, hc⟩ := hw ⟨_, ⟨a, ha⟩, rfl⟩
  obtain ⟨d, hd⟩ := hw ⟨_, ⟨b, hb⟩, rfl⟩
  have hc' : c • w.1 = lead κ l a := congrArg Subtype.val hc
  have hd' : d • w.1 = lead κ l b := congrArg Subtype.val hd
  have d0 : d ≠ 0 := by rintro rfl; exact e0 (by rw [← hd', zero_smul])
  exact ⟨c / d, by rw [← hc', ← hd', smul_smul, div_mul_cancel₀ _ d0]⟩

lemma lead_smul {l k : ℕ} {a : PG F R} (ha : a ∈ Vs x v κ T (l + 1)) {f : F[X]} (hf : f.natDegree ≤ k) :
    lead κ (k + l) (f • a) = f.coeff k • lead κ l a := by
  refine Prod.ext (coeff_mul_add_eq_of_natDegree_le hf (natDegree_le_iff_coeff_eq_zero.2 ha.1))
    (funext fun i => ?_)
  show (f * a.2 i).coeff (κ + (k + l)) = _
  rw [add_left_comm]
  exact coeff_mul_add_eq_of_natDegree_le hf (natDegree_le_iff_coeff_eq_zero.2 (ha.2.1 i))

lemma dl_one (hT : Tr x T) {l : ℕ} (hc : κ + (l + 1) ≤ T.card) (h : ¬ Rk2 (Lv x v κ T N (l + 1))) :
    dl x v κ T N (l + 1) ≤ dl x v κ T N l + 1 := by
  have e := dl_lead (v := v) (N := N) hT hc
  suffices finrank F (LinearMap.range (lead κ l ∘ₗ (Lv x v κ T N (l + 1)).subtype)) ≤ 1 by omega
  by_cases z : ∃ b ∈ Lv x v κ T N (l + 1), lead κ l b ≠ 0
  swap
  · push Not at z
    exact finrank_le_one 0 fun ⟨_, a, e⟩ => ⟨0, Subtype.ext (by simpa using (z _ a.2).symm.trans e)⟩
  obtain ⟨b, hb, b0⟩ := z
  refine finrank_le_one ⟨_, ⟨b, hb⟩, rfl⟩ ?_
  rintro ⟨_, ⟨a, ha⟩, rfl⟩
  have cr : cross a b = 0 := by_contra fun e => h ⟨a, ha, b, hb, e⟩
  have e1 : b.1 • a = a.1 • b := Prod.ext (mul_comm _ _) (funext fun i => by
    have : a.2 i * b.1 - b.2 i * a.1 = 0 := congrFun cr i
    show b.1 * a.2 i = a.1 * b.2 i
    linear_combination this)
  have e2 := congrArg (lead κ (max a.1.natDegree b.1.natDegree + l)) e1
  rw [lead_smul ha.1 (le_max_right _ _), lead_smul hb.1 (le_max_left _ _)] at e2
  have p0 : b.1 ≠ 0 := fun e => b0 (by rw [Vs_det hT hc hb.1 e, map_zero])
  have c0 : b.1.coeff (max a.1.natDegree b.1.natDegree) ≠ 0 := fun e => by
    rw [e, zero_smul, eq_comm, smul_eq_zero] at e2
    have e3 := e2.resolve_right b0
    rcases le_or_gt a.1.natDegree b.1.natDegree with c | c
    · rw [max_eq_right c] at e; exact p0 (leadingCoeff_eq_zero.1 e)
    · rw [max_eq_left c.le] at e3
      rw [leadingCoeff_eq_zero.1 e3] at c; simp at c
  refine ⟨(b.1.coeff (max a.1.natDegree b.1.natDegree))⁻¹ * a.1.coeff (max a.1.natDegree b.1.natDegree),
    Subtype.ext ?_⟩
  show _ • lead κ l b = lead κ l a
  rw [mul_smul, ← e2, inv_smul_smul₀ c0]

lemma dl_rank1 (hT : Tr x T) {i : ℕ} (h0 : Lv x v κ T N i = ⊥) : ∀ {j : ℕ}, κ + j ≤ T.card →
    ¬ Rk2 (Lv x v κ T N j) → dl x v κ T N j ≤ j - i := by
  intro j
  induction j with
  | zero => exact fun hc _ => (dl_le hT hc).trans (Nat.zero_le _)
  | succ j ih =>
    intro hc h
    by_cases e : j + 1 ≤ i
    · rw [dl, le_bot_iff.1 (h0 ▸ Lv_mono e le_rfl : Lv x v κ T N (j + 1) ≤ ⊥)]; simp
    have := ih (by omega) fun r => h (r.mono (Lv_mono j.le_succ le_rfl))
    have := dl_one hT hc h
    omega

lemma dl_twos (hT : Tr x T) {l : ℕ} (h : Rk2 (Lv x v κ T N (l + 1))) : ∀ k, κ + (l + k) ≤ T.card →
    dl x v κ T N l + 2 * k ≤ dl x v κ T N (l + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    have := dl_two hT (l := l + k) e (h.mono (Lv_mono (by omega) le_rfl))
    have := ih (by omega)
    rw [← add_assoc]; omega

/-- heights: i1 + 1 = least nonzero level, i2 + 1 = least level of rank 2 -/
lemma heights (hT : Tr x T) {m : ℕ} (hc : κ + m ≤ T.card) (h : Rk2 (Lv x v κ T N m)) :
    ∃ i1 i2, i1 ≤ i2 ∧ i2 < m ∧ Lv x v κ T N i1 = ⊥ ∧ Lv x v κ T N (i1 + 1) ≠ ⊥ ∧
      ¬ Rk2 (Lv x v κ T N i2) ∧ Rk2 (Lv x v κ T N (i2 + 1)) := by
  classical
  have z : Lv x v κ T N 0 = ⊥ := Lv_zero hT (by omega)
  have e1 : ∃ j, Lv x v κ T N j ≠ ⊥ := ⟨m, h.ne_bot⟩
  have e2 : ∃ j, Rk2 (Lv x v κ T N j) := ⟨m, h⟩
  have a1 := Nat.find_spec e1
  have a2 := Nat.find_spec e2
  have b1 : Nat.find e1 ≤ Nat.find e2 := Nat.find_min' e1 a2.ne_bot
  have b2 : Nat.find e2 ≤ m := Nat.find_min' e2 h
  have b3 : Nat.find e1 ≠ 0 := fun e => a1 (e ▸ z)
  refine ⟨Nat.find e1 - 1, Nat.find e2 - 1, by omega, by omega, not_not.1 (Nat.find_min e1 (by omega)),
    by rwa [Nat.sub_add_cancel (by omega)], Nat.find_min e2 (by omega),
    by rwa [Nat.sub_add_cancel (by omega)]⟩

/-- for N' ≤ N, the top levels j..m of the submodule add no more to dl than those of N -/
lemma dl_sub (hT : Tr x T) {m j : ℕ} (hc : κ + m ≤ T.card) (hj : j ≤ m) (hN : N' ≤ N) :
    dl x v κ T N' m + dl x v κ T N j ≤ dl x v κ T N m + dl x v κ T N' j := by
  have := Lv_fin (v := v) (N := N) hT hc
  have := Lv_fin (v := v) (N := N') hT hc
  have := Lv_fin (v := v) (N := N) (κ := κ) hT (j := j) (by omega)
  have := Lv_fin (v := v) (N := N') (κ := κ) hT (j := j) (by omega)
  unfold dl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact add_le_add (Submodule.finrank_mono (sup_le (Lv_mono le_rfl hN) (Lv_mono hj le_rfl)))
    (Submodule.finrank_mono fun _ a => ⟨a.2.1, a.1.2⟩)
end SampledLists
