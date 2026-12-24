import LayoutProtocol.ParityCheckBridge
/-! The naming step. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
open DualParityCount (dual I Z P Tr)
section
variable {B W R : Type} [Field B] [Fintype B] [Fintype W] [CommRing R] [Algebra B R] [Finite R]
  {t : R} {ψ : W → R} {η : R} {U : B → W → B} {d : ℕ} {m : B[X]} {R' : W → B[X]} {S : Finset B}

lemma same_smul {a b : Vec B W} (f : B[X]) (h : Same a b) : Same a (f • b) := fun i => by
  simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; linear_combination f * h i
lemma same_cancel {a b : Vec B W} {f : B[X]} (hf : f ≠ 0) (h : Same a (f • b)) : Same a b := fun i => by
  have := h i
  simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hf (by linear_combination this)

lemma name {a : Vec B W} (h0 : a.1 ≠ 0) (h : dl t ψ η a = 0) : ∃ φ : Vec B W, φ.1.Monic ∧ dl t ψ η φ = 0 ∧
    (∀ b, Same a b → dl t ψ η b = 0 → ∃ f : B[X], b = f • φ) ∧
    ∀ x u, Free t x → Fitted φ x u → φ.1.eval x ≠ 0 := by
  let p : ℕ → Prop := fun n => ∃ φ : Vec B W, φ.1.Monic ∧ Same a φ ∧ dl t ψ η φ = 0 ∧ φ.1.natDegree = n
  have nrm : ∀ b : Vec B W, b.1 ≠ 0 → Same a b → dl t ψ η b = 0 → p b.1.natDegree := fun b b0 b1 b2 =>
    ⟨C b.1.leadingCoeff⁻¹ • b, by
      simpa [mul_comm] using monic_mul_leadingCoeff_inv b0, same_smul _ b1, by rw [dl_smul, b2, mul_zero],
      by simpa [mul_comm] using natDegree_mul_leadingCoeff_inv b.1 b0⟩
  have ex : ∃ n, p n := ⟨_, nrm a h0 (fun _ => rfl) h⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := Nat.find_spec ex
  have mult : ∀ b, Same a b → dl t ψ η b = 0 → ∃ f : B[X], b = f • φ := fun b b1 b2 => by
    refine ⟨b.1 /ₘ φ.1, sub_eq_zero.1 ?_⟩
    set r := b - (b.1 /ₘ φ.1) • φ
    have r1 : r.1 = b.1 %ₘ φ.1 := by
      simp only [r, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      linear_combination (-1) * modByMonic_add_div b.1 φ.1
    have r2 : Same a r := fun i => by
      simp only [r, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
      linear_combination b1 i - same_smul (b.1 /ₘ φ.1) h2 i
    have r0 : r.1 = 0 := by
      by_contra hr
      have := Nat.find_min' ex (nrm r hr r2 (by rw [dl_sub, dl_smul, b2, h3]; simp))
      rw [r1] at hr this
      have := natDegree_lt_natDegree hr (degree_modByMonic_lt b.1 h1)
      omega
    exact Prod.ext r0 (funext fun i => (mul_eq_zero.1 (by simpa [r0] using r2 i)).resolve_left h0)
  refine ⟨φ, h1, h3, mult, fun x u hx hu e => ?_⟩
  have e' : φ = (X - C x) • (φ.1 /ₘ (X - C x), fun i => φ.2 i /ₘ (X - C x)) :=
    Prod.ext (mul_divByMonic_eq_iff_isRoot.2 e).symm (funext fun i =>
      (mul_divByMonic_eq_iff_isRoot.2 (show eval _ _ = 0 by rw [← hu i, e, zero_mul])).symm)
  obtain ⟨f, hf⟩ := mult _ (same_cancel (X_sub_C_ne_zero x) (e' ▸ h2)) (by
    have h5 := h3
    rw [e', dl_smul] at h5
    exact (IsUnit.mul_right_eq_zero (by simpa using hx.neg)).1 h5)
  rw [hf] at e'
  have e1 : φ.1 = (X - C x) * (f * φ.1) := congrArg Prod.fst e'
  have : (X - C x) * f = 1 := mul_right_cancel₀ h1.ne_zero (by linear_combination -e1)
  simpa using congrArg (eval x) this

/-- the parity checks whose fraction is that of a -/
def On (U : B → W → B) (m : B[X]) (a : Vec B W) : Submodule B (B → B) where
  carrier := {l | Same a (fr U m univ l)}
  zero_mem' := fun i => by simp [fr, P_apply]
  add_mem' := fun {x y} hx hy i => by
    have h1 := hx i
    have h2 := hy i
    simp only [fr, P_apply, Pi.add_apply, add_mul, map_add, sum_add_distrib] at h1 h2 ⊢
    linear_combination h1 + h2
  smul_mem' := fun c x hx i => by
    have h1 := hx i
    simp only [fr, P_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum] at h1 ⊢
    linear_combination C c * h1

lemma mem_On {a : Vec B W} {l : B → B} (hl : l ∈ dual id d S) : l ∈ On U m a ↔ Same a (fr U m S l) := by
  show Same a _ ↔ _
  rw [fr_sub (subset_univ S) hl]
  exact ⟨same_cancel DualParityCount.Z_monic.ne_zero, same_smul _⟩

lemma cross_dot {a b : Vec B W} (ha : dl t ψ η a = 0) (hb : dl t ψ η b = 0) :
    dot t ψ (fun i => a.1 * b.2 i - b.1 * a.2 i) = 0 := by
  have e : dot t ψ (fun i => a.1 * b.2 i - b.1 * a.2 i) =
      aeval t a.1 * dot t ψ b.2 - aeval t b.1 * dot t ψ a.2 := by
    simp only [dot, map_sub, map_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, sub_eq_zero.1 ha, sub_eq_zero.1 hb]; ring
end

lemma wmarkov {Ω τ : Type} [Fintype Ω] (J : Finset τ) (w : τ → ℝ) (hw : ∀ j, 0 ≤ w j) (ev : τ → Ω → Prop)
    {c p : ℝ} (hc : 0 < c) (h : ∀ j ∈ J, Pr (ev j) ≤ p) :
    Pr (fun o => c ≤ ∑ j ∈ J with ev j o, w j) ≤ p * (∑ j ∈ J, w j) / c := by
  rw [le_div_iff₀ hc, mul_sum]
  refine le_trans ?_ (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h j hj) (hw j))
  simp only [Pr_eq_sum, div_mul_eq_mul_div, ← sum_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  split_ifs with e
  · exact e
  · exact sum_nonneg fun j _ => hw j

lemma lightest {τ : Type} (It : Finset τ) (hI : It.Nonempty) (w : τ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (r : τ → τ → Prop) [DecidableRel r] {e : ℝ} (he : 0 < e) (h : ∑ a ∈ It, ∑ b ∈ It with r a b, w a * w b < e ^ 2) :
    ∃ a ∈ It, ∑ b ∈ It with r a b, w b ≤ e := by
  obtain ⟨a, ha, hm⟩ := exists_min_image It (fun a => ∑ b ∈ It with r a b, w b) hI
  refine ⟨a, ha, (lt_of_pow_lt_pow_left₀ 2 he.le (lt_of_le_of_lt ?_ h)).le⟩
  have h0 : 0 ≤ ∑ b ∈ It with r a b, w b := sum_nonneg fun j _ => hw j
  rw [sq]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ It)
    fun j _ _ => hw j) h0).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hm b hb) (hw b)

variable {B W Θ : Type} [Field B] [Fintype B] [Fintype W] [Fintype Θ]
abbrev Tri (B Θ : Type) := Θ × ℕ × Finset B × (B → B)
noncomputable def tris (Θ : Type) [Fintype Θ] (Dom : Finset B) (d mm : ℕ) : Finset (Tri B Θ) :=
  {τ ∈ univ ×ˢ range (mm + 1) ×ˢ univ ×ˢ univ |
    τ.2.2.1 ∈ powersetCard (d + (τ.2.1 + 1)) Dom ∧ τ.2.2.2 ∈ dual id d τ.2.2.1 ∧ τ.2.2.2 ≠ 0}
noncomputable def wt (B Θ : Type) [Fintype B] [Fintype Θ] (d As ν : ℕ) : ℝ :=
  1 / (Fintype.card B - 1) / (Fintype.card B : ℝ) ^ ν / (As - (ν + 1)).choose d / Fintype.card Θ
lemma wt_nn (d As ν : ℕ) : 0 ≤ wt B Θ d As ν := by
  have := sub_pos.2 (Q_gt (B := B)); unfold wt; positivity

variable {Dom : Finset B} {d mm As : ℕ}
lemma tot_eq (p : Tri B Θ → Prop) [DecidablePred p] : ∑ τ ∈ tris Θ Dom d mm with p τ, wt B Θ d As τ.2.1 =
    ∑ θ, ∑ ν ∈ range (mm + 1), ∑ T ∈ powersetCard (d + (ν + 1)) Dom,
      #{l | (l ∈ dual id d T ∧ l ≠ 0) ∧ p (θ, ν, T, l)} * wt B Θ d As ν := by
  rw [tris, filter_filter, sum_filter, sum_product]
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun ν _ => ?_
  rw [sum_product, ← sum_subset (subset_univ (powersetCard (d + (ν + 1)) Dom)) fun T _ hT => by
    simp only [hT, false_and, if_false, sum_const_zero]]
  refine sum_congr rfl fun T hT => ?_
  simp only [hT, true_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma tot_le : ∑ τ ∈ tris Θ Dom d mm, wt B Θ d As τ.2.1 ≤
    Fintype.card B * (∑ ν ∈ Icc 1 (mm + 1), bb #Dom d As ν) / (Fintype.card B - 1) := by
  have hQ := Q_gt (B := B)
  have hQ1 := sub_pos.2 hQ
  have hb : ∀ ν, 0 ≤ bb #Dom d As ν := fun ν => by unfold bb; positivity
  have := tot_eq (Θ := Θ) (Dom := Dom) (d := d) (mm := mm) (As := As) fun _ => True
  rw [filter_true] at this
  rw [this]
  rcases isEmpty_or_nonempty Θ with h | h
  · have := sum_nonneg (s := Icc 1 (mm + 1)) fun ν _ => hb ν
    simp only [univ_eq_empty, sum_empty]; positivity
  have hΘ : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  rw [sum_const, card_univ, nsmul_eq_mul, mul_sum, mul_sum, sum_div, ← Ico_add_one_right_eq_Icc,
    ← sum_Ico_add' _ 0 (mm + 1) 1, ← range_eq_Ico]
  refine sum_le_sum fun ν _ => ?_
  have : ∀ T ∈ powersetCard (d + (ν + 1)) Dom, (#{l | (l ∈ dual id d T ∧ l ≠ 0) ∧ True} : ℝ) * wt B Θ d As ν ≤
      Fintype.card B ^ (ν + 1) * wt B Θ d As ν := fun T hT => by
    refine mul_le_mul_of_nonneg_right ?_ (wt_nn ..)
    norm_cast
    refine le_trans ?_ (Nat.pow_le_pow_right Fintype.card_pos
      (DualParityCount.dual_rank (tr T) (mem_powersetCard.1 hT).2.le))
    rw [← Module.card_eq_pow_finrank, Fintype.card_subtype]
    exact card_le_card fun l hl => by simp only [mem_filter] at hl ⊢; tauto
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ this) hΘ.le).trans_eq ?_
  rw [card_powersetCard, nsmul_eq_mul, wt, bb]
  field_simp
  ring

lemma few {R : Type} [CommRing R] [Algebra B R] [Finite R] {t : R} {ψ : W → R} {η : R} {U : B → W → B}
    {m : Θ → B[X]} (hm : ∀ θ, (m θ).natDegree ≤ d) (hA : d + mm < As) (R' : Θ → W → B[X])
    (O : Θ → Submodule B (B → B)) :
    Pr (fun c : Θ × (R →ₗ[B] B) => ∃ S ⊆ Dom, #S = As ∧ cost t ψ η U d (m c.1) S ≤ mm ∧
      Passes t ψ η U d (m c.1) (R' c.1) c.2 S ∧ OffK d (wd t ψ η U (m c.1)) (O c.1) S) ≤
    ∑ τ ∈ tris Θ Dom d mm with dl t ψ η (fr U (m τ.1) τ.2.2.1 τ.2.2.2) = 0 ∧ τ.2.2.2 ∉ O τ.1,
      wt B Θ d As τ.2.1 := by
  have hQ := Q_gt (B := B)
  have hQ1 := sub_pos.2 hQ
  rw [Pr_prod, tot_eq, sum_div]
  refine sum_le_sum fun θ _ => ?_
  refine (div_le_div_of_nonneg_right ((Pr_mono ?_).trans (low (w := wd t ψ η U (m θ)) (off := of U (R' θ))
    (Dom.filter (Free t)) (O θ) hA)) (by positivity)).trans ?_
  · rintro π ⟨S, a, b, c, e, f⟩
    obtain ⟨e1, e2⟩ := passes_iff.1 e
    exact ⟨S, fun x hx => mem_filter.2 ⟨a hx, e1 x hx⟩, b, (cost_eq e1 (hm θ) (by omega)).ge.trans c, e2, f⟩
  rw [sum_div]
  refine sum_le_sum fun ν _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := {T ∈ powersetCard (d + (ν + 1))
    (Dom.filter (Free t)) | OffK d (wd t ψ η U (m θ)) (O θ) T})
    ((filter_subset _ _).trans (powersetCard_mono (filter_subset _ _)))
    fun _ _ _ => mul_nonneg (by positivity) (wt_nn ..))
  refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ ((Fintype.card B - 1) * wt B Θ d As ν) fun T hT => ?_)
  · rw [nsmul_eq_mul, wt]; field_simp
  refine mul_le_mul_of_nonneg_right ?_ (wt_nn ..)
  obtain ⟨h1, l, l1, l2, l3⟩ := mem_filter.1 hT
  have hF : ∀ x ∈ T, Free t x := fun x hx => (mem_filter.1 ((mem_powersetCard.1 h1).1 hx)).2
  have l0 : l ≠ 0 := fun e => l3 (e ▸ zero_mem _)
  have : #(univ.erase (0 : B)) ≤ #{l | (l ∈ dual id d T ∧ l ≠ 0) ∧
      dl t ψ η (fr U (m θ) T l) = 0 ∧ l ∉ O θ} :=
    card_le_card_of_injOn (fun c => c • l) (fun c hc => by
      have hc : c ≠ 0 := by simpa using hc
      have := Submodule.smul_mem _ c l1
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨⟨this, smul_ne_zero hc l0⟩, (ker_iff hF this).2 (by rw [map_smul, l2, smul_zero]),
        by rwa [Submodule.smul_mem_iff _ hc]⟩) fun a _ b _ h => smul_left_injective B l0 h
  rw [card_erase_of_mem (mem_univ _), card_univ] at this
  rw [← Nat.cast_pred Fintype.card_pos]
  exact_mod_cast this

lemma tri_deg {k δ : ℕ} {U : B → W → B} {m : Θ → B[X]} (hm : ∀ θ, m θ ≠ 0 ∧ (m θ).natDegree ≤ δ) {τ : Tri B Θ}
    (h : τ ∈ tris Θ Dom (k + δ) mm) : (fr U (m τ.1) τ.2.2.1 τ.2.2.2).1 ≠ 0 ∧
      (fr U (m τ.1) τ.2.2.1 τ.2.2.2).1.natDegree ≤ mm + δ ∧
      ∀ i, ((fr U (m τ.1) τ.2.2.1 τ.2.2.2).2 i).natDegree ≤ k + (mm + δ) := by
  simp only [tris, mem_filter, mem_product, mem_univ, mem_range, mem_powersetCard, true_and, and_true] at h
  obtain ⟨h1, ⟨-, h2⟩, h3, h4⟩ := h
  have := (hm τ.1).2
  refine ⟨?_, ?_, fun i => natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ
    (deg_lt_mono (m := k + (mm + δ) + 1) (P_lt _) (by omega)))⟩
  all_goals rw [← frac_P (by omega) (by omega) h3]
  · exact mul_ne_zero (fun e => h4 (P_inj h3 e)) (hm _).1
  · exact natDegree_mul_le.trans (add_le_add (DualParityCount.P_deg h3 (by omega)) this)

theorem naming_chance {B W Ω Θ : Type} [Field B] [Fintype B] [Fintype W] [Fintype Ω] [Fintype Θ]
    {R : Ω → Type} [∀ o, CommRing (R o)] [∀ o, Algebra B (R o)] [∀ o, Finite (R o)]
    (t : ∀ o, R o) (ψ : ∀ o, W → R o) (Dom : Finset B) (U : B → W → B) {k δ As mm : ℕ} (m : Θ → B[X])
    (hm : ∀ θ, m θ ≠ 0 ∧ (m θ).natDegree ≤ δ) (hA : k + δ + mm < As) {ε' col : ℝ} (hε : 0 < ε')
    (h0 : 0 ≤ col) (hcol : ∀ N : W → B[X], N ≠ 0 → (∀ i, (N i).natDegree ≤ k + 2 * δ + 2 * mm) →
      Pr (fun o => dot (t o) (ψ o) N = 0) ≤ col) :
    Off (epsLong (Fintype.card B) #Dom (k + δ) As mm ε' col) fun o => ∀ η : R o, ∃ φs : Option (Vec B W),
      (∀ φ ∈ φs, Named (t o) (ψ o) η k (mm + δ) φ) ∧ ∀ R' : Θ → W → B[X],
      Pr (fun c : Θ × (R o →ₗ[B] B) => ∃ S ⊆ Dom, #S = As ∧
        cost (t o) (ψ o) η U (k + δ) (m c.1) S ≤ mm ∧ Passes (t o) (ψ o) η U (k + δ) (m c.1) (R' c.1) c.2 S ∧
        ∃ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m c.1) S D ∧
          ∀ φ ∈ φs, ¬ ∃ f : B[X], frac U (m c.1) S D = f • φ) ≤ ε' := by
  let F : Tri B Θ → Vec B W := fun τ => fr U (m τ.1) τ.2.2.1 τ.2.2.2
  let w : Tri B Θ → ℝ := fun τ => wt B Θ (k + δ) As τ.2.1
  have hw : ∀ τ, 0 ≤ w τ := fun τ => wt_nn ..
  set Ts := tris Θ Dom (k + δ) mm
  have hd : ∀ θ, (m θ).natDegree ≤ k + δ := fun θ => (hm θ).2.trans (by omega)
  refine ⟨_, (wmarkov (Ts ×ˢ Ts) (fun j => w j.1 * w j.2) (fun j => mul_nonneg (hw _) (hw _))
    (fun j o => ¬ Same (F j.1) (F j.2) ∧
      dot (t o) (ψ o) (fun i => (F j.1).1 * (F j.2).2 i - (F j.2).1 * (F j.1).2 i) = 0)
    (pow_pos hε 2) (p := col) fun j hj => ?_).trans ?_, fun o ho η => ?_⟩
  · by_cases hs : Same (F j.1) (F j.2)
    · rw [Pr_false fun o h => h.1 hs]; exact h0
    obtain ⟨-, a1, a2⟩ := tri_deg (U := U) hm (mem_product.1 hj).1
    obtain ⟨-, b1, b2⟩ := tri_deg (U := U) hm (mem_product.1 hj).2
    refine (Pr_mono fun o h => h.2).trans (hcol _ (fun e => hs fun i => sub_eq_zero.1 (congrFun e i)) fun i =>
      (natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact natDegree_mul_le.trans ((add_le_add a1 (b2 i)).trans (by omega))
    · exact natDegree_mul_le.trans ((add_le_add b1 (a2 i)).trans (by omega))
  · rw [sum_product' (f := fun a b => w a * w b), ← sum_mul_sum, ← sq, epsLong, ← div_div, div_pow, mul_div_assoc]
    gcongr
    · exact sum_nonneg fun τ _ => hw τ
    · exact tot_le
  set It := Ts.filter fun τ => dl (t o) (ψ o) η (F τ) = 0
  have red : ∀ (O : Θ → Submodule B (B → B)) (φs : Option (Vec B W)),
      ∑ τ ∈ It with τ.2.2.2 ∉ O τ.1, w τ ≤ ε' →
      (∀ θ S l, l ∈ dual id (k + δ) S → l ≠ 0 → dl (t o) (ψ o) η (fr U (m θ) S l) = 0 → l ∈ O θ →
        ∃ φ ∈ φs, ∃ f : B[X], fr U (m θ) S l = f • φ) → ∀ R' : Θ → W → B[X],
      Pr (fun c : Θ × (R o →ₗ[B] B) => ∃ S ⊆ Dom, #S = As ∧
        cost (t o) (ψ o) η U (k + δ) (m c.1) S ≤ mm ∧ Passes (t o) (ψ o) η U (k + δ) (m c.1) (R' c.1) c.2 S ∧
        ∃ D ≠ 0, Ker (t o) (ψ o) η U (k + δ) (m c.1) S D ∧
          ∀ φ ∈ φs, ¬ ∃ f : B[X], frac U (m c.1) S D = f • φ) ≤ ε' := fun O φs h1 h2 R' => by
    rw [filter_filter] at h1
    refine ((Pr_mono ?_).trans (few hd hA R' O)).trans h1
    rintro c ⟨S, a, b, e, f, D, d0, ⟨d1, d2⟩, d3⟩
    obtain ⟨l, hl, rfl⟩ := ex_P (by omega) d1
    rw [del_eq] at d2
    rw [frac_P (hd _) (by omega) hl] at d2 d3
    refine ⟨S, a, b, e, f, l, hl, (ker_iff (passes_iff.1 f).1 hl).1 d2, fun hO => ?_⟩
    obtain ⟨φ, p1, p2⟩ := h2 _ S l hl (fun e => d0 (by rw [e, map_zero])) d2 hO
    exact d3 φ p1 p2
  rcases It.eq_empty_or_nonempty with hI | hI
  · exact ⟨none, by simp, red (fun _ => ⊥) none (by simp [hI, hε.le]) fun _ _ _ _ h _ h' => absurd h' h⟩
  obtain ⟨a, ha, hs⟩ := lightest It hI w hw (fun a b => ¬ Same (F a) (F b)) hε (by
    refine lt_of_le_of_lt ?_ (not_le.1 ho)
    simp only [sum_filter (s := It)]
    rw [← sum_product' (f := fun a b => if ¬ Same (F a) (F b) then w a * w b else 0), ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => mul_nonneg (hw _) (hw _)
    simp only [It, mem_filter, mem_product] at hj ⊢
    exact ⟨⟨hj.1.1.1, hj.1.2.1⟩, hj.2, cross_dot hj.1.1.2 hj.1.2.2⟩)
  obtain ⟨a0, a1, a2⟩ := tri_deg (U := U) hm (mem_filter.1 ha).1
  obtain ⟨φ, p1, p2, p3, p4⟩ := name a0 (mem_filter.1 ha).2
  obtain ⟨f, hf⟩ := p3 _ (fun _ => rfl) (mem_filter.1 ha).2
  have f0 : f ≠ 0 := fun e => a0 (by rw [hf, e]; simp)
  have le : ∀ g : B[X], g.natDegree ≤ (f * g).natDegree := fun g => by
    by_cases h : g = 0
    · simp [h]
    · rw [natDegree_mul f0 h]; omega
  rw [hf] at a1 a2
  refine ⟨some φ, ?_, red (fun θ => On U (m θ) (F a)) _ (le_of_eq_of_le (sum_congr (filter_congr
    fun τ hτ => ?_) fun _ _ => rfl) hs) fun θ S l l1 _ l2 l3 => ⟨φ, rfl, p3 _ ((mem_On l1).1 l3) l2⟩⟩
  · rintro _ ⟨⟩
    exact ⟨p1, (le _).trans a1, fun i => (le _).trans (a2 i), sub_eq_zero.1 p2, p4⟩
  · exact not_congr (mem_On (mem_filter.1 (mem_filter.1 hτ).1).2.2.1)
end ClaimLayer.LayerProofs
