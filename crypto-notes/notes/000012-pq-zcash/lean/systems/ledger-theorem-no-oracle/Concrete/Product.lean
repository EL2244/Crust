import Extraction.ReedSolomonPlus
/-! An instance of the Reed–Solomon IOP with every error proved: two rows with values a and b at x, and the relation
a b = u, a = v for the instance (u, v). It gives an instance of (CK+). -/
open Finset BigOperators Classical Polynomial
set_option exponentiation.threshold 512
namespace TapeTheorems.Concrete
variable {F : Type} [Field F] [Fintype F] (ℓ k t : ℕ) [NeZero ℓ] [NeZero t] (z : ℕ → F) (inj : Set.InjOn z (range ℓ)) (x : F)

def Fit (z : ℕ → F) (k : ℕ) (A : Finset ℕ) (v : ℕ → F) : Prop := ∃ g : F[X], g.degree < k ∧ ∀ p ∈ A, g.eval (z p) = v p
theorem fit_two {z : ℕ → F} {k B} {u v : ℕ → F} {r r' : F} (ne : r ≠ r') (h : Fit z k B fun p => r * v p + u p)
    (h' : Fit z k B fun p => r' * v p + u p) : Fit z k B v ∧ Fit z k B u := by
  obtain ⟨g, d, e⟩ := h
  obtain ⟨g', d', e'⟩ := h'
  have ne' := sub_ne_zero.mpr ne
  have dv : (C (r - r')⁻¹ * (g - g')).degree < k := by
    rw [← smul_eq_C_mul]; exact (degree_smul_le _ _).trans_lt ((degree_sub_le _ _).trans_lt (max_lt d d'))
  have ev : ∀ p ∈ B, (C (r - r')⁻¹ * (g - g')).eval (z p) = v p := fun p hp => by
    simp only [eval_mul, eval_C, eval_sub, e p hp, e' p hp]; field_simp; ring
  refine ⟨⟨_, dv, ev⟩, g - r • (C (r - r')⁻¹ * (g - g')), (degree_sub_le _ _).trans_lt
    (max_lt d ((degree_smul_le _ _).trans_lt dv)), fun p hp => ?_⟩
  rw [eval_sub, eval_smul, ev p hp, e p hp, smul_eq_mul]; ring
include inj in
theorem misfit {A : Finset ℕ} (hA : A ⊆ range ℓ) (big : k ≤ #A) {v : ℕ → F} (h : ¬ Fit z k A v) :
    ∃ B ⊆ A, #B = k + 1 ∧ ¬ Fit z k B v := by
  obtain ⟨B, hB, rfl⟩ := exists_subset_card_eq big
  have i := inj.mono (coe_subset.mpr (hB.trans hA))
  have : ∃ p ∈ A, (Lagrange.interpolate B z v).eval (z p) ≠ v p := by
    by_contra hn; push Not at hn; exact h ⟨_, Lagrange.degree_interpolate_lt _ i, hn⟩
  obtain ⟨p, hp, ne⟩ := this
  refine ⟨insert p B, insert_subset hp hB, card_insert_of_notMem fun m => ne (Lagrange.eval_interpolate_at_node _ i m), ?_⟩
  rintro ⟨g, d, e⟩
  exact ne (Lagrange.eq_interpolate_of_eval_eq _ i d (fun q hq => e q (mem_insert_of_mem hq)) ▸ e p (mem_insert_self _ _))

/-- Rows of degree below k + 1, a* = k' = 2k + 1, and t uniform positions. -/
noncomputable def product : RS F Bool ((F × F) × Unit) (F × (Fin t → Fin ℓ)) where
  ℓ := ℓ
  z := z
  z_inj := inj
  k := k + 1
  k' := 2 * k + 1
  a := 2 * k + 1
  hk := by omega
  ha := le_rfl
  law _ := (Law.uniform F).prod (Law.pi fun _ => Law.uniform (Fin ℓ))
  coef ρ j := if j then ρ.1 else 1
  Ψ _ ρ _ col := col true * col false + ρ.1 * col true
  test X ρ m := m.eval x = X.1.1 + ρ.1 * X.1.2
  pos ρ := univ.image fun i => (ρ.2 i).val
  pos_ne ρ := univ_nonempty.image _
  pos_sub ρ := image_subset_iff.mpr fun i _ => mem_range.mpr (ρ.2 i).2
  keep G := G
  keep_spec _ := ⟨Subset.rfl, id⟩
  Enc X P := (P true).eval x * (P false).eval x = X.1.1 ∧ (P true).eval x = X.1.2
  comp _ ρ P := P true * P false + ρ.1 • P true
  comp_spec _ ρ P d := ⟨by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ((degree_smul_le _ _).trans_lt (RS.deg_lt (d true) (by omega))))
    have n : ∀ j, (P j).natDegree ≤ k := fun j => natDegree_le_iff_degree_le.mpr (Order.le_of_lt_succ (by exact_mod_cast d j))
    exact degree_le_natDegree.trans_lt (by exact_mod_cast natDegree_mul_le.trans_lt (by have := n true; have := n false; omega)),
    fun _ _ => by simp⟩
  ε i := if i = 0 then ℓ.choose (k + 2) / Fintype.card F else if i = 1 then 1 / Fintype.card F else (2 * k / ℓ) ^ t
  ε0 i := by split_ifs <;> positivity
  mca f := by
    let Bad := fun (B : Finset ℕ) (r : F) => Fit z (k + 1) B (fun p => r * f p true + f p false) ∧ ∃ j, ¬ Fit z (k + 1) B (f · j)
    refine (Law.P_mono _ (B := fun ρ => ∃ B ∈ (range ℓ).powersetCard (k + 2), Bad B ρ.1) ?_).trans
      ((Law.P_exists _ _ _).trans ((sum_le_sum (g := fun _ => 1 / (Fintype.card F : ℝ)) fun B _ => ?_).trans (by simp [div_eq_mul_inv])))
    · rintro ρ ⟨A, hA, big, ⟨g, d, e⟩, j, hj⟩
      obtain ⟨B, hB, c, hB'⟩ := misfit ℓ (k + 1) z inj hA (by omega) hj
      exact ⟨B, mem_powersetCard.mpr ⟨hB.trans hA, c⟩, ⟨g, d, fun p hp => by simpa using e p (hB hp)⟩, j, hB'⟩
    · refine (Law.E_prod _ _ _).trans_le ((Law.E_congr _ fun r => Law.E_const _ (ind (Bad B r))).trans_le ?_)
      by_cases ex : ∃ r, Bad B r
      · obtain ⟨r, hr⟩ := ex
        refine (Law.P_mono _ fun r' hr' => ?_).trans (Law.P_uniform_eq r).le
        by_contra ne
        obtain ⟨j, hj⟩ := hr.2
        cases j; exacts [hj (fit_two ne hr'.1 hr.1).2, hj (fit_two ne hr'.1 hr.1).1]
      · exact ((Law.P_mono _ fun r hr => ex ⟨r, hr⟩).trans (Law.P_false _).le).trans (by positivity)
  test_err X P _ n := by
    generalize ha : (P true).eval x = a at n
    generalize hb : (P false).eval x = b at n
    refine (Law.P_mono _ (B := fun ρ => ρ.1 = (X.1.1 - a * b) / (a - X.1.2)) fun ρ h => ?_).trans
      ((Law.E_prod _ _ _).trans_le ((Law.E_congr _ fun r => Law.E_const _ (ind (r = _))).trans_le (Law.P_uniform_eq _).le))
    simp only [eval_add, eval_mul, eval_smul, smul_eq_mul, ha, hb] at h
    have ne : a - X.1.2 ≠ 0 := fun e => n ⟨by rw [sub_eq_zero.mp e] at h ⊢; exact add_right_cancel h, sub_eq_zero.mp e⟩
    rw [eq_div_iff ne]; linear_combination h
  cov A _ small := by
    have one : ∑ p : Fin ℓ, (Law.uniform (Fin ℓ)).w p * ind (p.val ∈ A) ≤ 2 * k / ℓ := by
      simp only [Law.uniform, ← mul_sum, sum_ind, Fintype.card_fin, one_div_mul_eq_div, ← sum_div]
      gcongr
      have : #{p : Fin ℓ | p.val ∈ A} ≤ #A := card_le_card_of_injOn Fin.val (fun p hp => by simpa using hp) Fin.val_injective.injOn
      exact_mod_cast this.trans (Nat.le_of_lt_succ small)
    refine (Law.E_prod _ _ _).trans_le (Law.E_le _ fun r => le_trans (le_of_eq ?_) ((prod_le_prod₀ (s := univ)
      (fun (_ : Fin t) _ => sum_nonneg fun p _ => mul_nonneg (Law.nonneg _ _) (ind_nonneg _)) fun _ _ => one).trans (by simp [div_pow])))
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun v _ => ?_
    rw [prod_mul_distrib]
    refine congrArg _ ?_
    by_cases h : ∀ i, (v i).val ∈ A
    · simp [ind, h, image_subset_iff]
    · refine (ind_neg fun s => h fun i => s (mem_image_of_mem _ (mem_univ i))).trans ?_
      push Not at h
      exact (prod_eq_zero (mem_univ h.choose) (ind_neg h.choose_spec)).symm

/-- A system with this one type. Only the IOP matters here. -/
noncomputable def productSys : Sys where
  Ty := Unit
  Stmt := F × F
  Port := Unit
  Msg := F[X]
  Sym := Bool → F
  Chal := F × (Fin t → Fin ℓ)
  Wit := Bool → F[X]
  Nonce := Unit
  Salt := Unit
  Str := (Unit × (Bool → F)) ⊕ (Unit × Unit)
  Hash := Unit
  Dig := Unit
  Link := Unit
  inhSym := ⟨0⟩
  iop _ := (product ℓ k t z inj x).iop
  h _ := ()
  leaf := .inl
  leaf_inj := Sum.inl_injective
  node := .inr
  node_inj := Sum.inr_injective
  depth _ := 0
  D _ _ _ := ()
  b _ _ := 0
  K _ _ := 1
  lab _ := none
noncomputable def productPlus : Plus (productSys ℓ k t z inj x) where
  a _ := 2 * k + 1
  Δ _ := k + 1
  Γ _ := k / 2
  a_pos _ := Nat.succ_pos _
  hΓ _ := by omega
  two _ := Nat.two_pos
  cov _ A h := (Law.P_mono _ fun ρ s => subset_inter s ((product ℓ k t z inj x).pos_sub ρ)).trans
    ((product ℓ k t z inj x).cov _ inter_subset_right ((card_le_card inter_subset_left).trans_lt h))
  Dec _ _ _ := (product ℓ k t z inj x).decPlus
  CK _ X f c h1 h2 h3 cols h4 h5 h6 := (product ℓ k t z inj x).ck_plus X f c h1 h2 h3 cols h4 h5 (le_trans
    (add_le_add le_rfl (List.countP_mono_left fun _ _ h => @decide_eq_true _ (_) (@of_decide_eq_true _ (_) h)))
    (h6.trans (List.countP_mono_left fun _ _ h => @decide_eq_true _ (_) (@of_decide_eq_true _ (_) h))))

abbrev F512 := GaloisField 2 512
noncomputable instance : Fintype F512 := Fintype.ofFinite _
theorem card512 : Fintype.card F512 = 2 ^ 512 := Fintype.card_eq_nat_card.trans (GaloisField.card 2 512 (by norm_num))
/-- An enumeration of the field. -/
noncomputable def point (p : ℕ) : F512 := if h : p < Fintype.card F512 then (Fintype.equivFin _).symm ⟨p, h⟩ else 0
theorem point_inj : Set.InjOn point (range (2 ^ 16 + 1)) := fun p hp q hq e => by
  have lt : 2 ^ 16 + 1 ≤ Fintype.card F512 := le_trans (by norm_num) card512.ge
  simp only [point, dif_pos ((mem_range.mp hp).trans_le lt), dif_pos ((mem_range.mp hq).trans_le lt)] at e
  exact congrArg Fin.val ((Fintype.equivFin _).symm.injective e)
theorem point_inj' : Set.InjOn point (range (2 ^ 16)) := point_inj.mono (coe_subset.mpr (range_subset_range.mpr (Nat.le_succ _)))
/-- The columns are at the first 2^16 points, and the target is read at the next one. -/
noncomputable def rs512 := product (2 ^ 16) 16 16 point point_inj' (point (2 ^ 16))
noncomputable def sys512 := productSys (2 ^ 16) 16 16 point point_inj' (point (2 ^ 16))
noncomputable def plus512 : Plus sys512 := productPlus (2 ^ 16) 16 16 point point_inj' (point (2 ^ 16))

/-- The Reed–Solomon IOP rs512 works over the field of 2^512 elements, with 2^16 columns, rows of degree below 17 and
at most 16 positions. Its three errors are at most 2^-176. The instance (1, 0) has no witness, and honest rows are
always accepted. plus512 is (CK+) for this IOP, with the decoder decPlus. -/
theorem product_instance : Fintype.card F512 = 2 ^ 512 ∧ Set.InjOn point (range (2 ^ 16 + 1)) ∧
    (rs512.ℓ = 2 ^ 16 ∧ rs512.k = 17 ∧ rs512.k' = 33 ∧ rs512.a = 33 ∧ ∀ ρ, #(rs512.pos ρ) ≤ 16) ∧
    (∀ i, rs512.iop.ε i ≤ 1 / 2 ^ 176) ∧
    (∀ u v P, rs512.iop.R ((u, v), ()) P ↔ (P true).eval (point (2 ^ 16)) * (P false).eval (point (2 ^ 16)) = u ∧
      (P true).eval (point (2 ^ 16)) = v) ∧
    (∀ P, ¬ rs512.iop.R ((1, 0), ()) P) ∧
    (∀ X P ρ₁ ρ₂ ρ₃, (∀ j, (P j).degree < 17) → rs512.iop.R X P →
      rs512.iop.V X [(ρ₂, P true * P false + ρ₂.1 • P true), (ρ₁, ρ₁.1 • P true + P false)] ρ₃
        fun p j => (P j).eval (point p)) ∧
    sys512.iop () = rs512.iop ∧ plus512.Δ () = 17 ∧ plus512.a () = 33 ∧ ∀ X c, plus512.Dec () X c = rs512.decPlus := by
  refine ⟨card512, point_inj, ⟨rfl, rfl, rfl, rfl, fun ρ => card_image_le.trans (by simp)⟩, fun i => ?_, fun _ _ _ => Iff.rfl,
    fun P h => ?_, fun X P ρ₁ ρ₂ ρ₃ d h => ⟨?_, (rs512.comp_spec X ρ₂ P d).1, ?_, fun p _ => ⟨?_, ?_⟩⟩, rfl, rfl, rfl,
    fun _ _ => rfl⟩
  · change (if i = 0 then _ else _ : ℝ) ≤ _
    split_ifs
    · rw [card512]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a : ((2 ^ 16).choose (16 + 2) : ℝ) ≤ ((2 ^ 16) ^ 18 : ℕ) := Nat.cast_le.mpr (Nat.choose_le_pow _ _)
      exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (by norm_num)
    · rw [card512]; norm_num
    · norm_num
  · have := h.1; rw [show eval _ (P true) = 0 from h.2, zero_mul] at this; exact zero_ne_one this
  · exact (degree_add_le _ _).trans_lt (max_lt ((degree_smul_le _ _).trans_lt (d true)) (d false))
  · change eval _ _ = X.1.1 + ρ₂.1 * X.1.2
    rw [← h.1, ← h.2]; simp
  · change eval (point p) _ = ∑ j, (if j = true then ρ₁.1 else 1) * eval (point p) (P j)
    simp
  · change eval (point p) _ = eval (point p) (P true) * eval (point p) (P false) + ρ₂.1 * eval (point p) (P true)
    simp
end TapeTheorems.Concrete
