import Authority.AuthorityProofs.TableTest
import Authority.AuthorityProofs.ApprovalInterface
import Join.ApprovalRow
/-! The approval as an inner argument; knowledge. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs LoggedLedger.ApprovalProof
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.ApprovalWords
open _root_.ByteValidator.Core
attribute [local irreducible] tab ByteValidator.sum wts parts des lagv gX gB gC Qv Zy vts xts lk vk Y41 Y1 ZE
def Op (hm : Str) (c : ℕ → F) : Prop := ∃ k z : Str, k.length = 32 ∧ z.length = 32 ∧ ∀ i < 7, c i = ckw (lk hm k (vk z)) i
theorem s8_onto {x : F} (h : x ∈ Sub 8) : ∃ b : Byte, x = s8 b := by
  let f : Byte → Sub 8 := fun b => ⟨s8 b, span_mem ze8_mem _⟩
  have i : Function.Injective f := fun _ _ e => s8_inj (congrArg Subtype.val e)
  obtain ⟨b, e⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨i, (Fintype.card_le_of_injective f i).antisymm (card_Sub_le (by decide))⟩).2 ⟨x, h⟩
  exact ⟨b, (congrArg Subtype.val e).symm⟩
variable {T : ApTab} {hm : Str} (ts : T.test hm) (c : ℕ → F) {t : V} (ht : ∀ g : ℕ, t[g]! ∈ Sub 16)
def cl (T : ApTab) (c : ℕ → F) (t : V) (i : ℕ) : F :=
  c i + ∑ q ∈ range T.cl.size, if T.cl[q]! = i then mu T q * ∑ k ∈ range 16, ZE[8 * k]! * hi (xts T t)[2112 + 16 * q + k]! else 0
include ts ht
theorem op_of (g : ∀ u < 2112, (gX T t)[u]! * (gB t)[u]! = (gC T t)[u]!) (z : ∀ i < 7, cl T c t i = 0) : Op hm c := by
  have hb : ∀ i : ℕ, hi (vts t)[i]! = ((vts t).map hi)[i]! := fun i => (get_map0 hi (hi_low (zero_mem _)) _ _).symm
  choose v hv using fun i : ℕ => s8_onto (hi_mem (vts_mem ht i))
  have G : ∀ u < 2112, linv ((vts t).map hi)[u]! = (lift ((vts t).map hi) T.forms[u]!)⁻¹ := fun u l => by
    have e := g u l
    rw [gX, gB, gC, tab_get _ (by omega), tab_get _ (by omega), tab_get _ (by omega), if_pos l, if_pos l, if_pos l] at e
    rw [← hb, ← hi_lift hb, ← xts_get]
    have mx := hi_mem (xts_mem T ht u)
    have my := linv_mem (hi_mem (vts_mem ht u))
    generalize hi (xts T t)[u]! = x, linv _ = y at e mx my
    simp only [frob_eq, mul_add, mul_left_comm x] at e
    have a := hi_two (mul_mem mx (pow_mem my (2 ^ 7))) (mul_mem mx (pow_mem my (2 ^ 1)))
    have b := hi_two (pow_mem mx (2 ^ 7)) my
    rw [e, b.1, b.2] at a
    by_cases hx : x = 0
    · rw [a.1, hx, zero_mul, inv_zero]
    have hy : y ≠ 0 := fun h => hx (pow_eq_zero_iff (by decide) |>.1 (a.2.trans (by rw [h, zero_pow (by decide), mul_zero])))
    exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hy (by linear_combination -a.1))
  refine ⟨_, _, by simp [keyAt], by simp [keyAt], (holds_iff ts (v := v) (fun i _ => (hb i).symm.trans (hv i)) (by
    rw [← hb, vts, tab_get _ (by decide), if_neg (by decide), hi_Y1]) G c).1 ⟨G, fun i l => (add0.1 (z i l)).trans ?_⟩⟩
  simp only [sum_eq, xts_get, hi_lift hb]
/-- Without an opening the test on true parts is a nonzero polynomial. -/
theorem gap (no : ¬ Op hm c) : ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ 4294 ∧ ∀ x, P.eval x = dot (lagv x) (gX T t) 2144 * dot (lagv x) (gB t) 2144 +
    (dot (lagv x) (gC T t) 2144 + Zy (sb x 5) * Qv t x) + ∑ i ∈ range 7, rho x i * cl T c t i := by
  have d : ∀ a x, dot (lagv x) a 2144 = ∑ u ∈ range 2144, Lg wt 2144 u x * a[u]! := fun a x => by
    rw [dot_eq]; exact sum_congr rfl fun u m => by rw [lagv_get _ (mem_range.1 m)]
  have p : ∀ a, PD 2143 fun x => dot (lagv x) a 2144 := fun a => by
    simp only [d]; exact PD.sum _ fun u m => (pd_lg (by decide) (mem_range.1 m) PD.id').mulc _
  obtain ⟨L, l1, l2⟩ := (((p (gX T t)).mul (p (gB t))).mono (by decide : _ ≤ 4287)).add (((p (gC T t)).mono (by decide)).add (pd_Z.mul (pd_Q t)))
  let Z : F[X] := ∏ b ∈ range 67, ((sP 5).map (algebraMap F2 F) + C (wt b))
  have m5 := (sP_monic 5).1.map (algebraMap F2 F)
  have d5 : ((sP 5).map (algebraMap F2 F)).natDegree = 32 := ((sP_monic 5).1.natDegree_map _).trans (sP_monic 5).2
  have m : ∀ b ∈ range 67, ((sP 5).map (algebraMap F2 F) + C (wt b)).Monic := fun b _ =>
    m5.add_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by rw [d5]; decide)))
  have z : (Z ^ 2).natDegree = 4288 := by rw [natDegree_pow, natDegree_prod_of_monic _ _ m]; simp only [natDegree_add_C, d5]; rfl
  let S : F[X] := ∑ i ∈ range 7, monomial i (cl T c t i)
  refine ⟨L + Z ^ 2 * S, fun e => no ?_, (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans ?_)), fun x => ?_⟩
  · have s0 : S = 0 := by_contra fun s => by
      rw [eq_neg_of_add_eq_zero_left e, natDegree_neg, ((monic_prod_of_monic _ _ m).pow 2).natDegree_mul' s, z] at l1; omega
    rw [s0, mul_zero, add_zero] at e
    refine op_of ts c ht (fun u l => ?_) fun i l => by simpa [S, coeff_monomial, l] using congrArg (coeff · i) s0
    have k : ∀ a, dot (lagv (wt u)) a 2144 = a[u]! := fun a => by
      rw [d, sum_congr rfl fun j m => by rw [lg_at (by decide) (mem_range.1 m) (by omega), ite_mul, one_mul, zero_mul], sum_ite_eq', if_pos (mem_range.2 (by omega))]
    have := l2 (wt u)
    simp only [e, eval_zero, k] at this
    rw [wt_sb (by omega), (Zy_at (by omega)).2 (by omega), zero_mul, add_zero] at this
    exact add0.1 this.symm
  · have : S.natDegree ≤ 6 := natDegree_sum_le_of_forall_le _ _ fun i m => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 m))
    omega
  · simp only [eval_add, l2, eval_mul, eval_pow, Z, S, eval_prod, eval_finsetSum, eval_monomial, eval_C, eval_map_algebraMap, ← sb_eq, ← Zy_eq, rho, pow_eq, mul_sum]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
omit ts ht
def adj1 (x : F) (s : ℕ) : F := let t := trB x; x + sy (((phiInv (t + t.frob 16)).lo.toNat ^^^ (s + 1)) % 8) * Y41
def rV (r : Fin 4 → F) : V := tab 4 fun s => adj1 (r (Fin.ofNat 4 s)) s
def tV (t : Fin 135 → Fin 32 → B16) : V := tab 4320 fun g => t (Fin.ofNat _ (g / 32)) (Fin.ofNat _ g)
def unit (p : ℕ) : V := tab 38 fun i => if i = p / 34 ∨ i = 4 + p % 34 then 1 else 0
theorem des_at (th : V) {p} (h : p < 136) : (des th)[p]! = th[4 + p % 34]! * ps (jq (p % 34)) th[p / 34]! := by
  rw [← des_get th (by omega) (by omega), Nat.div_add_mod]
section
variable (ok : Ok T) {r : V} (e : r.size = 4)
include ok e
theorem parts_lin (t : V) {p} (h : p < 136) : (parts T t r)[p]! = ∑ g ∈ range 4320, (wts T r (unit p)).1[g]! * t[g]! + (wts T r (unit p)).2 := by
  rw [← adj ok _ t e, sum_eq_single_of_mem p (mem_range.2 h) fun i m n => ?_, des_at _ h, unit, tab_get _ (by omega), tab_get _ (by omega), if_pos (.inr rfl),
    if_pos (.inl rfl), map_one, mul_one, one_mul, add_comm (wts _ _ _).2, CharTwo.add_cancel_right]
  have := mem_range.1 m
  rw [des_at _ this, unit, tab_get _ (by omega), tab_get _ (by omega)]
  split
  · rw [if_neg (by omega), map_zero, mul_zero, zero_mul]
  · rw [zero_mul, zero_mul]
theorem wts_lin (th : V) : (wts T r th).2 = ∑ p : Fin 136, (des th)[p.1]! * (wts T r (unit p)).2 ∧
    ∀ g < 4320, (wts T r th).1[g]! = ∑ p : Fin 136, (des th)[p.1]! * (wts T r (unit p)).1[g]! := by
  have k := fun t => adj ok th t e
  simp only [sum_range (n := 136), fun t (p : Fin 136) => parts_lin ok e t p.2, mul_add, sum_add_distrib] at k
  have a := k #[]
  simp only [get_ge (a := #[]) (Nat.zero_le _), mul_zero, sum_const_zero, zero_add] at a
  refine ⟨add0.1 a, fun g l => ?_⟩
  have u : ∀ w : V, ∑ i ∈ range 4320, w[i]! * (tab 4320 fun i => if i = g then (1 : F) else 0)[i]! = w[g]! := fun w => by
    rw [sum_congr rfl fun i m => by rw [tab_get _ (mem_range.1 m), mul_ite, mul_one, mul_zero], sum_ite_eq', if_pos (mem_range.2 l)]
  have b := k (tab 4320 fun i => if i = g then 1 else 0)
  simp only [u] at b
  rw [← b, add_left_comm, a, add_zero]
end
def Test (c : ℕ → F) (r p : V) : Prop := ∀ s < 4, up p s 0 2 * up p s 2 16 = up p s 18 16 + ∑ i ∈ range 7, rho r[s]! i * c i
def inner (T : ApTab) (hm : Str) (c : ℕ → F) : LoggedLedger.ApprovalProof.Inner B16 F (Fin 135) (Fin 32) (Fin 136) (Fin 4 → F) where
  a r _ p i ω := (wts T (rV r) (unit p)).1[32 * i.1 + ω.1]!
  test r y := Test c (rV r) (tab 136 fun p => y (Fin.ofNat _ p) + (wts T (rV r) (unit p)).2)
  Wit _ := Op hm c
theorem ofNat_val {n} [NeZero n] (i : Fin n) {j} (h : j % n = i) : Fin.ofNat n j = i := Fin.ext h
include ts in
theorem sound : (inner T hm c).Sound rowP.epsR := fun t no => by
  have ok := (test_ok ts).1
  have ht : ∀ g : ℕ, (tV t)[g]! ∈ Sub 16 := tab_mem fun _ _ => Subtype.prop _
  obtain ⟨P, p0, pd, pe⟩ := gap ts c ht no
  refine (Pr_mono (F := fun r : Fin 4 → F => ∀ s, P.eval (adj1 (r s) s) = 0) fun r h s => ?_).trans ?_
  · obtain ⟨y, tr, te⟩ := h
    have e : (rV r).size = 4 := tab_size _ _
    have q : (tab 136 fun p => y (Fin.ofNat _ p) + (wts T (rV r) (unit p)).2) = parts T (tV t) (rV r) := Array.ext (by rw [parts, tab_size, tab_size]) fun p a _ => by
      have l : p < 136 := by simpa using a
      rw [← getElem!_pos, ← getElem!_pos, tab_get _ l, parts_lin ok e _ l, tr, sum_blk 32 _ 135, sum_range]
      refine congrArg (· + _) (sum_congr rfl fun i _ => (sum_congr rfl fun ω _ => ?_).trans (sum_range _).symm)
      rw [tV, tab_get _ (by omega), ofNat_val i (by omega), ofNat_val ω (by omega), mul_comm, inner]
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt l]; rfl
    have v := vals T ht e s.2
    have := (congrArg (Test c (rV r)) q).mp te s s.2
    rw [v.1, v.2.1, v.2.2, rV, tab_get _ s.2, ofNat_val s (by omega)] at this
    rw [pe, this]
    simp only [cl, mul_add, sum_add_distrib, mul_sum (s := range T.cl.size), mul_ite, mul_zero]
    rw [sum_comm (s := range 7), sum_congr (s₁ := range T.cl.size) rfl (f := fun q => ∑ i ∈ range 7, _) fun q m => by
      rw [sum_ite_eq, if_pos (mem_range.2 (ok.2.2 q (mem_range.1 m)))]]
    exact add0.2 (by rw [add_right_comm _ _ (_ + _), add_right_comm _ _ (_ + _), CharTwo.add_self_eq_zero, zero_add, add_comm])
  have := Pr_pi (A := fun _ : Fin 4 => F) fun s x => P.eval (adj1 x s) = 0
  refine le_trans (le_of_eq (by convert this)) ((prod_le_prod₀ (g := fun _ => ((8 * 4294 : ℕ) : ℝ) / Fintype.card F) (fun _ _ => Pr_nonneg _) fun s _ => ?_).trans ?_)
  · refine Pr_le_of_card (le_trans (card_le_card (t := (range 8 ×ˢ P.roots.toFinset).image fun z => z.2 + sy z.1 * Y41) fun x h => ?_) (card_image_le.trans ?_))
    · exact mem_image.2 ⟨(_, adj1 x s), mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by decide)), Multiset.mem_toFinset.2 ((mem_roots p0).2 ((@mem_filter _ _ (_) _ _).1 h).2)⟩,
        CharTwo.add_cancel_right _ _⟩
    · rw [card_product, card_range]
      exact Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans pd))
  · rw [prod_const, F.card]
    exact pow_le_pow_left₀ (by positivity) (by norm_num [rowP, rowF]) 4
def dl (θ : Fin 51 → F) (p : Fin 136) : F := (des (.ofFn θ))[p.1]!
theorem evades_of {L I A B P : Type} [Field L] [Fintype L] [Fintype I] [Fintype A] [Fintype B] [Fintype P] {i : Fintype (I → L)} {j : Fintype ((A → L) × (B → L))}
    {σ : A ⊕ B → I} (h : Function.Injective σ) {D : _ → P → L} {ε ε'} (k : @Evades _ _ _ _ _ j D ε) (l : ε ≤ ε') :
    Evades (fun θ : I → L => D (fun a => θ (σ (.inl a)), fun b => θ (σ (.inr b)))) ε' := fun err ne z => by
  have a := Pr_inj h fun x : A ⊕ B → L => ∑ p, D (Equiv.sumArrowEquivProdArrow _ _ _ x) p * err p = z
  have b := PolyMultLevels.Pr_equiv (Equiv.sumArrowEquivProdArrow A B L) fun o => ∑ p, D o p * err p = z
  exact ((Pr_inst _ _ _).trans (a.trans ((Pr_inst _ _ _).trans b))).trans_le ((k err ne z).trans l)
noncomputable def pe (q : Fin 34) : F ≃+* F := .ofBijective (ps (jq q)) (Finite.injective_iff_bijective.1 (ps _).injective)
theorem pe_eq (q x) : pe q x = ps (jq q) x := RingEquiv.ofBijective_apply _ _ _
theorem evades : Evades dl mA := by
  let e : Fin 136 ≃ Fin 34 × Fin 4 := (finProdFinEquiv (m := 4) (n := 34)).symm.trans (.prodComm _ _)
  let σ : Fin 4 ⊕ Fin 34 → Fin 51 := Sum.elim (⟨·, by omega⟩) (⟨4 + ·, by omega⟩)
  have i : Function.Injective σ := by rintro (a | a) (b | b) h <;> simp [σ, Fin.ext_iff] at h ⊢ <;> omega
  refine (congrArg (Evades · mA) (funext₂ fun θ p => ?_)).mpr (evades_of i (evades_struct e pe) (by rw [F.card]; norm_num [mA]))
  rw [dl, des_at _ p.2, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn, Array.getElem_ofFn, dstruct, pe_eq]
  exact congrArg₂ _ (congrArg θ rfl) (congrArg₂ (fun a b => ps (jq a) (θ b)) rfl rfl)
def ew : Rw (Fin 135) (Fin 8) ≃ Fin 151 := ⟨Sum.elim (⟨·, by omega⟩) fun z => ⟨143 - 8 * z.1 + z.2, by omega⟩, fun i => if i.1 < 135 then .inl (Fin.ofNat _ i)
  else .inr (if i.1 < 143 then 1 else 0, Fin.ofNat _ (i + 1)), by unfold Function.LeftInverse; decide +kernel,
  by unfold Function.RightInverse Function.LeftInverse; decide +kernel⟩
def xk (ω : Fin 32) : B16 := wtB ω
theorem xk_inj : Function.Injective xk := fun a b e => Fin.ext (wt_inj (by omega) (by omega) (congrArg Subtype.val e))
def pa : Fin 64 × Fin 16 ↪ B16 := ⟨fun z => wtB (16 * z.1 + z.2 + 32), fun a b e => by
  have := wt_inj (by omega) (by omega) (congrArg Subtype.val e)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))⟩
abbrev Γ := hankel (B := B16) (.refl (Fin 26)) ew
include ts in
theorem knows : LoggedLedger.ApprovalProof.Knows (inner T hm c) kaB xk (Xr B16 32) Γ 68 pa (Draw.spec (N := 2 ^ 32) (l := 37) Draw.shift (by norm_num)
    (Fin.modNat : Fin (4096 * 16) → Fin 16) 0) dl 101 fun _ => mA :=
  LoggedLedger.ApprovalProof.knows _ _ _ _ _ _ _ _ _ xk_inj (((Xp_monic _).1.natDegree_map _).trans (Xp_monic _).2).le (by simp) (by convert hankel_univ _ _) rowP.epsR_nn (by norm_num [mA])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, card16]; exact rowP_errs.1.1.le.trans (by norm_num [mA])) (sound ts c) evades (cov_rowP pa)
end ByteValidator.ApprovalWords
#print axioms ByteValidator.ApprovalWords.knows
