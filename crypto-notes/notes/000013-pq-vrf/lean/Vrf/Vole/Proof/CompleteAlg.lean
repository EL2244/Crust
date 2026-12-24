import Vrf.Vole.Proof.Val
/-! # The algebra of an honest run

The verifier's tags are the prover's intercepts plus Δ times the slopes, and on such tags the recomputed β and A(0) are the
prover's. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Polynomial Gadget Shape

theorem add_self2 {M : Type} [AddCommGroup M] [Module F2 M] (x : M) : x + x = 0 := by
  rw [← two_smul F2 x, show (2 : F2) = 0 from rfl, zero_smul]
theorem F2_cases (a : F2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ## Polynomials along a line -/
section Line
variable {K ι : Type} [Field K] [Fintype K] {d : ℕ} {φ : (ι → K) → K}
theorem eval_along (h : LineDeg d φ) (w v : ι → K) (t : K) : φ (w + t • v) = ∑ k ∈ range (d + 1), along φ w v k * t ^ k := by
  obtain ⟨p, hp, e⟩ := h w v
  set q := Lagrange.interpolate univ id fun t => φ (w + t • v) with hq
  have deg : q.natDegree < d + 1 := by
    have lt : q.degree < (univ : Finset K).card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    by_cases c : d < (univ : Finset K).card
    · have : p = q := Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
        (degree_le_natDegree.trans_lt (by exact_mod_cast hp.trans_lt c)) fun t _ => (e t).symm
      rw [← this]; omega
    · have := natDegree_le_iff_degree_le.2 lt.le
      omega
  have := Lagrange.eval_interpolate_at_node (fun t => φ (w + t • v)) (Set.injOn_id _) (mem_univ t)
  rw [← this, id, eval_eq_sum_range' deg]; rfl
theorem along_zero (h : LineDeg d φ) (w v : ι → K) : along φ w v 0 = φ w := by
  have := eval_along h w v 0
  rw [zero_smul, add_zero, sum_range_succ'] at this
  simp [this]
@[simp] theorem along_nothing (w v : ι → K) (k) : along (0 : (ι → K) → K) w v k = 0 := by simp [along]
@[simp] theorem along_still (w : ι → K) (k) : along φ w 0 (k + 1) = 0 := by
  rw [along, ← Lagrange.eq_interpolate_of_eval_eq (f := C (φ w)) _ (Set.injOn_id _)
    (degree_C_le.trans_lt (by exact_mod_cast Fintype.card_pos)) fun t _ => by simp, coeff_C_succ]
@[simp] theorem homog_nothing (q : ι → K) (Δ) : homog d (0 : (ι → K) → K) q Δ = 0 := by simp [homog]
theorem homog_ne (q : ι → K) {Δ : K} (h0 : Δ ≠ 0) : homog d φ q Δ = Δ ^ d * φ (Δ⁻¹ • q) := if_neg h0
@[simp] theorem homog_of_ne (q : ι → K) {Δ : K} (h0 : Δ ≠ 0) : homog d φ q Δ = Δ ^ d * φ (Δ⁻¹ • q) := if_neg h0
/-- In a field with more than 2d elements, the top coefficient along a line follows from its direction. -/
theorem along_top (h : LineDeg d φ) (hK : 2 * d < Fintype.card K) (u v : ι → K) : along φ u v d = along φ 0 v d := by
  have ex (j) : ∃ p : K[X], p.natDegree ≤ d ∧ ∀ s, along φ (s • u) v j = p.eval s := by
    choose p hp e using fun t : K => h (t • v) u
    refine ⟨∑ t, C ((Lagrange.basis univ id t).coeff j) * p t,
      natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans (hp k), fun s => ?_⟩
    simp [along, Lagrange.interpolate_apply, finsetSum_coeff, eval_finsetSum, ← e, add_comm, mul_comm]
  choose P hP eP using ex
  have zero {p : K[X]} (n : p.natDegree ≤ 2 * d) (e : ∀ a, p.eval a = 0) : p = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p univ (fun a _ => e a) (n.trans_lt hK)
  have key (i) (hi : 0 < i) : (P d).coeff i = 0 := by
    by_cases big : d < i
    · exact coeff_eq_zero_of_natDegree_lt ((hP d).trans_lt big)
    have : (∑ j ∈ range (d + 1), monomial (d + i - j) ((P j).coeff (d + i - j)) : K[X]) = 0 := by
      refine zero (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by omega)) fun a => ?_
      obtain ⟨p, hp, e⟩ := h 0 (a • u + v)
      have : (∑ j ∈ range (d + 1), (P j).comp (C a * X) * X ^ j) - p = 0 := by
        refine zero ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) (by omega))) fun t => ?_
        · have := mem_range.1 hj
          have b : (C a * X : K[X]).natDegree ≤ 1 := by compute_degree
          have c : ((P j).comp (C a * X)).natDegree ≤ d := natDegree_comp_le.trans (by nlinarith [hP j])
          exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
        · rw [eval_sub, ← e, zero_add, smul_add, smul_smul, eval_along h, sub_eq_zero, eval_finsetSum]
          exact sum_congr rfl fun j _ => by rw [eP, eval_mul, eval_pow, eval_X, eval_comp, eval_mul, eval_C, eval_X, mul_comm a]
      have c := congrArg (coeff · (d + i)) (sub_eq_zero.1 this)
      simp only [finsetSum_coeff, coeff_eq_zero_of_natDegree_lt (show p.natDegree < d + i by omega)] at c
      rw [eval_finsetSum, ← c]
      refine sum_congr rfl fun j hj => ?_
      rw [coeff_mul_X_pow', if_pos (by have := mem_range.1 hj; omega), comp_C_mul_X_coeff, eval_monomial]
    have c := congrArg (coeff · i) this
    simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at c
    rw [sum_eq_single d (fun j hj n => if_neg (by have := mem_range.1 hj; omega)) (by simp), if_pos (by omega)] at c
    simpa using c
  have c : P d = C ((P d).coeff 0) := eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.2 key)
  rw [← one_smul K u, ← zero_smul K u, eP, eP, c, eval_C, eval_C]
/-- At the tags v + Δu, the homogeneous form is the polynomial with the coefficients along the line, reversed. -/
theorem homog_along' (h : LineDeg d φ) (u v : ι → K) {Δ : K} (h0 : Δ ≠ 0 ∨ 2 * d < Fintype.card K) :
    homog d φ (v + Δ • u) Δ = ∑ k ∈ range (d + 1), along φ u v (d - k) * Δ ^ k := by
  by_cases z : Δ = 0
  · subst z
    simp [homog, sum_range_succ', along_top h (h0.resolve_left (not_not.2 rfl)) u v]
  replace h0 := z
  rw [homog_ne _ h0, smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, add_comm, eval_along h, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have : k ≤ d := by simpa [Nat.lt_succ_iff] using hk
  rw [Nat.add_sub_cancel, inv_pow, pow_sub₀ _ h0 this]
  field_simp
theorem homog_along (h : LineDeg d φ) (u v : ι → K) {Δ : K} (h0 : Δ ≠ 0) :
    homog d φ (v + Δ • u) Δ = ∑ k ∈ range (d + 1), along φ u v (d - k) * Δ ^ k := homog_along' h u v (.inl h0)
omit [Fintype K] in
theorem lineDeg_sum {κ : Type} [Fintype κ] {ψ : κ → (ι → K) → K} (h : ∀ k, LineDeg d (ψ k)) (χ : κ → K) :
    LineDeg d fun x => ∑ k, χ k * ψ k x := fun w v => by
  choose p hp e using fun k => h k w v
  refine ⟨∑ k, C (χ k) * p k, natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans (hp k), fun t => ?_⟩
  simp [eval_finsetSum, e]
end Line

variable {S : Shape} (R : Rel S.K S.Wit S.Pad)
theorem beta_honest' {s m} (hR : ∀ k, LineDeg 2 (R.quad s m k)) (M : R.Mat) (u v : S.Tags) (hu : ∀ k, R.quad s m k u.1 = 0)
    {Δ : S.K} (h0 : Δ ≠ 0 ∨ 2 * 2 < Fintype.card S.K) :
    R.beta s m M (R.lines M u fun k => along (R.quad s m k) u.1 v.1 1) (v + Δ • u) Δ =
      R.lines M v fun k => along (R.quad s m k) u.1 v.1 2 := by
  funext r
  have e : ∀ k, Sum.elim (v + Δ • u).1 (Sum.elim (fun m => (v + Δ • u).2 (.inl m)) fun k => homog 2 (R.quad s m k) (v + Δ • u).1 Δ) k =
      Sum.elim v.1 (Sum.elim (fun m => v.2 (.inl m)) fun k => along (R.quad s m k) u.1 v.1 2) k +
      Δ * Sum.elim u.1 (Sum.elim (fun m => u.2 (.inl m)) fun k => along (R.quad s m k) u.1 v.1 1) k := by
    rintro (k | k | k)
    · rfl
    · rfl
    · show homog 2 _ (v.1 + Δ • u.1) Δ = _
      rw [homog_along' (hR k) _ _ h0]
      simp [sum_range_succ, along_zero (hR k), hu, mul_comm]
  simp only [Rel.beta, Rel.lines, e]
  simp only [mul_add, sum_add_distrib, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, sum_mul]
  have := add_self2 (∑ k, M r k * Sum.elim u.1 (Sum.elim (fun m => u.2 (.inl m)) fun k => along (R.quad s m k) u.1 v.1 1) k * Δ)
  have := add_self2 (u.2 (.inr r) * Δ)
  simp only [mul_comm Δ, ← mul_assoc]
  linear_combination ‹_ + _ = (0 : S.K)› + ‹(∑ k, _) + _ = (0 : S.K)›
theorem beta_honest {s m} (hR : ∀ k, LineDeg 2 (R.quad s m k)) (M : R.Mat) (u v : S.Tags) (hu : ∀ k, R.quad s m k u.1 = 0)
    {Δ : S.K} (h0 : Δ ≠ 0) :
    R.beta s m M (R.lines M u fun k => along (R.quad s m k) u.1 v.1 1) (v + Δ • u) Δ =
      R.lines M v fun k => along (R.quad s m k) u.1 v.1 2 := beta_honest' R hR M u v hu (.inl h0)
theorem const_honest' {φ : (S.Wit ⊕ S.Pad → S.K) → S.K} (h : LineDeg (S.dm + 1) φ) (u v : S.Tags) (hu : φ u.1 = 0)
    {Δ : S.K} (h0 : Δ ≠ 0 ∨ 2 * (S.dm + 1) < Fintype.card S.K) :
    Rel.const φ (fun k => Rel.coeffA φ u v (k + 1)) (v + Δ • u) Δ = Rel.coeffA φ u v 0 := by
  have all : ∑ k ∈ range (S.dm + 1), Rel.coeffA φ u v k * Δ ^ k =
      homog (S.dm + 1) φ (v + Δ • u).1 Δ + ∑ k : Fin S.dm, Δ ^ k.val * (v + Δ • u).2 (.inl k) := by
    show _ = homog _ φ (v.1 + Δ • u.1) Δ + _
    rw [homog_along' h _ _ h0, sum_range_succ _ (S.dm + 1), Nat.sub_self, along_zero h, hu, zero_mul, add_zero]
    simp only [Rel.coeffA, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
    rw [sum_comm, sum_comm (s := range _), ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have := k.2
    rw [sum_ite_eq, sum_ite_eq, if_pos (mem_range.2 (by omega)), if_pos (mem_range.2 (by omega))]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [Rel.const, sum_add_distrib, ← add_assoc, ← all, sum_range_succ', sum_range]
  linear_combination add_self2 (∑ k : Fin S.dm, Rel.coeffA φ u v (k + 1) * Δ ^ (k.val + 1))
theorem const_honest {φ : (S.Wit ⊕ S.Pad → S.K) → S.K} (h : LineDeg (S.dm + 1) φ) (u v : S.Tags) (hu : φ u.1 = 0)
    {Δ : S.K} (h0 : Δ ≠ 0) : Rel.const φ (fun k => Rel.coeffA φ u v (k + 1)) (v + Δ • u) Δ = Rel.coeffA φ u v 0 :=
  const_honest' h u v hu (.inl h0)
/-- The checks are polynomials in Δ at this challenge: it is not zero, or the field is large. -/
def Shape.Wide (S : Shape) (c : S.Chal) : Prop := S.lift c ≠ 0 ∨ 2 * max 2 (S.dm + 1) < Fintype.card S.K
theorem Shape.Wide.two {c : S.Chal} (h : S.Wide c) : S.lift c ≠ 0 ∨ 2 * 2 < Fintype.card S.K := h.imp_right fun _ => by omega
theorem Shape.Wide.high {c : S.Chal} (h : S.Wide c) : S.lift c ≠ 0 ∨ 2 * (S.dm + 1) < Fintype.card S.K := h.imp_right fun _ => by omega
theorem Shape.Wide.of_ne (inj : Function.Injective S.lift) {c : S.Chal} (h : c ≠ 0) : S.Wide c :=
  .inl fun z => h (inj (z.trans (map_zero _).symm))

/-! ## Rows and tags -/
theorem spot_zero (p : S.Pos) : spot (0 : S.Chal) p = 0 := by simp [spot, join]
theorem spot_of_lead (c : S.Chal) (p : {p : S.Pos // S.lead p.1}) : spot c p.1 = c p := by simp [spot, join, p.2]
theorem rows_eq (s : S.Leaves S.Seed) (t : S.Tapes) (c : S.Chal) (p : S.Pos) :
    rows s t c p = rows s t 0 p + spot c p • ∑ j, share s t p.1 j := by
  simp only [rows, spot_zero]
  rcases F2_cases (spot c p) with e | e <;> rw [e]
  · simp
  · rw [one_smul, ← sum_filter_add_sum_filter_not univ (fun j : Idx (S.n p.1) => j p.2 ≠ 0), ← add_assoc, add_self2, zero_add]
    refine sum_congr (filter_congr fun j _ => ?_) fun _ _ => rfl
    generalize j p.2 = a; revert a; decide
theorem rows_congr {s s' : S.Leaves S.Seed} {t t' : S.Tapes} {c : S.Chal}
    (h : ∀ i j, j ≠ part c i → s i j = s' i j ∧ t i j = t' i j) : rows s t c = rows s' t' c := by
  funext p
  refine sum_congr rfl fun j hj => ?_
  have := h p.1 j fun e => (mem_filter.1 hj).2 (by rw [e]; rfl)
  rw [share, share, this.1, this.2]

section Honest
variable (s : S.Leaves S.Seed) (t : S.Tapes) (w : Bits S.Wit) (spare : S.Mask → Bits S.Spare)
/-- The prover's masks and corrections. -/
def masks (m : S.Mask) : S.K := mask (fun p => (∑ j, share s t p.1.1 j).2 m p.1.2) (spare m)
def fixes : S.Fix := (fun i k => w (.inr k) + (∑ j, share s t i j).1 (.inr k),
  fun m p => S.res (masks s t spare m) p + (∑ j, share s t p.1.1 j).2 m p.1.2)
def slopes : S.Tags := (up w fun a => masks s t spare (.inr a), fun m => masks s t spare (.inl m))
variable {s w} (hs : ∀ i, S.lead i → ∑ j, S.head (s i j) = w ∘ .inl) (c : S.Chal)
include hs
theorem corrected_wit (p : {p : S.Pos // S.lead p.1}) :
    (corrected (rows s t c) (fixes s t w spare) c p.1).1 = (rows s t 0 p.1).1 + c p • w := by
  rw [corrected, dif_pos p.2, rows_eq, spot_of_lead, Prod.fst_add, Prod.smul_fst, add_assoc, ← smul_add]
  refine congrArg (fun x => _ + c p • x) (funext fun k => ?_)
  rcases k with k | k
  · have := congrFun (hs _ p.2) k
    simp only [Finset.sum_apply] at this
    simpa [Prod.fst_sum, share, Finset.sum_apply] using this
  · simp only [fixes, Pi.add_apply, Sum.elim_inr]
    rw [add_left_comm, add_self2, add_zero]
omit hs in
theorem corrected_mask (p : S.Pos) (m : S.Mask) : (corrected (rows s t c) (fixes s t w spare) c p).2 m = (rows s t 0 p).2 m +
    spot c p • cutAt (join (fun p => (∑ j, share s t p.1.1 j).2 m p.1.2) (S.res (masks s t spare m))) p.1 := by
  funext k
  rw [corrected]
  split
  · next h => simp [rows_eq s t c, cutAt, join, h]
  · next h =>
    simp only [rows_eq s t c, cutAt, join, h, fixes, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, dite_false, smul_add]
    rw [add_assoc, add_left_comm (_ • _), add_self2, add_zero]
theorem label_honest (e : S.E) :
    label (corrected (rows s t c) (fixes s t w spare) c) e = label (rows s t 0) e + form e c • S.cut w := by
  simp only [label, corrected_wit t spare hs, smul_add, sum_add_distrib, map_add, smul_smul, ← sum_smul, map_smul, form]
/-- The verifier's tags, when its shares of the products are the prover's plus f(u) g(Δ). -/
theorem tags_honest (hS : S.Exact) (z : S.E → Bits S.Mask) :
    tags (corrected (rows s t c) (fixes s t w spare) c) (fun e m => z e m + S.f e (masks s t spare m) * form e c) =
      tags (rows s t 0) z + S.lift c • slopes s t w spare := by
  have y : ∀ m, ∑ p, S.treeWeight p ((corrected (rows s t c) (fixes s t w spare) c p).2 m) +
      ∑ e, (z e m + S.f e (masks s t spare m) * form e c) • S.weight e =
      ∑ p, S.treeWeight p ((rows s t 0 p).2 m) + ∑ e, z e m • S.weight e + S.lift c * masks s t spare m := fun m => by
    simp only [corrected_mask, map_add, map_smul, sum_add_distrib, add_smul]
    rw [mul_comm, masks, ← hS.mul]; abel
  refine Prod.ext (funext fun k => ?_) (funext fun m => y _)
  rcases k with k | a
  · show S.lift _ = S.lift _ + S.lift c * algebraMap F2 S.K (w k)
    rw [mul_comm, ← Algebra.smul_def, ← map_smul, ← map_add]
    congr 1
    funext p
    simp [corrected_wit t spare hs, mul_comm]
  · exact y _
end Honest
end Vrf.Vole
