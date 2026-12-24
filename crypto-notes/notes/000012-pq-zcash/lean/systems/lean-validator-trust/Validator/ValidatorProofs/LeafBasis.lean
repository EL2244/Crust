import Validator.ValidatorProofs.LeafWords
/-! Changes of basis, the quotient by X^1024, coordinates at theta. -/
open Finset Polynomial Module ClaimLayer
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
attribute [local irreducible] tab Xt gauss
theorem cb_gt : ∀ m i, m < i → cb m i = false
  | 0, _ + 1, _ => rfl
  | m + 1, i + 1, h => by rw [cb, cb_gt m i (by omega), cb_gt m _ (by omega)]; rfl
theorem sP_cb : ∀ m, sP m = ∑ i ∈ range (m + 1), if cb m i then X ^ 2 ^ i else 0
  | 0 => by simp [sP, cb]
  | m + 1 => by
    have e : (∑ i ∈ range (m + 1), if cb m i then X ^ 2 ^ i else 0 : F2[X]) = ∑ i ∈ range (m + 2), if cb m i then X ^ 2 ^ i else 0 := by
      rw [sum_range_succ _ (m + 1), cb_gt m _ (by omega)]; simp
    rw [sP, sP_cb m, sum_pow_char, e, sum_range_succ' _ (m + 1), sum_range_succ' _ (m + 1), ← add_assoc, ← sum_add_distrib,
      show cb m 0 = true by cases m <;> rfl]
    refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) rfl
    rw [cb, F.ite_xor, pow_succ 2 i, pow_mul]; split <;> simp
theorem lsum_map {α : Type} (l : List α) (f : α → F) : lsum l f = (l.map f).sum := by
  rw [lsum, List.sum_eq_foldl, List.foldl_map]
theorem lsum_EX {m} (h : m < 10) (f : ℕ → F) : lsum EX[m]! f = ∑ i ∈ range (m + 1), if cb m i then f (2 ^ i) else 0 := by
  rw [EX, tab_get _ h, lsum_map, List.map_map]
  generalize cb m = p
  induction m + 1 with
  | zero => rfl
  | succ n i => rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, i, sum_range_succ]; cases e : p n <;> simp [e]
theorem Xr_top {m u} (h : u < 2 ^ m) : Xr F (2 ^ m + u) = ∑ i ∈ range (m + 1), if cb m i then Xr F u * X ^ 2 ^ i else 0 := by
  have := Xp_split 1 h
  rw [mul_one, show Xp 1 = X from Xp_two_pow 0, X_comp, sP_cb] at this
  rw [Xr, this, Polynomial.map_mul, Polynomial.map_sum, mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp
theorem toNov_size : ∀ m c, (toNov m c).size = 2 ^ m
  | 0, _ => rfl
  | m + 1, c => by rw [toNov, Array.size_append, toNov_size, toNov_size]; omega
theorem toNov_get : ∀ m ≤ 10, ∀ (a : V) (φ : F[X] →ₗ[F] F), (∀ n < 2 ^ m, a[n]! = φ (X ^ n)) → ∀ j < 2 ^ m, (toNov m a)[j]! = φ (Xr F j)
  | 0, _, a, φ, h, j, l => by
    obtain rfl : j = 0 := by omega
    exact (h 0 l).trans (by simp [Xr, Xp])
  | m + 1, b, a, φ, h, j, l => by
    rw [toNov, get_append, toNov_size]
    split_ifs with x
    · exact toNov_get m (by omega) a φ (fun n z => h n (by omega)) j x
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 x)
      rw [Nat.add_sub_cancel_left, toNov_get m (by omega) _ (∑ i ∈ range (m + 1), if cb m i then φ ∘ₗ LinearMap.mulRight F (X ^ 2 ^ i) else 0)
        (fun n z => ?_) u (by omega), Xr_top (by omega), map_sum, LinearMap.sum_apply]
      · exact sum_congr rfl fun i _ => by split <;> simp
      · rw [tab_get _ z, lsum_EX b, LinearMap.sum_apply]
        refine sum_congr rfl fun i y => ?_
        have := Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ (mem_range.1 y))
        split
        exacts [(h _ (by omega)).trans (by rw [pow_add]; rfl), rfl]
theorem getD0 (a : V) (k) : a.getD k 0 = a[k]! := (Array.getElem!_eq_getD ..).symm
theorem toMon_get (a : ℕ → F) : ∀ m ≤ 10, ∀ o k, (toMon a m o)[k]! = (nvP (2 ^ m) fun j => a (o + j)).coeff k
  | 0, _, o, k => by cases k <;> simp [toMon, nvP, Xr, Xp, coeff_C]
  | m + 1, b, o, k => by
    rw [toMon, tab_get']
    split_ifs with x
    · simp only [getD0, toMon_get a m (by omega), lsum_EX b]
      rw [nvP, nvP, nvP, pow_succ, mul_two, sum_range_add _ (2 ^ m), coeff_add,
        sum_congr rfl fun u z => congrArg (C (a (o + (2 ^ m + u))) * ·) (Xr_top (mem_range.1 z))]
      simp only [mul_sum]
      rw [sum_comm, finset_sum_coeff (range (m + 1))]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      split
      · simp only [← mul_assoc, ← sum_mul, coeff_mul_X_pow', add_assoc]
      · simp
    · exact (coeff_eq_zero_of_degree_lt ((nov_deg _ _).trans_le (Nat.cast_le.2 (not_lt.1 x)))).symm
theorem coeff_quo (g : F[X]) (N k) : (g /ₘ X ^ N).coeff k = g.coeff (k + N) := by
  conv_rhs => rw [← modByMonic_add_div g (X ^ N)]
  rw [coeff_add, coeff_X_pow_mul, coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt g (monic_X_pow N)).trans_le (by
    rw [degree_X_pow]; exact Nat.cast_le.2 (Nat.le_add_left _ _))), zero_add]
/-- u ↦ hi(u S)(y) -/
noncomputable def hiL (S : F[X]) (N : ℕ) (y : F) : F[X] →ₗ[F] F where
  toFun u := (u * S /ₘ X ^ N).eval y
  map_add' a b := by rw [← eval_add]; congr 1; ext k; simp only [coeff_quo, add_mul, coeff_add]
  map_smul' a b := by rw [← eval_smul]; congr 1; ext k; simp only [coeff_quo, smul_mul_assoc, coeff_smul, RingHom.id_apply]
theorem quo_get {S : F[X]} {N} (d : S.degree < (N + 1 : ℕ)) (e : N = 1023) {sh : V} (h : ∀ k, sh[k]! = S.coeff k) (y) :
    ∀ n ≤ N, (quo y sh n).size = n + 1 ∧ ∀ k ≤ n, (quo y sh n)[k]! = hiL S (N + 1) y (X ^ k)
  | 0, _ => ⟨rfl, fun k l => by
    obtain rfl := Nat.le_zero.1 l
    show 0 = eval _ _
    rw [pow_zero, one_mul, (divByMonic_eq_zero_iff (monic_X_pow _)).2 (d.trans_eq (degree_X_pow _).symm), eval_zero]⟩
  | n + 1, b => by
    obtain ⟨s, g⟩ := quo_get d e h y n (by omega)
    refine ⟨by rw [quo, Array.size_push, s], fun k l => ?_⟩
    rw [quo, Array.push_eq_append, get_append, s]
    split_ifs with x
    · exact g k (by omega)
    · obtain rfl : k = n + 1 := by omega
      have : X ^ (n + 1) * S /ₘ X ^ (N + 1) = X * (X ^ n * S /ₘ X ^ (N + 1)) + C (S.coeff (N - n)) := by
        ext (_ | k)
        · rw [coeff_quo, coeff_add, coeff_X_mul_zero, coeff_C_zero, zero_add, zero_add, show N + 1 = N - n + (n + 1) by omega, coeff_X_pow_mul]
        · rw [coeff_quo, coeff_add, coeff_X_mul, coeff_C_succ, add_zero, coeff_quo, pow_succ', mul_assoc, Nat.add_right_comm, coeff_X_mul]
      show _ = eval _ _
      rw [Nat.sub_self, this, eval_add, eval_mul, eval_X, eval_C, g n le_rfl, h, e]; rfl
theorem lin_tab (f : F →ₗ[F2] F) {g : ℕ → F} (h : ∀ b < 128, g b = f (F.xb b)) (a) : appLin (mkLin (tab 128 g)) a = f a := by
  rw [appLin_eq, ← linL_apply]
  exact LinearMap.congr_fun (xB.ext fun i => by rw [xB_apply, linL_apply, linMap_xb _ i.2, tab_get _ i.2, h _ i.2]) a
theorem XB_get {b} (h : b < 128) : XB[b]! = F.xb b := tab_get _ h
theorem aeval_nv (x : F) (a : F) {im : V} {g : F2[X]} (h : ∀ i < 128, im[i]! = aeval x ((Xp i).comp g)) :
    aeval x ((nvP 128 fun i => b2 (a.bit i)).comp g) = linMap im a := by
  rw [nvP, Polynomial.sum_comp, map_sum, linMap, linN_eq]
  exact sum_congr rfl fun i m => by rw [h _ (mem_range.1 m)]; simp [Xr, Algebra.smul_def]
section
variable {θ : F} (t : (minpoly F2 θ).natDegree = finrank F2 F)
include t
theorem rep_eq {g : F2[X]} (d : g.degree < (128 : ℕ)) : rep F2 θ (aeval θ g) = g := by
  have x : ∃ g' : F2[X], g'.degree < finrank F2 F ∧ aeval θ g' = aeval θ g := ⟨g, rankF ▸ d, rfl⟩
  rw [rep, dif_pos x]
  refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt (minpoly.dvd F2 θ (by rw [map_sub, x.choose_spec.2, sub_self])) ?_)
  rw [degree_eq_natDegree (minpoly.ne_zero_of_finite F2 θ), t]
  exact (degree_sub_le _ _).trans_lt (max_lt x.choose_spec.1 (rankF ▸ d))
theorem min_eq {g : F2[X]} (d : g.degree < (128 : ℕ)) (e : aeval θ g = aeval θ (Xp 128)) : minpoly F2 θ = Xp 128 + g := by
  have l : g.degree < (Xp 128).degree := by rw [degree_eq_natDegree (Xp_monic _).1.ne_zero, (Xp_monic _).2]; exact d
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (.of_finite F2 θ)) ((Xp_monic _).1.add_of_left l)
    (minpoly.dvd F2 θ (by rw [map_add, e, CharTwo.add_self_eq_zero])) ?_).symm
  rw [natDegree_add_eq_left_of_degree_lt l, (Xp_monic _).2, t, rankF]
end
/-- The checked inverse gives coordinates on the X_i(theta). -/
theorem Cn.inv_ok {n : Cn} (h : n.inv) (y) : aeval n.th (nvP 128 fun i => b2 ((linMap (gauss (Xt n.th 1 7)) y).bit i)) = y := by
  have e : linL (Xt n.th 1 7) ∘ₗ linL (gauss (Xt n.th 1 7)) = .id := xB.ext fun i => by
    rw [xB_apply, LinearMap.comp_apply, linL_apply, linL_apply, linMap_xb _ i.2, ← appLin_eq, beq_iff_eq.1 (of_all h i.2), XB_get i.2, LinearMap.id_apply]
  rw [← comp_X (p := nvP _ _), aeval_nv _ _ (im := Xt n.th 1 7) fun i l => by rw [Xt_get _ _ l, one_mul, comp_X], ← linL_apply, ← linL_apply,
    ← LinearMap.comp_apply, e, LinearMap.id_apply]
theorem lift_eval (g : F2[X]) (x : B16) : ((lay.lift g).eval x : B16) = aeval (x : F) (g.comp (sP 2)) := by
  rw [Layout.lift, eval_map_algebraMap]; exact (aeval_algebraMap_apply F x _).symm
theorem Xp4 (i) : Xp (4 * i) = (Xp i).comp (sP 2) := by simpa [show Xp 0 = 1 from rfl] using Xp_split (m := 2) (u := 0) i (by decide)
theorem pows_get (a : V) : ∀ n, (pows a n).size = n + 1 ∧ ∀ e ≤ n, ∀ j < 640, ((pows a n)[e]!)[j]! = a[j]! ^ (e + 1)
  | 0 => ⟨rfl, fun e l j _ => by obtain rfl := Nat.le_zero.1 l; exact (pow_one _).symm⟩
  | n + 1 => by
    obtain ⟨s, g⟩ := pows_get a n
    refine ⟨by rw [pows, Array.size_push, s], fun e l j b => ?_⟩
    rw [pows, Array.push_eq_append, get_append, s]
    split_ifs with x
    · exact g e (by omega) j b
    · obtain rfl : e = n + 1 := by omega
      rw [Nat.sub_self, pow_succ, ← g n le_rfl j b]; exact tab_get _ b
theorem tau_low {a : F} (h : (phiInv a).toNat % 2 ^ 16 = 0) : tau a = 0 := by
  rw [← phiE.apply_symm_apply a, phiE_symm, phiE_apply, tau, Basis.coord_apply, kaB_repr]
  refine Subtype.ext ((span_eq _ _ _).trans (sum_eq_zero fun i m => ?_))
  have := Nat.testBit_mod_two_pow (phiInv a).toNat 16 i
  rw [h, Nat.zero_testBit, decide_eq_true (mem_range.1 m), Bool.true_and] at this
  exact (congrArg (b2 · • _) this.symm).trans (zero_smul _ _)
theorem tau_B (b : B16) : tau b = b := by
  have : kaB 0 = 1 := (kaB_apply 0).trans ((KA_get (by decide)).trans ze_zero)
  rw [show (b : F) = b • kaB 0 by rw [this]; exact (mul_one _).symm, map_smul, tau, Basis.coord_apply, Basis.repr_self]; simp
end ByteValidator
