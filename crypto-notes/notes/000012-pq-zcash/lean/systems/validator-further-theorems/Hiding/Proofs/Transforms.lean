import Hiding.Code.FastForms
import Hiding.Proofs.MaskedView
/-! Transforms; the first message. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 8000
namespace ByteValidator.Mk
open ApprovalWords SealProver Tables
theorem ptab_eq {α : Type} (n) (f : ℕ → α) : ptab n f = tab n f := Array.map_ofFn
attribute [local irreducible] tab ptab WT wt ByteValidator.sum ubs wbs fit SealProver.red psum nvL SealProver.XL
theorem nv_top (n) (a : ℕ → F) {k e} (l : e < 2 ^ n) (b : 2 ^ n * k + e < 2 ^ 16) : (nvP (2 ^ (n + 1)) a).eval (wt (2 ^ n * k + e)) =
    (nvP (2 ^ n) fun i => a i + wt k * a (2 ^ n + i)).eval (wt (2 ^ n * k + e)) := by
  rw [eval_nvP, eval_nvP, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun i m => ?_
  rw [show Xp (2 ^ n + i) = _ from (congrArg (Xp <| · + i) (mul_one _).symm).trans (Xp_split 1 (mem_range.1 m)), show Xp 1 = X by simp [Xp, sP], X_comp, map_mul, ← sb_eq, wt_sb b,
    Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt l]
  ring_nf
theorem halves {n k} (b : 2 ^ (n + 1) * k + 2 ^ (n + 1) ≤ 2 ^ 16) {a l r : ℕ → F} (u : ∀ i < 2 ^ n, l i = a i + WT[2 ^ (n + 1) * k / 2 ^ n]! * a (2 ^ n + i) ∧ r i = l i + a (2 ^ n + i)) :
    (2 ^ (n + 1) * k = 2 ^ n * (2 * k) ∧ 2 ^ (n + 1) * k + 2 ^ n = 2 ^ n * (2 * k + 1)) ∧ ∀ e < 2 ^ (n + 1), (nvP (2 ^ (n + 1)) a).eval (wt (2 ^ (n + 1) * k + e)) =
    if e < 2 ^ n then (nvP (2 ^ n) l).eval (wt (2 ^ n * (2 * k) + e)) else (nvP (2 ^ n) r).eval (wt (2 ^ n * (2 * k + 1) + (e - 2 ^ n))) := by
  have x : 2 ^ (n + 1) * k = 2 ^ n * (2 * k) := by ring
  have y : 2 ^ n * (2 * k) + 2 ^ n = 2 ^ n * (2 * k + 1) := by ring
  have p : 0 < 2 ^ n := by positivity
  rw [x] at b u ⊢
  rw [Nat.mul_div_cancel_left _ p, WT_get (by have := Nat.le_mul_of_pos_left (2 * k) p; omega)] at u
  refine ⟨⟨rfl, y⟩, fun e m => ?_⟩
  split
  · rw [nv_top n a ‹_› (by omega), nv_congr fun i l => (u i l).1]
  · rw [show 2 ^ n * (2 * k) + e = 2 ^ n * (2 * k + 1) + (e - 2 ^ n) by omega, nv_top n a (by omega) (by omega), ← Nat.xor_one_of_even (even_two_mul k), wt_xor, wt_one]
    exact congrArg _ (nv_congr fun i l => by rw [(u i l).2, (u i l).1]; ring)
theorem fft_get : ∀ n k (a : V), 2 ^ n * k + 2 ^ n ≤ 2 ^ 16 → (fft n (2 ^ n * k) a).size = 2 ^ n ∧ ∀ e < 2 ^ n, (fft n (2 ^ n * k) a)[e]! = (nvP (2 ^ n) (a[·]!)).eval (wt (2 ^ n * k + e))
  | 0, _, _, _ => ⟨rfl, fun e l => by simp [Nat.lt_one_iff.1 l, fft, nvP, Xr, Xp]⟩
  | n + 1, k, a, b => by
    have p : 0 < 2 ^ n := by positivity
    unfold fft
    extract_lets h w l
    obtain ⟨⟨x, y⟩, z⟩ := halves b (a := (a[·]!)) (l := (l[·]!)) (r := ((tab h fun i => l[i]! + a[h + i]!)[·]!)) fun i m => ⟨tab_get _ m, tab_get _ m⟩
    have u := fft_get n (2 * k) l (by omega)
    have v := fft_get n (2 * k + 1) (tab h fun i => l[i]! + a[h + i]!) (by omega)
    refine ⟨by rw [Array.size_append, y, x, u.1, v.1]; omega, fun e m => ?_⟩
    rw [z e m, y, x, get_append, u.1]
    exact if_ctx_congr .rfl (u.2 e) fun _ => v.2 _ (by omega)
theorem ifft_get (v : V) : ∀ n k, 2 ^ n * k + 2 ^ n ≤ 2 ^ 16 → ∀ e < 2 ^ n, (nvP (2 ^ n) ((ifft v n (2 ^ n * k))[·]!)).eval (wt (2 ^ n * k + e)) = v[2 ^ n * k + e]!
  | 0, _, _, e, l => by simp [Nat.lt_one_iff.1 l, ifft, nvP, Xr, Xp]
  | n + 1, k, b, e, m => by
    have p : 0 < 2 ^ n := by positivity
    unfold ifft
    extract_lets h w l r u
    obtain ⟨⟨x, y⟩, z⟩ := halves b (a := ((tab h (fun i => l[i]! + w * u[i]!) ++ u)[·]!)) (l := (l[·]!)) (r := (r[·]!)) fun i m => by
      simp only [get_append, tab_size, if_pos (show i < h from m), if_neg (show ¬ 2 ^ n + i < h from by omega), show 2 ^ n + i - h = i by omega, tab_get _ (show i < h from m), u]
      exact ⟨by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero], by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
    rw [z e m]
    split
    · exact x ▸ (x ▸ ifft_get v n (2 * k) (by omega) e ‹_› :)
    · rw [show 2 ^ (n + 1) * k + e = 2 ^ n * (2 * k + 1) + (e - 2 ^ n) by omega, show r = _ from congrArg (ifft v n) y]
      exact ifft_get v n (2 * k + 1) (by omega) _ (by omega)
theorem ifft_size (v) : ∀ n o, (ifft v n o).size = 2 ^ n
  | 0, _ => rfl
  | n + 1, _ => by rw [ifft, Array.size_append, tab_size, tab_size]; omega
theorem fitF_eq {n} (h : n ≤ 16) : fitF n = fit n := funext fun f => arr_eq (ifft_size ..) (by rw [fit, ico, icm, tab_size, tab_size]) fun g l =>
  ((fit_eq h (nv_deg _ _) (fun p m => by
    have := ifft_get (ptab (2 ^ n) f) n 0 (by simpa using Nat.pow_le_pow_right two_pos h) p m
    rw [mul_zero, zero_add, ptab_eq, tab_get _ m] at this; exact (ptab_eq _ f ▸ this.symm :)) l).trans (cf_nvP l _)).symm
theorem fft_pad {n} (l : n ≤ 8192) (a) {s e} (h : s < 8) (m : e < 8192) : (fft 13 (8192 * s) (pad n a))[e]! = (nvP n a).eval (wt (8192 * s + e)) := by
  refine ((fft_get 13 s _ (by omega)).2 e m).trans (congrArg _ ((nv_cut l fun i u => ?_).trans (nv_congr fun i u => ?_)))
  · rw [pad, tab_get', if_neg u.not_gt, ite_self]
  · rw [pad, tab_get _ (by omega), if_pos u]
theorem filt_sum (p : ℕ → Bool) (f : ℕ → F) : ∀ n, (((List.range n).filter p).map f).sum = ∑ i ∈ range n, if p i then f i else 0
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, filt_sum p f n, sum_range_succ]; cases e : p n <;> simp [e]
theorem toM_get (a : ℕ → F) : ∀ m ≤ 13, ∀ o k, (toM a m o)[k]! = (nvP (2 ^ m) fun j => a (o + j)).coeff k
  | 0, _, o, k => by cases k <;> simp [toM, nvP, Xr, Xp, coeff_C]
  | m + 1, b, o, k => by
    have e : ∀ f : ℕ → F, lsum EY[m]! f = ∑ i ∈ range (m + 1), if cb m i then f (2 ^ i) else 0 := fun f => by
      rw [EY, tab_get _ b, lsum_map, List.map_map, filt_sum]; rfl
    rw [toM, tab_get']
    split_ifs with x
    · simp only [getD0, toM_get a m (by omega), e]
      rw [nvP, nvP, nvP, pow_succ, mul_two, sum_range_add _ (2 ^ m), coeff_add, sum_congr rfl fun u z => congrArg (C (a (o + (2 ^ m + u))) * ·) (Xr_top (mem_range.1 z))]
      simp only [mul_sum]
      rw [sum_comm, finset_sum_coeff (range (m + 1))]
      refine congrArg _ (sum_congr rfl fun i _ => ?_)
      split
      · simp only [← mul_assoc, ← sum_mul, coeff_mul_X_pow', add_assoc]
      · simp
    · exact (coeff_eq_zero_of_degree_lt ((nov_deg _ _).trans_le (Nat.cast_le.2 (not_lt.1 x)))).symm
theorem toP_toM (a) {m} (l : m ≤ 13) : toP (toM a m 0).toList = nvP (2 ^ m) a := Polynomial.ext fun k => by
  have := toM_get a m l 0 k
  simp only [zero_add] at this
  rw [toP_coeff, ← this, ← getD0]; simp
attribute [local irreducible] fft fitF toM nvP pad
theorem red_same {N N' l l' : List F} {P} (e : toP N = Xr F 640 + P) (e' : toP N' = Xr F 640 + P) (h : P.degree < (640 : ℕ)) (q : toP l = toP l') : toP (SealProver.red N l) = toP (SealProver.red N' l') := by
  have d : (Xr F 640 + P).degree = (640 : ℕ) := (degree_add_eq_left_of_degree_lt (h.trans_eq (Xp_deg _ _).symm)).trans (Xp_deg _ _)
  have m : (Xr F 640 + P).Monic := ((Xp_monic _).1.map _).add_of_left (h.trans_eq (Xp_deg _ _).symm)
  have r := fun N (h : toP N = _) => red_ok (M := N) (h ▸ m) (h ▸ natDegree_eq_of_degree_eq_some d)
  have := dvd_sub (e.symm.dvd.trans (r _ e l).2) (e'.symm.dvd.trans (r _ e' l').2)
  rw [q, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt this (((degree_sub_le ..).trans_lt (max_lt (r _ e _).1 (r _ e' _).1)).trans_eq d.symm))
theorem nv_succ (n) (a : ℕ → F) : nvP (n + 1) (fun i => if i < n then a i else if i = n then 1 else 0) = Xr F n + nvP n a := by
  rw [nvP, sum_range_succ, ← nvP, nv_congr fun i m => if_pos m, add_comm]; simp
theorem sum_fit {n} {g : ℕ → ℕ → F} {κ : ℕ → F} {ψ : ℕ → F[X]} {R : ℕ → F} (d : ∀ j, (ψ j).degree ≤ (640 : ℕ)) (h : ∀ p < 8192, R p = ∑ j ∈ range n, κ j * (ψ j).eval (wt p) * (nvP 6496 (g j)).eval (wt p)) :
    nvP (2 ^ 13) ((fit 13 R)[·]!) = ∑ j ∈ range n, C (κ j) * ψ j * nvP 6496 (g j) :=
  nv_fit (n := 13) (by omega) le_rfl (deg_sum_lt _ fun j _ => deg_mul_lt (d := 640) ((natDegree_C_mul_le ..).trans (natDegree_le_iff_degree_le.2 (d j))) (nv_deg _ _) (by omega))
    (fun p l => by simp only [h p l, eval_finset_sum, eval_mul, eval_C]) fun i _ => rfl
theorem rows_get (T b) {j} (l : j < T.nw ∨ j < T.ns) : let r := (rowsF T b)[j]!; r.2 = pad 6496 (cf16 b j) ∧
    ∀ im, ∀ i < 1624, (r.1.map (appLin (mkLin im)))[i]! = ∑ c ∈ range 64, if b j c i then im[c]! else 0 := by
  have e : ∀ c < 64, ∀ i < 1624, (tab 103936 fun n => b j (n % 64) (n / 64))[64 * i + c]! = b j c i := fun c u i v => (tab_get _ (by omega)).trans (by congr 1 <;> omega)
  rw [rowsF, ptab_eq, tab_get _ (lt_max_iff.2 l)]
  refine ⟨?_, fun im i v => ?_⟩
  · unfold rowF pad
    refine tab_congr fun I _ => if_ctx_congr .rfl (fun u => ?_) fun _ => rfl
    simp only [cf16, sum_eq]
    exact sum_congr rfl fun t m => by have := mem_range.1 m; rw [← e _ (by omega) _ (by omega), show 64 * (I / 4) + (16 * (I % 4) + t) = 16 * I + t by omega]
  · rw [rowF, get_map _ (v.trans_eq (tab_size ..).symm), tab_get _ v, appLin_eq, ← linL_apply, sum_eq, map_sum]
    refine sum_congr rfl fun c m => ?_
    have := mem_range.1 m
    rw [← e c this i v, apply_ite (linL im), map_zero, XB, tab_get _ (by omega : c < 128), linL_apply, linMap_xb _ (by omega)]
attribute [local irreducible] rowsF
theorem m1F_eq (T b M a) : m1F T (rowsF T b) M a = m1 T b M a := by
  have o : nvP 1 (fun _ => (1 : F)) = 1 := by simp [nvP, Xr, Xp]
  unfold m1F m1
  rw [fitF_eq (by omega), fitF_eq (by omega)]
  extract_lets R h e w e' w'
  rw [show w = w' from congrArg _ (funext fun p => by
    rw [pev_eq, pev_eq, red_same (P := nvP 640 (M[·]!)) ((toP_toM _ (by omega)).trans ((nv_cut (by omega) fun i v => (if_neg (by omega)).trans (if_neg (by omega))).trans (nv_succ 640 _)))
      ((toP_add ..).trans (congrArg₂ _ (toP_X (j := 640) (by omega)) (toP_nv (n := 640) (by omega) _))) (nv_deg _ _) ?_]
    rw [toP_toM _ le_rfl, toP_sum, sum_fit (n := T.nw) (g := cf16 b) (κ := (KA[· % 8]!)) (ψ := fun j => if j < 8 then nvP 1 fun _ => 1 else nvP 640 fun i => a[i]!.pow (j / 8 + 2))
      (fun j => by split <;> exact (nv_deg _ _).le.trans (by norm_num)) fun p l => (sum_eq ..).trans (sum_congr rfl fun j u => ?_)]
    · exact sum_congr rfl fun j _ => by rw [toP_mul, toP_map, toP_nv (by omega), apply_ite toP, toP_nv (by omega), toP_one, o]
    have := fun n h a => fft_pad (n := n) h a (s := 0) (by omega) l
    simp only [mul_zero, zero_add] at this
    simp only [R, ptab_eq, tab_get _ (mem_range.1 u), tab_get _ l, (rows_get T b (.inl (mem_range.1 u))).1, this _ (by omega : 6496 ≤ _)]
    split <;> rw [this _ (by omega)])]
end ByteValidator.Mk
