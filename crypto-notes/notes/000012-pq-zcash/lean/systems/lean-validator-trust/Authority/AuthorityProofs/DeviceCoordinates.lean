import Authority.AuthorityProofs.ApprovalValues
import Authority.AuthorityProofs.DeviceInterface
/-! Bytes of symbols and words; coordinates; rows, V and the quotient of the core. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ApprovalWords
attribute [local irreducible] tab ByteValidator.sum ByteValidator.prod WT lagWith lagDen la S8 sy Xt lagx wts dot dotAt
theorem tab_congr {α : Type} {n} {f g : ℕ → α} (h : ∀ i < n, f i = g i) : tab n f = tab n g := by
  unfold tab; exact congrArg _ (funext fun i => h i i.2)
theorem flat_len {w} {f : ℕ → Str} (h : ∀ i, (f i).length = w) (n) : ((List.range n).flatMap f).length = w * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, h, mul_add, -List.length_flatMap]
theorem sl_flat {w} {f : ℕ → Str} (h : ∀ i, (f i).length = w) {i} : ∀ n t, i < n → sl ((List.range n).flatMap f ++ t) (w * i) w = f i
  | n + 1, t, l => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    exacts [sl_flat h n _ l, by rw [sl, List.drop_left' (flat_len h _), List.take_left' (h _)]]
theorem ubs_len (n f) : (ubs n f).length = 2 * n := flat_len (fun _ => le_len _ _) n
theorem wbs_len (n f) : (wbs n f).length = 16 * n := flat_len (fun _ => bytes_len _) n
theorem ubs_congr {n f g} (h : ∀ i < n, f i = g i) : ubs n f = ubs n g := List.flatMap_congr fun i m => by rw [h i (List.mem_range.1 m)]
theorem wbs_congr {n f g} (h : ∀ i < n, f i = g i) : wbs n f = wbs n g := List.flatMap_congr fun i m => by rw [h i (List.mem_range.1 m)]
theorem phi_inv (a) : phi (phiInv a) = a := by rw [← phiE_apply, ← phiE_symm, LinearEquiv.apply_symm_apply]
theorem sym_ubs {n f i} (t) (l : i < n) (h : f i ∈ Sub 16) : sym (ubs n f ++ t) (2 * i) = f i := by
  rw [sym, ubs, sl_flat (fun _ => le_len _ _) _ _ l, val_le]
  exact congrArg Subtype.val (ze16.repr.injective (a₁ := syB _) (a₂ := ⟨_, h⟩) (Finsupp.ext fun j => by
    rw [ze16_repr, ze16_phiInv, show 256 ^ 2 = 2 ^ 16 from rfl, Nat.testBit_mod_two_pow, decide_eq_true j.2, Bool.true_and, F.bit_toNat]))
theorem ckw_wbs {n f i} (t) (l : i < n) : ckw (wbs n f ++ t) i = f i := by
  rw [ckw, word_take, ← sl, wbs, sl_flat (fun _ => bytes_len _) _ _ l]; exact (congrArg phi (wordEquiv.right_inv _)).trans (phi_inv _)
theorem sym_inj {n} {s t : Wd (2 * n)} (h : ∀ j < n, sym s.1 (2 * j) = sym t.1 (2 * j)) : s = t := Subtype.ext <| List.ext_getElem (s.2.trans t.2.symm) fun i l l' => by
  have a : ∀ u : Wd (2 * n), (sl u.1 (2 * (i / 2)) 2).length = 2 := fun u => sl_len (by have := u.2; have := s.2; omega)
  have b : ∀ u : Wd (2 * n), val (sl u.1 (2 * (i / 2)) 2) < 2 ^ 16 := fun u => (val_lt _).trans_eq (by rw [a]; rfl)
  have := congrArg (·[i % 2]?) (val_inj ((a s).trans (a t).symm) (sy_inj (b s) (b t) (h _ (by have := s.2; omega))))
  simpa [sl, Nat.mod_lt i two_pos, Nat.div_add_mod, l, l'] using this
theorem syms0 (s) {n j} (h : j < n) : (symsGo n s #[])[j]! = sym s (2 * j) := (syms_get s 0 h).trans (by rw [zero_add])
theorem symsGo_size : ∀ n s (o : V), (symsGo n s o).size = o.size + n
  | 0, _, _ => rfl
  | n + 1, _, _ => by rw [symsGo, symsGo_size n, Array.size_push]; omega
theorem syms_mem (n s) (j : ℕ) : (symsGo n s #[])[j]! ∈ Sub 16 := by
  by_cases h : j < n
  exacts [syms0 s h ▸ sy_mem _, by rw [get_ge (by rw [symsGo_size]; simpa using h)]; exact zero_mem _]
theorem ka_sym {x : ℕ → F} (h : ∀ l < 8, x l ∈ Sub 16) {l} (k : l < 8) : sy ((phiInv (∑ l ∈ range 8, x l * KA[l]!)).toNat >>> (16 * l)) = x l := by
  have := kaB_repr (phiInv (∑ l ∈ range 8, x l * KA[l]!)) ⟨l, k⟩
  rw [phi_inv] at this
  refine (congrArg Subtype.val this).symm.trans ?_
  rw [show ∑ l ∈ range 8, x l * KA[l]! = ∑ l : Fin 8, (⟨x l, h l l.2⟩ : B16) • kaB l by simp only [kaB_apply, sum_range]; rfl, Module.Basis.repr_sum_self]
/-! ## Coordinates -/
noncomputable def ev (n : ℕ) (c : ℕ → F) (x : F) : F := ∑ i ∈ range n, c i * aeval x (Xp i)
theorem pd_ev (n c) : PD n (ev (n + 1) c) := ⟨_, nvP_nd rfl c, eval_nvP _ c⟩
theorem evn_congr {n c d} (h : ∀ i < n, c i = d i) (x) : ev n c x = ev n d x := sum_congr rfl fun i m => by rw [h i (mem_range.1 m)]
theorem ev_add (n c d x) : ev n (fun i => c i + d i) x = ev n c x + ev n d x := by simp only [ev, add_mul, sum_add_distrib]
theorem nv_zero {P : F[X]} {s : Finset ℕ} (z : ∀ p ∈ s, p < 2 ^ 16 ∧ P.eval (wt p) = 0) (d : P.degree < #s) : P = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero s (fun p a q b => wt_inj (z p a).1 (z q b).1) d fun p a => (z p a).2
theorem ev_inj {n c d} (s : Finset ℕ) (z : ∀ p ∈ s, p < 2 ^ 16 ∧ ev n c (wt p) = ev n d (wt p)) (l : n ≤ #s) {i} (h : i < n) : c i = d i := by
  rw [← CharTwo.add_eq_zero, ← cf_nvP h fun i => c i + d i, nv_zero (s := s) (fun p m => ⟨(z p m).1, (eval_nvP _ _ _).trans ((ev_add ..).trans
    (CharTwo.add_eq_zero.2 (z p m).2))⟩) ((nov_deg _ _).trans_le (by exact_mod_cast l)), map_zero]
theorem evn_of {n f} (h : PD n f) : ∃ c, ∀ x, ev (n + 1) c x = f x := by
  obtain ⟨P, d, e⟩ := h
  exact ⟨fun i => cf F i P, fun x => (eval_nvP ..).symm.trans ((congrArg _ (nov_expand (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le d))).symm).trans (e x))⟩
theorem mask_zero {c d} (h : ∀ x, ev 69 c x = sb x 5 * ev 69 d x) (s : Finset ℕ) (z : ∀ p ∈ s, p < 2 ^ 16 ∧ ev 69 d (wt p) = 0) (l : 37 ≤ #s) {i}
    (k : i < 69) : c i = 0 ∧ d i = 0 := by
  have m := (sP_monic 5).1.map (algebraMap F2 F)
  have n : ((sP 5).map (algebraMap F2 F)).natDegree = 32 := ((sP_monic 5).1.natDegree_map _).trans (sP_monic 5).2
  have a := nvP_nd (n := 69) rfl c
  have b := nvP_nd (n := 69) rfl d
  have e : nvP 69 c = (sP 5).map (algebraMap F2 F) * nvP 69 d := sub_eq_zero.1 <| nv_zero (s := range 101) (fun p u => ⟨by have := mem_range.1 u; omega, by
    rw [eval_sub, eval_mul, eval_map_algebraMap, ← sb_eq, eval_nvP, eval_nvP]; exact sub_eq_zero.2 (h _)⟩) (degree_le_natDegree.trans_lt (by
      have := natDegree_sub_le (nvP 69 c) ((sP 5).map (algebraMap F2 F) * nvP 69 d)
      have := natDegree_mul_le (p := (sP 5).map (algebraMap F2 F)) (q := nvP 69 d)
      rw [card_range]; exact Nat.cast_lt.2 (by omega)))
  have o : nvP 69 d = 0 := by_contra fun o => o <| nv_zero (s := s) (fun p u => ⟨(z p u).1, (eval_nvP ..).trans (z p u).2⟩) (degree_le_natDegree.trans_lt (by
    rw [e, m.natDegree_mul' o] at a; exact Nat.cast_lt.2 (by omega)))
  rw [← cf_nvP k c, ← cf_nvP k d, e, o, mul_zero, map_zero, and_self]
theorem sum_bits2 (p q : ℕ → F) : ∀ n, ∑ g ∈ range (2 ^ n), ∏ b ∈ range n, (if g.testBit b then q b else p b) = ∏ b ∈ range n, (q b + p b)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, mul_two, sum_range_add, prod_range_succ, ← sum_bits2 p q n, mul_add, sum_mul, sum_mul, add_comm]
    congr 1 <;> refine sum_congr rfl fun g m => ?_ <;> rw [prod_range_succ]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (mem_range.1 m)]
      exact congrArg (· * _) (prod_congr rfl fun b k => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 k)])
    · rw [Nat.testBit_lt_two_pow (mem_range.1 m)]; rfl
section
variable {n o : ℕ} (h : o + 2 ^ n ≤ 2 ^ 16) (v : V)
include h
theorem ico_get {g} (l : g < 2 ^ n) : (ico (icm n o) v)[g]! = ∑ e ∈ range (2 ^ n), v[e]! * ∏ b ∈ range n, if g.testBit b then 1 else wt ((o + e) >>> b) + 1 := by
  rw [ico, icm, tab_size, tab_get _ l, sum_eq]
  exact sum_congr rfl fun e m => by
    have := mem_range.1 m
    simp only [tab_get _ this, tens_get _ _ _ l, one_mul, fun b => WT_get ((Nat.shiftRight_le (o + e) b).trans_lt (by omega))]
theorem ico_at (k : ∀ e < 2 ^ n, (o + e) >>> n = o >>> n) {e} (l : e < 2 ^ n) : ev (2 ^ n) ((ico (icm n o) v)[·]!) (wt (o + e)) = v[e]! := by
  have : ∀ x, ev (2 ^ n) ((ico (icm n o) v)[·]!) x = ∑ e ∈ range (2 ^ n), v[e]! * el n (o + e) x := fun x => by
    simp only [el, ← sum_bits2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g m => ?_
    simp only [ico_get h v (mem_range.1 m), Xp_eq (mem_range.1 m), map_prod, sum_mul, mul_assoc, ← prod_mul_distrib, apply_ite (aeval x), map_one, ← sb_eq,
      ite_mul_ite, one_mul, mul_one]
  rw [this, sum_eq_single_of_mem e (mem_range.2 l) fun d m u => by rw [el_at (by omega) n (by rw [k _ l, k _ (mem_range.1 m)]), if_neg (by omega), mul_zero],
    el_at (by omega) n rfl, if_pos rfl, mul_one]
theorem ico_mem (k : ∀ e : ℕ, v[e]! ∈ Sub 16) {g} (l : g < 2 ^ n) : (ico (icm n o) v)[g]! ∈ Sub 16 := by
  rw [ico_get h v l]; exact sum_mem fun _ _ => mul_mem (k _) (prod_mem fun _ _ => by split; exacts [one_mem _, add_mem (wt_mem _) (one_mem _)])
end
theorem X_mem (p i) : aeval (wt p) (Xp i) ∈ Sub 16 := (Xr_eval i (wtB p)) ▸ Subtype.property _
theorem lg_mem (n i p) : Lg wt n i (wt p) ∈ Sub 16 := by
  simp only [Lg, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact prod_mem fun _ _ => mul_mem (inv_mem (sub_mem (wt_mem _) (wt_mem _))) (sub_mem (wt_mem _) (wt_mem _))
/-! ## The quotient -/
theorem itp (X : V) : PD 2143 (fun r => dot (lagv r) X 2144) ∧ (∀ u < 2144, dot (lagv (wt u)) X 2144 = X[u]!) ∧
    ((∀ u : ℕ, X[u]! ∈ Sub 16) → ∀ p, dot (lagv (wt p)) X 2144 ∈ Sub 16) := by
  have e : ∀ r, dot (lagv r) X 2144 = ∑ u ∈ range 2144, Lg wt 2144 u r * X[u]! := fun r => by
    rw [dot_eq]; exact sum_congr rfl fun u m => by rw [lagv_get _ (mem_range.1 m)]
  simp only [e]
  exact ⟨PD.sum _ fun u m => (pd_lg (n := 2144) (by decide) (mem_range.1 m) PD.id').mulc _, fun u l => by
    rw [sum_eq_single_of_mem u (mem_range.2 l) fun d m k => by rw [lg_at (by decide) (mem_range.1 m) l, if_neg k, zero_mul], lg_at (by decide) l l, if_pos rfl, one_mul],
    fun h p => sum_mem fun _ _ => mul_mem (lg_mem ..) (h _)⟩
variable (T : ApTab) {t t' : V}
theorem vts_congr (h : ∀ g < 1088, t[g]! = t'[g]!) : vts t = vts t' ∧ xts T t = xts T t' := by
  have : vts t = vts t' := tab_congr fun i _ => by split; rw [h _ (by omega)]; rfl
  exact ⟨this, by rw [xts, xts, this]⟩
theorem pads_congr {o n a} (h : ∀ j < n, t[1088 + 32 * (o + j) + a]! = t'[1088 + 32 * (o + j) + a]!) : pads t o n a = pads t' o n a := by
  rw [pads, pads, sum_eq, sum_eq]; exact sum_congr rfl fun j m => by rw [pad, pad, h j (mem_range.1 m)]
theorem cel2_lo (t) {g} (h : g < 2176) : (cel2 T t)[g]! = t[g]! := by rw [cel2, tab_get _ (by omega), if_pos h]
theorem g_cel2 (t) : gX T (cel2 T t) = gX T t ∧ gB (cel2 T t) = gB t ∧ gC T (cel2 T t) = gC T t := by
  obtain ⟨a, b⟩ := vts_congr T fun g (l : g < 1088) => cel2_lo T t (g := g) (by omega)
  simp only [gX, gB, gC, a, b]
  refine ⟨tab_congr fun u l => ?_, tab_congr fun u l => ?_, tab_congr fun u l => ?_⟩ <;> exact congrArg _ (pads_congr fun j k => cel2_lo T t (by omega))
theorem cel2_hi (t) {b g} (h : b < 67) (l : g < 32) : (cel2 T t)[2176 + 32 * b + g]! = (ico (icm 5 (4096 + 32 * b)) (tab 32 fun e => let L := lagv (wt (4096 + 32 * b + e))
    (dot L (gX T t) 2144 * dot L (gB t) 2144 + dot L (gC T t) 2144) * (Zy (wt (128 + b)))⁻¹))[g]! := by
  rw [cel2, tab_get _ (by omega), if_neg (by omega), show (2176 + 32 * b + g) / 32 - 68 = b by omega, show (2176 + 32 * b + g) % 32 = g by omega, tab_get _ h]
  refine congrArg (fun v => (ico _ v)[g]!) (tab_congr fun e k => ?_)
  rw [lagv, wt_sb (by omega), WT_get (by omega), WT_get (by omega), show (4096 + 32 * b + e) >>> 5 = 128 + b by omega]
theorem cel2_mem (ht : ∀ g : ℕ, t[g]! ∈ Sub 16) (g : ℕ) : (cel2 T t)[g]! ∈ Sub 16 := by
  by_cases h : g < 2176; · exact cel2_lo T t h ▸ ht g
  by_cases k : g < 4320; swap; · exact get_ge (a := cel2 T t) ((tab_size _ _).trans_le (not_lt.1 k)) ▸ zero_mem _
  have m := g_mem T ht
  rw [show g = 2176 + 32 * (g / 32 - 68) + g % 32 by omega, cel2_hi T t (by omega) (by omega)]
  exact ico_mem (by omega) _ (tab_mem fun e _ => mul_mem (add_mem (mul_mem ((itp _).2.2 (fun u => (m u).1) _) ((itp _).2.2 (fun u => (m u).2.1) _))
    ((itp _).2.2 (fun u => (m u).2.2) _)) (inv_mem (Zy_eq _ ▸ prod_mem fun _ _ => add_mem (wt_mem _) (wt_mem _)))) (by omega)
theorem quot (h : ∀ u < 2144, (gX T t)[u]! * (gB t)[u]! = (gC T t)[u]!) (r) : Zy (sb r 5) * Qv (cel2 T t) r =
    dot (lagv r) (gX T t) 2144 * dot (lagv r) (gB t) 2144 + dot (lagv r) (gC T t) 2144 := by
  refine pd_eq (M := 4287) (pd_Z.mul (pd_Q _)) ((((itp _).1.mul (itp _).1).mono (by decide)).add ((itp _).1.mono (by decide))) (range 2144 ∪ Ico 4096 6240)
    (fun p m => ?_) (by rw [card_union_of_disjoint (disjoint_left.2 fun a x y => by simp at x y; omega)]; simp) r
  simp only [mem_union, mem_range, mem_Ico] at m
  refine ⟨by omega, ?_⟩
  simp only [wt_sb (by omega : p < _)]
  rcases m with m | m
  · simp only [(itp _).2.1 p m, h p m, (Zy_at (by omega : p >>> 5 < _)).2 (by omega), zero_mul, CharTwo.add_self_eq_zero]
  obtain ⟨b, e, l, k, rfl⟩ : ∃ b e, b < 67 ∧ e < 32 ∧ p = 4096 + 32 * b + e := ⟨p / 32 - 128, p % 32, by omega⟩
  have x : (128 + b) ^^^ 128 = b := by clear m; revert b; decide
  rw [Qv_eq, wt_sb (by omega), show (4096 + 32 * b + e) >>> 5 = 128 + b by omega, ← wt_xor, x, sum_eq_single_of_mem b (mem_range.2 l) fun d u w => by
    rw [lg_at (by decide) (mem_range.1 u) l, if_neg w, zero_mul], lg_at (by decide) l l, if_pos rfl, one_mul,
    sum_congr rfl fun g u => by rw [cel2_hi T t l (mem_range.1 u)]]
  refine (congrArg _ (ico_at (n := 5) (by omega) _ (fun _ _ => by omega) k)).trans ?_
  rw [tab_get _ k, mul_comm, inv_mul_cancel_right₀ (mt (Zy_at (by omega)).1 (by omega))]
/-! ## Rows and V -/
variable (a : V) (t)
theorem row_get {r i} (h : r < 177) (l : i < 69) : ((rows a t)[r]!)[i]! = if i < 32 then (ico IC5 (tab 32 (cell a t r)))[i]! else a[177 * i + r]! := by
  rw [rows, tab_get _ h, tab_get _ l]
theorem row_cell {r i} (h : r < 177) (l : i < 32) : ev 69 (((rows a t)[r]!)[·]!) (wt i) = cell a t r i := by
  have := ico_at (n := 5) (o := 0) (by decide) (tab 32 (cell a t r)) (fun _ _ => by omega) l
  rw [zero_add, tab_get _ l] at this
  rw [← this, ev, show 69 = 32 + 37 from rfl, sum_range_add, sum_eq_zero (s := range 37) fun j _ => ?_, add_zero]
  · exact evn_congr (n := 32) (fun j k => by rw [row_get _ _ h (by omega), if_pos k, IC5]) _
  · rw [← Nat.div_add_mod (32 + j) (2 ^ 5), Xp_split _ (Nat.mod_lt _ (by decide)), map_mul, aeval_comp, ← sb_eq, wt_sb (by omega), show i >>> 5 = 0 by omega,
      wt_zero, Xp_at0, if_neg (by omega), mul_zero, mul_zero]
variable {a t} in
theorem row_mem (ha : ∀ g : ℕ, a[g]! ∈ Sub 16) (ht : ∀ g : ℕ, t[g]! ∈ Sub 16) {r} (h : r < 177) (i : ℕ) : ((rows a t)[r]!)[i]! ∈ Sub 16 := by
  rw [rows, tab_get _ h]
  refine tab_mem (fun i _ => ?_) i
  split <;> [skip; exact ha _]
  exact ico_mem (n := 5) (by decide) _ (tab_mem fun i _ => by unfold cell; split_ifs; exacts [ht _, sum_eq _ _ ▸ sum_mem fun _ _ => ha _, ha _]) ‹_›
theorem dot_ev {n z} (h : n ≤ 128) (l : z < 2 ^ 16) (y : V) : dot y (Xt WT[z]! 1 7) n = ev n (y[·]!) (wt z) := by
  rw [dot_eq, WT_get l]; exact sum_congr rfl fun i m => by rw [Xt_get _ _ ((mem_range.1 m).trans_le h), one_mul]
theorem at_get (D : Core) {z r} (l : z < 2 ^ 16) (h : r < 177) : (D.at' z)[r]! = ev 69 ((D.P[r]!)[·]!) (wt z) := by
  rw [Core.at', tab_get _ h, dot_ev (by decide) l]
def pkF (c : ℕ → F) (o : ℕ) : F := ∑ l ∈ range 8, c (o + l) * KA[l]!
def foldF (w : V) (x : F) (c : ℕ → F) : F := sb x 5 * pkF c 135 + ∑ r ∈ range 135, (∑ g ∈ range 32, w[32 * r + g]! * el 5 g x) * c r
theorem pk_eq {y : V} {o f} (h : ∀ l < 8, y[o + l]! = f (o + l)) : pk y o = pkF f o := by
  rw [pk, dotAt_eq]; exact sum_congr rfl fun l m => by rw [h l (mem_range.1 m), zero_add]
theorem fold_eq (w) {z} (l : z < 2 ^ 16) {y : V} {f} (h : ∀ r < 143, y[r]! = f r) : fold w z y = foldF w (wt z) f := by
  rw [fold, foldF, pk_eq fun _ _ => h _ (by omega), WT_get l, WT_get (by omega), wt_sb l, sum_eq, Nat.shiftRight_eq_div_pow]
  refine congrArg _ (sum_congr rfl fun r m => ?_)
  rw [h r (by have := mem_range.1 m; omega), dotAt_eq]
  refine congrArg (· * _) (sum_congr rfl fun g k => ?_)
  have := mem_range.1 k
  rw [zero_add, lagx_get _ _ _ _ this (by decide), show g >>> 5 = 0 by omega]; exact congrArg _ (one_mul _)
theorem W_ev (D : Core) (c1 c2 x) : let c := fun r : ℕ => ev 69 ((D.P[r]!)[·]!) x
    ev 101 ((D.W c1 c2)[·]!) x = pkF c 143 + foldF (wts D.T (rs c1) (ths c2)).1 x c := by
  have p : ∀ o, PD 68 fun x => pkF (fun r : ℕ => ev 69 ((D.P[r]!)[·]!) x) o := fun o => PD.sum _ fun _ _ => (pd_ev 68 _).mulc _
  obtain ⟨c, e⟩ := evn_of (n := 100) (((p 143).mono (by decide)).add (((pd_sb 5).mul (p 135)).add (PD.sum (range 135) fun r _ => ((PD.sum (range 32) fun g _ =>
    (PD.const 0 (wts D.T (rs c1) (ths c2)).1[32 * r + g]!).mul (pd_el 5 g)).mul (pd_ev 68 ((D.P[r]!)[·]!))).mono (by decide))))
  refine (evn_congr (fun i l => (ev_inj (n := 128) (d := fun i => if i < 101 then c i else 0) (range 128) (fun z m => ?_) (by simp) (by omega)).trans (if_pos l)) x).trans (e x)
  have k := mem_range.1 m
  have := ico_at (n := 7) (o := 0) (by decide) (tab 128 fun z => pk (D.at' z) 143 + fold (wts D.T (rs c1) (ths c2)).1 z (D.at' z)) (fun _ _ => by omega) k
  rw [zero_add, tab_get _ k, pk_eq (f := fun r => ev 69 ((D.P[r]!)[·]!) (wt z)) fun _ _ => at_get D (by omega) (by omega),
    fold_eq _ (by omega) fun _ _ => at_get D (by omega) (by omega)] at this
  refine ⟨by omega, this.trans ((e _).symm.trans ?_)⟩
  rw [ev, ev, show 128 = 101 + 27 from rfl, sum_range_add _ 101, sum_eq_zero (s := range 27) fun j _ => by rw [if_neg (by omega), zero_mul], add_zero]
  exact sum_congr rfl fun i u => by rw [if_pos (mem_range.1 u)]
theorem W_31 (c1 c2) : (Core.W ⟨T, t, rows a t⟩ c1 c2)[31]! = dot (wts T (rs c1) (ths c2)).1 t 4320 := by
  refine (sum_nvP (n := 5) (N := 101) (by decide) (by decide) _).symm.trans ?_
  rw [sum_congr rfl (g := fun z => pkF (cell a t · z) 143 + ∑ r ∈ range 135, (wts T (rs c1) (ths c2)).1[32 * r + z]! * t[32 * r + z]!) fun z m => ?_,
    sum_add_distrib, dot_eq, show 4320 = 32 * 135 from rfl, sum_blk, sum_comm (s := range 135), show 2 ^ 5 = 32 from rfl, add_eq_right]
  · unfold pkF
    rw [sum_comm]
    refine sum_eq_zero fun l m => ?_
    have := mem_range.1 m
    dsimp only
    rw [← sum_mul, sum_range_succ, cell, if_neg (by omega), if_pos (by omega), sum_eq, sum_congr rfl fun j k => by
      rw [cell, if_neg (by omega), if_neg (by have := mem_range.1 k; omega)], CharTwo.add_self_eq_zero, zero_mul]
  · have k : z < 32 := mem_range.1 m
    refine (eval_nvP ..).trans ((W_ev ..).trans ?_)
    rw [foldF, wt_sb (by omega), show z >>> 5 = 0 by omega, wt_zero, zero_mul, zero_add]
    congr 1 <;> refine sum_congr rfl fun r u => ?_ <;> have := mem_range.1 u
    · exact congrArg (· * _) (row_cell t a (by omega) k)
    · rw [row_cell t a (by omega) k, cell, if_pos this, sum_eq_single_of_mem z (mem_range.2 k) fun g u w => by
        rw [el_at (by omega) 5 (by have := mem_range.1 u; omega), if_neg w, mul_zero], el_at (by omega) 5 rfl, if_pos rfl, mul_one]
end ByteValidator.ApprovalWords
