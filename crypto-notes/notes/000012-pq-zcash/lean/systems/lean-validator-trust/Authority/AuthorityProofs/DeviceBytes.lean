import Authority.AuthorityProofs.DeviceCoordinates
/-! (Z1) on bytes: the core's strings are expand's on the cut, and tape ↦ (cut, overwritten symbols) is one-to-one. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ApprovalWords
attribute [local irreducible] tab ByteValidator.sum ByteValidator.prod WT lagWith lagDen la S8 sy Xt lagx wts dot dotAt ico icm symsGo kws lagv ubs wbs rs ths des
variable {T : ApTab} {v : Str} {a a' t : V}
theorem cel0_get {g} (h : g < 2176) : (cel0 v a)[g]! = if g < 1088 then sym v (2 * g) else if g / 32 = 52 then 0 else a[177 * (g % 32) + g / 32]! := by
  rw [cel0, tab_get _ h]; split; exacts [syms0 _ ‹_›, rfl]
theorem cel1_ne {g} (h : g < 2176) (k : g / 32 ≠ 52) : (cel1 t)[g]! = t[g]! := by rw [cel1, tab_get _ h, if_neg k]
theorem cel1_mem (ha : ∀ g : ℕ, a[g]! ∈ Sub 16) (g : ℕ) : (cel1 (cel0 v a))[g]! ∈ Sub 16 :=
  have h : ∀ g : ℕ, (cel0 v a)[g]! ∈ Sub 16 := tab_mem fun _ _ => by split_ifs; exacts [syms_mem .., zero_mem _, ha _]
  tab_mem (fun _ _ => by split; exacts [add_mem (mul_mem (pads_mem h ..) (pads_mem h ..)) (pads_mem h ..), h _]) g
def cells (T : ApTab) (v : Str) (a : V) : V := cel2 T (cel1 (cel0 v a))
theorem cells_lo {g} (h : g < 2176) (k : g / 32 ≠ 52) : (cells T v a)[g]! = if g < 1088 then sym v (2 * g) else a[177 * (g % 32) + g / 32]! := by
  rw [cells, cel2_lo _ _ h, cel1_ne h k, cel0_get h, if_neg k]
theorem hi_vts (hv : 2176 ≤ v.length) (h : ∀ g < 1088, t[g]! = sym v (2 * g)) (i : ℕ) : hi (vts t)[i]! = (bytesV v)[i]! := by
  rw [vts, bytesV, tab_get', tab_get']
  split <;> [skip; exact hi_low (zero_mem _)]
  split <;> [skip; exact hi_Y1]
  have s : ∀ b : Byte, S8[b.1]! = sy b := fun b => by unfold S8; exact tab_get _ b.2
  have e := hi_two (S8_mem v[2 * (i / 2)]!.1) (S8_mem v[2 * (i / 2) + 1]!.1)
  rw [s, s, ← sy_two (Fin.is_lt _) (Fin.is_lt _)] at e
  rw [h _ (by omega), sym, sl, slice_eq _ (by omega), s, List.getElem!_toArray]
  split
  exacts [e.1.trans (by rw [show 2 * (i / 2) + 1 = i by omega]), e.2.trans (by rw [show 2 * (i / 2) = i by omega])]
theorem split18 (f : ℕ → F) : ByteValidator.sum 16 (fun j => f (18 + j)) = f 18 + ByteValidator.sum 15 fun j => f (19 + j) := by
  rw [sum_eq, sum_eq, sum_range_succ', add_comm]; simp only [show ∀ j, 18 + (j + 1) = 19 + j from fun _ => by omega]
section
variable {c : ℕ → F} (ok : Ok T) (hv : 2176 ≤ v.length) (H : Holds T (bytesV v) c) (ha : ∀ g : ℕ, a[g]! ∈ Sub 16)
include hv H ha
theorem gates {u} (l : u < 2144) : let t := cel1 (cel0 v a); (gX T t)[u]! * (gB t)[u]! = (gC T t)[u]! := by
  intro t
  simp only [gX, gB, gC, tab_get _ l, frob_eq]
  split
  · have w := hi_vts (t := t) hv fun g k => by rw [cel1_ne (by omega) (by omega), cel0_get (by omega), if_pos k]
    have m := mem_Sub.1 (hi_mem (xts_mem T (cel1_mem (v := v) ha) u))
    rw [w, H.1 u ‹_›, ← hi_lift w, ← xts_get]
    generalize hi (xts T t)[u]! = x at *
    by_cases z : x = 0
    · simp [z]
    · have : x * x⁻¹ ^ 2 ^ 7 = x ^ 2 ^ 7 := by rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ z), ← pow_add]; exact m.symm
      rw [mul_add, this, pow_one, sq, mul_left_comm, mul_inv_cancel_left₀ z]
  · obtain ⟨b, rfl⟩ : ∃ b, u = 2112 + b := ⟨u - 2112, by omega⟩
    have e : ∀ o n, o + n ≤ 18 ∨ 18 < o ∧ o + n ≤ 34 → pads t o n b = pads (cel0 v a) o n b := fun o n k => pads_congr fun j _ => cel1_ne (by omega) (by omega)
    have s : ∀ t : V, pads t 18 16 b = t[1664 + b]! + pads t 19 15 b := fun t => split18 (pad t · b)
    rw [Nat.add_sub_cancel_left, s, e 0 2 (by omega), e 2 16 (by omega), e 19 15 (by omega), show t[1664 + b]! = _ from tab_get _ (by omega), if_pos (by omega),
      show (1664 + b) % 32 = b by omega, s, cel0_get (by omega), if_neg (by omega), if_pos (by omega), zero_add, CharTwo.add_cancel_right]
include ok
theorem v0_eq {r : V} (hr : r.size = 4) {s} (h : s < 4) : let p := parts T (cells T v a) r
    p[34 * s + 18]! = up p s 19 15 + up p s 0 2 * up p s 2 16 + ∑ j ∈ range 7, rho r[s]! j * c j := by
  intro p
  obtain ⟨x, y, z⟩ := vals T (cel2_mem T (cel1_mem (v := v) ha)) hr h
  obtain ⟨g1, g2, g3⟩ := g_cel2 T (cel1 (cel0 v a))
  have w := hi_vts (t := cel2 T (cel1 (cel0 v a))) hv fun g k => (cells_lo (by omega) (by omega)).trans (if_pos k)
  rw [quot T fun u => gates hv H ha, g3, ← g1, ← g2, ← x, ← y, add_comm (_ * _), CharTwo.add_cancel_left] at z
  have k : up p s 18 16 = p[34 * s + 18]! + up p s 19 15 := split18 fun q => p[34 * s + q]!.frob (jq q)
  rw [add_assoc, ← CharTwo.add_cancel_right p[34 * s + 18]! (up p s 19 15), ← k, add_comm]
  refine congrArg _ (z.trans (congrArg _ ?_))
  rw [sum_congr (s₁ := range 7) rfl fun j m => by rw [H.2 j (mem_range.1 m), sum_eq, mul_sum], sum_comm (s := range 7)]
  refine sum_congr rfl fun i m => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_range, ok.2.2 i (mem_range.1 m), if_true, sum_eq, xts_get, hi_lift w]
end
/-! ## The cut -/
def yy (p W : V) (i : ℕ) : F := if i < 132 then p[34 * (i / 33) + if i % 33 < 18 then i % 33 else i % 33 + 1]! else W[if i < 163 then i - 132 else i - 131]!
def jk (k : ℕ) : ℕ := if k < 3264 then 177 * (k % 32) + if k < 1088 then k / 32 else if k < 1120 then 52 else k / 32 + 33 else 2366 + k
def cut (D : Core) (a : V) (c1 c2 : Str) (pl : List ℕ) : Str := ubs 1794 ((D.R c1)[·]!) ++ (wbs 232 (yy (parts D.T D.t (rs c1)) (D.W c1 c2)) ++
  (ubs 5291 (fun k => (D.at' (pl[k / 143]! + 32))[k % 143]!) ++ (ubs 3272 (a[jk ·]!) ++ [])))
theorem up_congr {p q : V} {s o n} (h : ∀ j < n, p[34 * s + (o + j)]! = q[34 * s + (o + j)]!) : up p s o n = up q s o n := by
  rw [up, up, sum_eq, sum_eq]; exact sum_congr rfl fun j m => by rw [h j (mem_range.1 m)]
theorem arr_eq {x y : V} {n} (h : x.size = n) (k : y.size = n) (e : ∀ i < n, x[i]! = y[i]!) : x = y :=
  Array.ext (h.trans k.symm) fun i l m => by simpa [l, m] using e i (h ▸ l)
section
variable {D : Core} (hP : ∀ r < 177, ∀ i : ℕ, (D.P[r]!)[i]! ∈ Sub 16) (c1 c2 : Str)
theorem R_get {i e} (l : i < 69) (k : e < 26) : (D.R c1)[26 * i + e]! = (D.P[151 + e]!)[i]! + ∑ r ∈ range 151, (Gam c1)[e + r]! * (D.P[r]!)[i]! := by
  rw [Core.R, tab_get _ (by omega), show (26 * i + e) % 26 = e by omega, show (26 * i + e) / 26 = i by omega, mix, sum_eq]
include hP
theorem ev_mem {r} (h : r < 177) (z) : ev 69 ((D.P[r]!)[·]!) (wt z) ∈ Sub 16 := sum_mem fun _ _ => mul_mem (hP r h _) (X_mem ..)
theorem xc_eq {W y : V} {z} (l : z < 2 ^ 16) (hW : ∀ i < 101, W[i]! = (D.W c1 c2)[i]!) (hy : ∀ r < 143, y[r]! = (D.at' z)[r]!) {r} (h : r < 177) :
    (xc (Gam c1) (wts D.T (rs c1) (ths c2)).1 (D.R c1) W y z)[r]! = (D.at' z)[r]! := by
  unfold xc
  extract_lets N m d
  have e : ∀ r < 151, d[r]! = ev 69 ((D.P[r]!)[·]!) (wt z) := fun r k => by
    rw [tab_get _ k]
    split
    · exact (hy r ‹_›).trans (at_get D l (by omega))
    · simp only [m, N, dot_ev (by decide : 101 ≤ 128) l, evn_congr hW, W_ev, fold_eq _ l fun r u => (hy r u).trans (at_get D l (by omega)), CharTwo.add_cancel_right]
      refine (ka_sym (fun j u => ev_mem hP (by omega : 143 + j < _) z) (by omega)).trans ?_
      rw [show 143 + (r - 143) = r by omega]
  rw [tab_get _ h, at_get D l h]
  split
  · exact e r ‹_›
  obtain ⟨q, rfl⟩ : ∃ q, r = 151 + q := ⟨r - 151, by omega⟩
  rw [Nat.add_sub_cancel_left, mix, sum_eq, sum_eq, sum_congr (s₁ := range 151) rfl fun r u => by rw [e r (mem_range.1 u)], sum_congr (s₁ := range 69) rfl fun i u => by
    have := mem_range.1 u; rw [R_get c1 this (by omega), Xt_get _ _ (by omega), one_mul, WT_get l]]
  simp only [ev, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := range 151), CharTwo.add_cancel_right]
theorem view_eq {pc s : Str} {pl : List ℕ} (n : pl.length = 37) (l : ∀ n < 37, pl[n]! < 1024) (r : symsGo 1794 s #[] = D.R c1)
    (p : xp pc c1 (kws (s.drop 3588) 232) = parts D.T D.t (rs c1)) (w : ∀ i < 101, (xw c2 (kws (s.drop 3588) 232) (wts D.T (rs c1) (ths c2)).2
      (xp pc c1 (kws (s.drop 3588) 232)))[i]! = (D.W c1 c2)[i]!) (y : ∀ n < 37, ∀ r < 143, (symsGo 5291 (s.drop 7300) #[])[143 * n + r]! = (D.at' (pl[n]! + 32))[r]!) :
    (D.m2 c1, D.m3 c1 c2, pl.map D.col) = expand D.T pc c1 c2 pl s := by
  simp only [expand, Core.m2, Core.m3, r, wbs_congr w, Prod.mk.injEq, true_and]
  refine ⟨by rw [p], List.ext_getElem (by simp) fun i u _ => ?_⟩
  have k : i < pl.length := by simpa using u
  have := l i (by omega)
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add, ← getElem!_pos pl i k, Core.col]
  exact ubs_congr fun r x => (xc_eq hP c1 c2 (by omega) w (fun r z => (tab_get _ z).trans (y i (by omega) r z)) x).symm
theorem cut_reads (ha : ∀ g : ℕ, a[g]! ∈ Sub 16) {pl : List ℕ} (l : ∀ n < 37, pl[n]! < 1024) : let s := cut D a c1 c2 pl
    s.length = 24426 ∧ symsGo 1794 s #[] = D.R c1 ∧ (∀ i < 232, (kws (s.drop 3588) 232)[i]! = yy (parts D.T D.t (rs c1)) (D.W c1 c2) i) ∧
    (∀ n < 37, ∀ r < 143, (symsGo 5291 (s.drop 7300) #[])[143 * n + r]! = (D.at' (pl[n]! + 32))[r]!) ∧ ∀ k < 3272, sym (s.drop 17882) (2 * k) = a[jk k]! := by
  intro s
  have e1 : s.drop 3588 = _ := List.drop_left' (ubs_len ..)
  have e2 : s.drop 7300 = _ := (List.drop_drop (i := 3712) (j := 3588)).symm.trans ((congrArg _ e1).trans (List.drop_left' (wbs_len ..)))
  have e3 : s.drop 17882 = _ := (List.drop_drop (i := 10582) (j := 7300)).symm.trans ((congrArg _ e2).trans (List.drop_left' (ubs_len ..)))
  refine ⟨by simp only [s, cut, List.length_append, ubs_len, wbs_len]; rfl, arr_eq (symsGo_size ..) (tab_size ..) fun k u => (syms0 _ u).trans (sym_ubs _ u ?_),
    fun i u => by rw [kws_get _ u, e1, ckw_wbs _ u], fun n u r w => ?_, fun k u => by rw [e3]; exact sym_ubs _ u (ha _)⟩
  · have : k < 1794 := u
    rw [← Nat.div_add_mod k 26, R_get c1 (by omega) (by omega)]
    exact add_mem (hP _ (by omega) _) (sum_mem fun r m => mul_mem (tab_mem (fun _ _ => by split; exacts [sy_mem _, zero_mem _]) _) (hP r (by have := mem_range.1 m; omega) _))
  · have := l n u
    rw [syms0 _ (by omega), e2, sym_ubs _ (by omega)] <;> simp only [show (143 * n + r) / 143 = n by omega, show (143 * n + r) % 143 = r by omega]
    rw [at_get D (by omega) (by omega)]; exact ev_mem hP (by omega) _
end
abbrev mk (T : ApTab) (v : Str) (a : V) : Core := ⟨T, cells T v a, rows a (cells T v a)⟩
theorem mk_mem (ha : ∀ g : ℕ, a[g]! ∈ Sub 16) (r) (h : r < 177) (i : ℕ) : ((mk T v a).P[r]!)[i]! ∈ Sub 16 := row_mem ha (cel2_mem T (cel1_mem ha)) h i
theorem back (adj : Adj) (ok : Ok T) (hv : 2176 ≤ v.length) {pc} (H : Holds T (bytesV v) (ckw pc)) (ha : ∀ g : ℕ, a[g]! ∈ Sub 16) {c1 c2} {y : V}
    (hy : ∀ i < 232, y[i]! = yy (parts T (cells T v a) (rs c1)) ((mk T v a).W c1 c2) i) : xp pc c1 y = parts T (cells T v a) (rs c1) ∧
    ∀ i < 101, (xw c2 y (wts T (rs c1) (ths c2)).2 (xp pc c1 y))[i]! = ((mk T v a).W c1 c2)[i]! := by
  have e : ∀ i < 136, i % 34 ≠ 18 → (xp0 y)[i]! = (parts T (cells T v a) (rs c1))[i]! := fun i l k => by
    rw [xp0, tab_get _ l, if_neg k]
    split <;> rw [hy _ (by omega), yy, if_pos (by omega)] <;> congr 1 <;> split <;> omega
  have : xp pc c1 y = parts T (cells T v a) (rs c1) := arr_eq (tab_size ..) (tab_size ..) fun i l => by
    rw [xp, tab_get _ l]
    dsimp only
    split <;> [skip; exact e i l ‹_›]
    obtain ⟨s, rfl⟩ : ∃ s, i = 34 * s + 18 := ⟨i / 34, by omega⟩
    rw [show (34 * s + 18) / 34 = s by omega, v0_eq ok hv H ha (rs_size _) (by omega), sum_eq, sum_congr rfl fun j m => by rw [kws_get _ (mem_range.1 m)]]
    iterate 3 rw [up_congr (p := xp0 y) fun j k => e _ (by omega) (by omega)]
  refine ⟨this, fun i l => ?_⟩
  rw [this, xw, tab_get _ l]
  split_ifs with u w
  · rw [hy _ (by omega), yy, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [w, W_31]; exact adj _ _ _ _ ok (rs_size _) (cel2_mem T (cel1_mem ha))
  · rw [hy _ (by omega), yy, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
/-! ## One-to-one -/
theorem ka_zero {x : ℕ → F} (h : ∀ l < 8, x l ∈ Sub 16) (e : ∑ l ∈ range 8, x l * KA[l]! = 0) {l} (k : l < 8) : x l = 0 := by
  rw [← ka_sym h k, e]; simpa only [zero_mul, sum_const_zero] using ka_sym (x := fun _ => 0) (fun _ _ => zero_mem _) k
theorem ev_pk (A B : ℕ → ℕ → F) (o x) : ev 69 (fun i => pkF (fun r => A r i + B r i) o) x = pkF (fun r => ev 69 (A r) x) o + pkF (fun r => ev 69 (B r) x) o := by
  simp only [pkF, ev, sum_mul, add_mul, ← sum_add_distrib, mul_right_comm]; rw [sum_comm]
section
variable (ha : ∀ g : ℕ, a[g]! ∈ Sub 16) (ha' : ∀ g : ℕ, a'[g]! ∈ Sub 16) {c1 c2 : Str}
include ha ha'
theorem cells_inj (h : parts T (cells T v a) (rs c1) = parts T (cells T v a') (rs c1)) : cel0 v a = cel0 v a' := arr_eq (tab_size ..) (tab_size ..) fun g l => by
  rw [cel0_get l, cel0_get l]
  split_ifs with u w <;> [rfl; rfl; skip]
  obtain ⟨e1, e2⟩ := vts_congr T (t := cells T v a) (t' := cells T v a') fun g k => by rw [cells_lo (by omega) (by omega), cells_lo (by omega) (by omega), if_pos k, if_pos k]
  obtain ⟨q, b, k, rfl⟩ : ∃ q b, b < 32 ∧ g = 1088 + 32 * q + b := ⟨g / 32 - 34, g % 32, by omega⟩
  have := pads_inj c1 (pad_mem (cel2_mem T (cel1_mem (v := v) ha)) q) (pad_mem (cel2_mem T (cel1_mem (v := v) ha')) q) (fun s m => ?_) k
  · rw [pad, pad, frob_eq, frob_eq, ← sub_eq_zero, ← sub_pow_char_pow, pow_eq_zero_iff (by positivity), sub_eq_zero] at this
    exact ((cells_lo l w).trans (if_neg u)).symm.trans (this.trans ((cells_lo l w).trans (if_neg u)))
  have x := parts_pow T (t := cells T v a) (rs_size c1) m (by omega : q < 34)
  rw [h, parts_pow T (rs_size c1) m (by omega), e1, e2] at x
  have j : q < 2 ∨ (¬ q < 2 ∧ q < 18) ∨ ¬ q < 2 ∧ ¬ q < 18 ∧ ¬ jq q = 0 := by unfold jq; split <;> omega
  rcases j with j | j | j <;> simp only [raw, sum_eq, j, if_true, if_false, add_left_inj] at x <;> exact x.symm
theorem rows_inj (ht : ∀ g : ℕ, t[g]! ∈ Sub 16) {s : Finset ℕ} (hs : ∀ p ∈ s, 32 ≤ p ∧ p < 2 ^ 16) (n : #s = 37) :
    let D : Core := ⟨T, t, rows a t⟩; let D' : Core := ⟨T, t, rows a' t⟩
    D.R c1 = D'.R c1 → (∀ i < 101, (D.W c1 c2)[i]! = (D'.W c1 c2)[i]!) → (∀ p ∈ s, ∀ r < 143, (D.at' p)[r]! = (D'.at' p)[r]!) →
    ∀ r < 177, ∀ i < 69, (D.P[r]!)[i]! = (D'.P[r]!)[i]! := by
  intro D D' hR hW hc
  replace hc := fun p m r l => (at_get D (hs p m).2 (by omega : r < _)).symm.trans ((hc p m r l).trans (at_get D' (hs p m).2 (by omega)))
  have e1 : ∀ r < 135, ∀ i < 69, (D.P[r]!)[i]! = (D'.P[r]!)[i]! := fun r l i k => ev_inj (range 32 ∪ s) (fun p m => by
    rcases mem_union.1 m with m | m
    · have := mem_range.1 m
      exact ⟨by omega, by rw [row_cell t a (by omega) this, row_cell t a' (by omega) this, cell, cell, if_pos l, if_pos l]⟩
    · exact ⟨(hs p m).2, hc p m r (by omega)⟩) (by rw [card_union_of_disjoint (disjoint_left.2 fun p x y => (mem_range.1 x).not_ge (hs p y).1), n]; rfl) k
  have e2 := fun i => mask_zero (c := fun i => pkF (fun r => (D.P[r]!)[i]! + (D'.P[r]!)[i]!) 143) (d := fun i => pkF (fun r => (D.P[r]!)[i]! + (D'.P[r]!)[i]!) 135)
    (fun x => by
      have w := (W_ev D c1 c2 x).symm.trans ((evn_congr hW x).trans (W_ev D' c1 c2 x))
      rw [foldF, foldF, sum_congr (s₁ := range 135) rfl fun r m => by rw [evn_congr (e1 r (mem_range.1 m))], ← add_assoc, ← add_assoc, add_left_inj] at w
      rw [ev_pk, ev_pk, mul_add, ← CharTwo.add_eq_zero, add_add_add_comm, w, CharTwo.add_self_eq_zero]) s
    (fun p m => ⟨(hs p m).2, by
      rw [ev_pk, CharTwo.add_eq_zero]; exact sum_congr rfl fun l u => congrArg (· * _) (hc p m _ (by have := mem_range.1 u; omega))⟩) n.ge (i := i)
  have e3 : ∀ r < 151, ∀ i < 69, (D.P[r]!)[i]! = (D'.P[r]!)[i]! := fun r l i k => by
    have z := fun o (u : o ≤ 143) => ka_zero (x := fun l => (D.P[o + l]!)[i]! + (D'.P[o + l]!)[i]!) (l := r - o) fun l w =>
      add_mem (row_mem ha ht (by omega) i) (row_mem ha' ht (by omega) i)
    by_cases u : r < 135; · exact e1 r u i k
    by_cases w : r < 143
    · simpa only [CharTwo.add_eq_zero, show 135 + (r - 135) = r by omega] using z 135 (by decide) (e2 i k).2 (by omega)
    · simpa only [CharTwo.add_eq_zero, show 143 + (r - 143) = r by omega] using z 143 le_rfl (e2 i k).1 (by omega)
  intro r l i k
  by_cases u : r < 151; · exact e3 r u i k
  have := (R_get (D := D) c1 k (by omega : r - 151 < _)).symm.trans (hR ▸ R_get (D := D') c1 k (by omega))
  rwa [sum_congr rfl fun r m => by rw [e3 r (mem_range.1 m) i k], add_left_inj, show 151 + (r - 151) = r by omega] at this
end
theorem tape_inj (h0 : cel0 v a = cel0 v a') (h : ∀ r < 177, ∀ i < 69, ((rows a t)[r]!)[i]! = ((rows a' t)[r]!)[i]!) (hj : ∀ k < 3272, a[jk k]! = a'[jk k]!)
    {r i} (l : r < 177) (k : i < 69) : a[177 * i + r]! = a'[177 * i + r]! := by
  have j : ∀ n < 3272, jk n = 177 * i + r → a[177 * i + r]! = a'[177 * i + r]! := fun n u e => e ▸ hj n u
  by_cases u : i < 32; swap
  · simpa only [row_get _ _ l k, if_neg u] using h r l i k
  have c := (row_cell t a l u).symm.trans ((evn_congr (h r l) _).trans (row_cell t a' l u))
  have d := fun w => (cel0_get (g := 32 * r + i) w).symm.trans (h0 ▸ cel0_get (v := v) (a := a') w)
  unfold jk at j
  by_cases r < 34; · exact j (32 * r + i) (by omega) (by split_ifs <;> omega)
  by_cases r = 52; · exact j (1088 + i) (by omega) (by split_ifs <;> omega)
  by_cases r < 68
  · simpa only [show (32 * r + i) % 32 = i by omega, show (32 * r + i) / 32 = r by omega, if_neg (by omega : ¬ 32 * r + i < 1088), if_neg ‹¬ r = 52›] using d (by omega)
  by_cases r < 135; · exact j (32 * (r - 33) + i) (by omega) (by split_ifs <;> omega)
  by_cases w : 143 ≤ r ∧ r < 151 ∧ i = 31; · exact j (3121 + r) (by omega) (by split_ifs <;> omega)
  simpa only [cell, if_neg ‹¬ r < 135›, if_neg w] using c
attribute [local irreducible] cel0 cel1 cel2 rows parts Core.W Core.R Core.at' Core.m2 Core.m3 Core.col expand xp xw
theorem core_eq (s) : core T v s = mk T v (symsGo 12213 s #[]) := by delta core mk cells; rfl
/-- **(Z1).** -/
theorem z1 (adj : Adj) : Z1 := fun T v pc c1 c2 pl ok hv H nd n lt => by
  have l : ∀ j < 37, pl[j]! < 1024 := fun j u => lt _ (by rw [getElem!_pos pl j (by omega)]; exact List.getElem_mem _)
  have rd := fun s : Wd 24426 => cut_reads (mk_mem (T := T) (v := v) (syms_mem 12213 s.1)) c1 c2 (syms_mem 12213 s.1) l
  have bk := fun s : Wd 24426 => back adj ok hv H (syms_mem 12213 s.1) (rd s).2.2.1
  have : Finite (Wd 24426) := .of_equiv _ (wdE _).symm
  refine ⟨.ofBijective (fun s => ⟨_, (rd s).1⟩) (Finite.injective_iff_bijective.1 fun s s' e => ?_), fun s => ?_⟩
  · obtain ⟨⟨-, r1, -, r3, r4⟩, b1, b2⟩ := And.intro (rd s) (bk s)
    obtain ⟨⟨-, q1, -, q3, q4⟩, d1, d2⟩ := And.intro (rd s') (bk s')
    simp only [Subtype.mk.injEq] at e
    simp only [e] at r1 r3 r4 b1 b2
    have h0 := cells_inj (syms_mem _ _) (syms_mem _ _) (b1.symm.trans d1)
    have hW := fun i u => (b2 i u).symm.trans (d2 i u)
    have hc := fun j u r w => (r3 j u r w).symm.trans (q3 j u r w)
    have hR := r1.symm.trans q1
    simp only [mk, show cells T v _ = cells T v _ from congrArg (fun x => cel2 T (cel1 x)) h0] at hW hc hR
    refine sym_inj (n := 12213) fun j u => ?_
    rw [← syms0 _ u, ← syms0 _ u, ← Nat.div_add_mod j 177]
    refine tape_inj h0 (rows_inj (syms_mem _ _) (syms_mem _ _) (cel2_mem T (cel1_mem (syms_mem _ _))) (s := pl.toFinset.image (· + 32)) (fun p m => ?_)
      (by rw [card_image_of_injective _ (add_left_injective 32), List.toFinset_card_of_nodup nd, n]) hR hW fun p m => ?_)
      (fun k w => (r4 k w).symm.trans (q4 k w)) (by omega) (by omega) <;> obtain ⟨q, x, rfl⟩ := mem_image.1 m <;> rw [List.mem_toFinset] at x
    · have := lt q x; omega
    · obtain ⟨i, w, rfl⟩ := List.getElem_of_mem x
      exact getElem!_pos pl i w ▸ hc i (by omega)
  · simp only [core_eq, Equiv.ofBijective_apply]
    exact view_eq (mk_mem (syms_mem _ _)) c1 c2 n l (rd s).2.1 (bk s).1 (bk s).2 (rd s).2.2.2.1
end ByteValidator.ApprovalWords
#print axioms ByteValidator.ApprovalWords.z1
