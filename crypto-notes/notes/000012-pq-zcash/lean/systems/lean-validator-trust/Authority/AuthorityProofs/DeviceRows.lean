import Authority.AuthorityProofs.DeviceTop
import Authority.AuthorityProofs.ApprovalPlaces
import Authority.AuthorityProofs.KeyPairWires
import Validator.ValidatorProofs.LeafDecode
/-! On any port, coins and free bytes, expand's strings meet the approval's algebraic rows; by Z1 so do the core's. -/
open Finset Polynomial ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.ApprovalWords
attribute [local irreducible] tab ByteValidator.sum ByteValidator.prod WT lagWith lagDen la S8 sy Xt lagx wts dot dotAt symsGo kws lagv ubs wbs ths des ApTab.words apPlaces
theorem sym_skip {a : Str} (b) {n} (h : a.length = n) (o) : sym (a ++ b) (n + o) = sym b o := by rw [sym, sym, ← sl_drop, List.drop_left' h]
theorem lg32 {g} (h : g < 32) (x) : Lg wt 32 g x = el 5 g x := pd_eq (pd_lg (n := 32) (by decide) h PD.id') (pd_el 5 g) (range 32) (fun p m => by
  have := mem_range.1 m
  exact ⟨by omega, by rw [lg_at (by decide) h this, el_at (by omega) 5 (by omega)]⟩) (by simp) x
theorem Gam_get {c : Str} (h : c.length = 416) (t) {i} (l : i < 176) : (Gam c)[i]! = sym (c ++ t) (2 * i) := by
  rw [Gam, tab_get _ (by omega), if_pos l, sym, sl, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]; simp
theorem rs_app {c : Str} (h : c.length = 416) (t) : rs (c ++ t) = rs c := tab_congr fun s l => by
  have : phi _ = phi _ := ckw_app (s := c.drop 352) t (i := s) (by simp; omega)
  rw [List.drop_append_of_le_length (by omega), this]
theorem msg2_read {m : Str} (h : m.length = 32) (R p : V) (t) : let s := m ++ (msg2 R p ++ t)
    (∀ i < 1794, R[i]! ∈ Sub 16 → sym s (32 + 2 * i) = R[i]!) ∧ (∀ i < 136, kw s (225 + i) = p[i]!) ∧ (∀ i < 4, kw s (361 + i) = up p i 0 2 ∧ kw s (365 + i) = up p i 2 16) ∧
    ∀ z < 7, kw s (369 + z) = (∑ i ∈ range 4, (lag (wt z) 4)[i]! * up p i 0 2) * ∑ i ∈ range 4, (lag (wt z) 4)[i]! * up p i 2 16 := by
  intro s
  have e : s = _ := congrArg (m ++ ·) ((List.append_assoc ..).trans ((List.append_assoc ..).trans ((List.append_assoc ..).trans (List.append_assoc ..))))
  have k := fun i => (congrArg (kw · (225 + i)) e).trans ((ckw_skip _ (n := 2) h _).trans (ckw_skip _ (n := 225) (by simp [ubs_len]) i))
  have k1 := fun i => (k (136 + i)).trans (ckw_skip _ (wbs_len ..) i)
  have k2 := fun i => (k1 (4 + i)).trans (ckw_skip _ (wbs_len ..) i)
  have k3 := fun i => (k2 (4 + i)).trans (ckw_skip _ (wbs_len ..) i)
  simp only [← add_assoc, Nat.reduceAdd] at k1 k2 k3
  refine ⟨fun i l u => (sym_skip _ h _).trans (by simp only [msg2, List.append_assoc]; exact sym_ubs _ l u), fun i l => (k i).trans (ckw_wbs _ l),
    fun i l => ⟨by rw [k1, ckw_wbs _ l, tab_get _ l], by rw [k2, ckw_wbs _ l, tab_get _ l]⟩, fun z l => ?_⟩
  rw [k3, ckw_wbs _ l, dot_eq, dot_eq, WT_get (by omega)]
  congr 1 <;> exact sum_congr rfl fun i u => by rw [tab_get _ (mem_range.1 u)]
theorem xc_spec {G R y : V} (w W : V) (hG : ∀ i : ℕ, G[i]! ∈ Sub 16) (hR : ∀ i : ℕ, R[i]! ∈ Sub 16) (hy : ∀ i : ℕ, y[i]! ∈ Sub 16) {z} (l : z < 2 ^ 16) :
    let d := xc G w R W y z; (∀ r < 177, d[r]! ∈ Sub 16) ∧ pkF (d[·]!) 143 = ev 101 (W[·]!) (wt z) + foldF w (wt z) (d[·]!) ∧
    ∀ e < 26, d[151 + e]! = ev 69 (R[26 * · + e]!) (wt z) + ∑ r ∈ range 151, G[e + r]! * d[r]! := by
  unfold xc
  extract_lets N m d D
  have a : ∀ r < 151, D[r]! = d[r]! := fun r k => by rw [tab_get _ (by omega), if_pos k]
  have b : ∀ r : ℕ, d[r]! ∈ Sub 16 := tab_mem fun _ _ => by split; exacts [hy _, sy_mem _]
  have c : ∀ e < 26, D[151 + e]! = ev 69 (R[26 * · + e]!) (wt z) + ∑ r ∈ range 151, G[e + r]! * D[r]! := fun e k => by
    rw [tab_get _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left, mix, sum_eq, sum_eq]
    congr 1 <;> refine sum_congr rfl fun i u => ?_ <;> have := mem_range.1 u
    exacts [by rw [Xt_get _ _ (by omega), one_mul, WT_get l], by rw [a i this]]
  refine ⟨fun r k => ?_, ?_, c⟩
  · by_cases u : r < 151; · exact a r u ▸ b r
    rw [show r = 151 + (r - 151) by omega, c _ (by omega)]
    exact add_mem (sum_mem fun _ _ => mul_mem (hR _) (X_mem ..)) (sum_mem fun r u => mul_mem (hG _) (a r (mem_range.1 u) ▸ b r))
  · rw [← dot_ev (by decide) l, ← fold_eq w l (y := y) fun r k => by rw [a r (by omega), tab_get _ (by omega), if_pos k], ← phi_inv (_ + _), phi_syms, pkF, sum_range]
    exact sum_congr rfl fun i _ => by
      rw [a _ (by omega), tab_get _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]; rfl
theorem expand_alg (T : ApTab) {pc as m c1 c2 c3 : Str} (g : ℕ) (s : Str) {salt : ℕ → Str} (t : ℕ → Str)
    (h : [pc, as, m, c1, c2, c3].map List.length = [112, 180, 32, 416, 816, 222]) (hs : ∀ q, (salt q).length = 32) :
    let W := T.words as m g (c1 ++ c2 ++ c3); let y := expand T pc c1 c2 (apPlaces c3) s
    ApAlg (W.a2[·]!) W.p5 (pc ++ t 0) (m ++ (y.1 ++ t 1)) (m ++ (y.2.1 ++ t 2)) fun q => salt q ++ (y.2.2[q]! ++ t 3) := by
  simp only [List.map, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  have l : (c1 ++ c2).length = 1232 := by simp [h4, h5]
  have P := pieces T g (as := as) (m := m) (ac := c1 ++ c2 ++ c3) ⟨h2, h3, by simp [h4, h5, h6]⟩
  obtain ⟨n, -, lt⟩ := places_ok c3
  simp only [List.take_left' l, List.drop_left' l, List.drop_left' h4, rs_app h4] at P
  unfold expand
  extract_lets W R y c w p V G Y
  obtain ⟨p1, p2, p3, p4⟩ := P
  obtain ⟨r1, r2, r3, r4⟩ := msg2_read h3 R p (t 1)
  have m3 : ∀ i < 101, kw (m ++ (Y.2.1 ++ t 2)) i = V[i]! := fun i u => (ckw_skip _ (n := 2) h3 _).trans (ckw_wbs _ u)
  have u : ∀ s < 4, ∀ o n (f : ℕ → ℕ), o + n ≤ 34 → (∀ j < n, jq (o + j) = f j) → ∑ j ∈ range n, kw (m ++ (Y.1 ++ t 1)) (225 + o + 34 * s + j) ^ 2 ^ f j = up p s o n :=
    fun s k o n f a b => by
      rw [up, sum_eq]; exact sum_congr rfl fun j x => by
        have := mem_range.1 x; rw [frob_eq, b j this, ← r2 _ (by omega), show 225 + o + 34 * s + j = 225 + (34 * s + (o + j)) by omega]
  refine ⟨fun s k => ?_, fun s k => ?_, fun s k => ?_, fun z k => ?_, ?_, fun q k e a => ?_⟩
  · rw [(r3 s k).1, u s k 0 2 _ (by decide) (by decide), CharTwo.add_self_eq_zero]
  · rw [(r3 s k).2, u s k 2 16 (·) (by decide) (by decide), CharTwo.add_self_eq_zero]
  · have δ : ∀ f : ℕ → F, ∑ i ∈ range 4, (lag (wt s) 4)[i]! * f i = f s := fun f => by
      have := fun i (x : i < 4) => (lag_get' (wt s) x).trans ((by unfold Lg; congr : _ = Lg wt 4 i (wt s)).trans (lg_at (by decide) x k))
      rw [sum_eq_single_of_mem s (mem_range.2 k) fun i x b => by rw [this i (mem_range.1 x), if_neg b, zero_mul], this s k, if_pos rfl, one_mul]
    have b : ∀ o n, o + n ≤ 18 ∨ 18 < o ∧ o + n ≤ 34 → up (xp0 y) s o n = up p s o n := fun o n x => up_congr fun j _ => by
      simp only [p, xp]; rw [tab_get _ (by omega), if_neg (by omega)]
    rw [r4 s (by omega), δ, δ, u s k 18 16 (·) (by decide) (by decide), show up p s 18 16 = p[34 * s + 18]! + up p s 19 15 from
      split18 fun q => p[34 * s + q]!.frob (jq q), show p[34 * s + 18]! = _ from (tab_get _ (by omega)).trans (if_pos (by omega)),
      show (34 * s + 18) / 34 = s by omega, b 19 15 (by omega), b 0 2 (by omega), b 2 16 (by omega), sum_eq, sum_congr (s₁ := range 7) (f := fun i => W.a2[_]! * _) rfl fun i x => by
        have := mem_range.1 x; rw [add_assoc, p2 _ (by omega), rhos_get _ (rs_size _) k this, ckw_app _ (by omega), ← kws_get pc this]]
    linear_combination (norm := ring_nf) CharTwo.two_eq_zero (R := F) * (up p s 19 15 + up p s 0 2 * up p s 2 16 + ∑ i ∈ range 7, rho (rs c1)[s]! i * (kws pc 7)[i]!)
  · rw [r4 z k, CharTwo.add_eq_zero]
    congr 1 <;> exact sum_congr rfl fun i x => by simp only [r3 i (mem_range.1 x), Y]
  · rw [m3 31 (by decide), show V[31]! = w.2 + dot _ p 136 from tab_get _ (by decide), p1, dot_eq, add_assoc, CharTwo.add_eq_zero]
    exact congrArg _ (sum_congr rfl fun i x => by rw [p3 i (mem_range.1 x), r2 i (mem_range.1 x)])
  have q1 : (apPlaces c3).getD q 0 = (apPlaces c3)[q] := List.getD_eq_getElem _ _ (by omega)
  have := lt _ (List.getElem_mem (by omega : q < _))
  obtain ⟨d1, d2, d3⟩ := xc_spec w.1 V (G := G) (tab_mem fun _ _ => by split; exacts [sy_mem _, zero_mem _]) (syms_mem 1794 s)
    (tab_mem (n := 143) fun r _ => syms_mem 5291 (s.drop 7300) (143 * q + r)) (by omega : (apPlaces c3)[q] + 32 < _)
  generalize hd : xc G _ _ _ _ _ = d at d1 d2 d3
  have rd : ∀ r < 177, sym (salt q ++ (Y.2.2[q]! ++ t 3)) (32 + 2 * r) = d[r]! := fun r x => by
    rw [sym_skip _ (hs q), getElem!_pos _ q (by simp [Y]; omega)]
    simp only [Y, List.getElem_map, List.getElem_zipIdx, zero_add]
    exact hd ▸ sym_ubs _ x (hd ▸ d1 r x)
  obtain ⟨p4, p5⟩ := p4 q k
  obtain ⟨p5, p6⟩ := p5 e a
  rw [sum_eq_single_of_mem q (mem_range.2 k) fun j x b => sum_eq_zero fun r z => by rw [p5 j (mem_range.1 x) r (mem_range.1 z), if_pos b, mul_zero],
    sum_eq_single_of_mem e (mem_range.2 a) fun j x b => sum_eq_zero fun r z => by
      rw [p6 j (mem_range.1 x) r (by have := mem_range.1 z; split at this <;> omega), if_neg b, mul_zero],
    sum_congr (s₁ := range 151) rfl fun r x => by rw [rd r (by have := mem_range.1 x; omega), p5 q k r (mem_range.1 x), if_neg (not_not.2 rfl)],
    sum_congr (s₁ := range (ite _ _ _)) rfl fun r z => by rw [p6 e a r (by have := mem_range.1 z; split at this <;> omega), if_pos rfl], CharTwo.add_eq_zero, q1]
  unfold apOwn apMsg syms
  split
  · simp only [mul_sum, sum_mul]
    rw [sum_comm (s := range 151), sum_comm (s := range 69), ← sum_add_distrib]
    refine sum_congr rfl fun j x => ?_
    have := mem_range.1 x
    rw [show 334 + 16 * e + 2 * j = 32 + 2 * (151 + (8 * e + j)) by omega, rd _ (by omega), d3 _ (by omega), ev, mul_add, mul_sum, mul_sum, add_comm]
    congr 1 <;> refine sum_congr rfl fun i z => ?_ <;> have := mem_range.1 z
    · rw [Gam_get h4 c2 (by omega)]; ring
    · rw [show 32 + 52 * i + 16 * e + 2 * j = 32 + 2 * (26 * i + (8 * e + j)) by omega, r1 _ (by omega) (syms_mem ..), mul_assoc]
  · have b : ∀ o ≤ 143, ∑ j ∈ range 8, KA[j]! * sym (salt q ++ (Y.2.2[q]! ++ t 3)) (32 + 2 * o + 2 * j) = pkF (d[·]!) o := fun o x =>
      sum_congr rfl fun j z => by have := mem_range.1 z; rw [add_assoc, ← mul_add, rd _ (by omega), mul_comm]
    beta_reduce
    rw [b 143 le_rfl, b 135 (by decide), d2, p4, q1, foldF, add_assoc, add_right_comm, CharTwo.add_self_eq_zero, zero_add, add_comm, show 151 = 135 + 16 from rfl,
      sum_range_add _ 135, sum_eq_zero (s := range 16) fun j _ => by rw [if_neg (by omega), mul_zero], add_zero]
    congr 1 <;> refine sum_congr rfl fun i z => ?_ <;> have := mem_range.1 z
    · rw [if_pos this, mul_comm]; exact congrArg _ (sum_congr rfl fun j x => by rw [lg32 (mem_range.1 x)])
    · rw [m3 i this]
/-- The honest device's strings meet the rows, at all coins. -/
theorem core_alg {T : ApTab} {hm z k as m c1 c2 c3 : Str} (ts : T.test hm) (g : ℕ) (s : ByteValidator.Wd 24426) {salt : ℕ → Str} (t : ℕ → Str)
    (h : [z, k, as, m, c1, c2, c3].map List.length = [32, 32, 180, 32, 416, 816, 222]) (hs : ∀ q, (salt q).length = 32) :
    let W := T.words as m g (c1 ++ c2 ++ c3); let D := core T (T.wires z k).toList s.1
    ApAlg (W.a2[·]!) W.p5 (lk hm k (vk z) ++ t 0) (m ++ (D.m2 c1 ++ t 1)) (m ++ (D.m3 c1 c2 ++ t 2)) fun q => salt q ++ (((apPlaces c3).map D.col)[q]! ++ t 3) := by
  obtain ⟨a, h⟩ := List.cons.inj h
  obtain ⟨b, h⟩ := List.cons.inj h
  have w := wires_holds ts a b
  obtain ⟨e, x⟩ := z1' T _ _ c1 c2 _ (test_ok ts).1 (by rw [Array.length_toList, w.1]; decide) w.2 (places_ok c3).2.1 (places_ok c3).1 (places_ok c3).2.2
  have := expand_alg T (pc := lk hm k (vk z)) g (e s).1 t (congrArg₂ _ (flat_len (fun _ => bytes_len _) 7) h) hs
  rwa [← x s] at this
end ByteValidator.ApprovalWords
#print axioms ByteValidator.ApprovalWords.core_alg
#print axioms ByteValidator.ApprovalWords.expand_alg
