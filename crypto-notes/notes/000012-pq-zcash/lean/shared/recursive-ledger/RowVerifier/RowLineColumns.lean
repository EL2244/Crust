import RowVerifier.ColumnPath
/-! Row n of the text is a line of the log, with its columns. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle List
variable {ρ : Env} {L0 : Log TowerProofs.SqueezeOracle.In Cell} {F : Type} [Field F] [CharP F 2] [Fintype F] (e : Emb F) {c : Par} {V : ℕ → ℕ → ℕ → Tm} {ch} (o : c.ok = true) (y : c.lay = true)
attribute [local irreducible] Par.fr Par.ax arith colT nb tg
set_option maxHeartbeats 800000 in
include e o y in
theorem line {n} (g : n < c.G) (h : Ok ρ L0 (stm ch c V).zs) : let N := c.ln n; let q := run 1 (capS c V n) (msgs c V n)
    ∃ U u y0 ys yj, let r := N.rs (u :: U.map (·.1)); N.Tx L0 U u ∧ L0 (u, ce ρ u) ∧ Ln.stm r = vl ρ (R 8 (V n 0)) ∧
      N.past ((u, ce ρ u) :: U) = .inr y0 :: fl (((msgs c V n).map (pm ρ ·.1)).zip ys ++ ((jmsgs c V).map (pm ρ ·.1)).zip yj) ∧ Cv ρ (capS c V n) y0 ∧ Forall₂ (Cw ρ) q ys ∧ Forall₂ (Cw ρ) (joint c V (fronts c V)) yj ∧
      ∀ j : Fin c.s.t, N.Opn L0 r (pos c.s.d (fun k => (w (more (q.getLastD default) 0) k).v ρ) j + 2 ^ c.s.d * j) (cv20 ρ c V n j) := by
  intro N q
  have d : 0 < c.s.t ∧ c.s.t ≤ 32 ∧ c.s.d ≤ 8 := by have := (Par.el o).1; omega
  obtain ⟨y1, y2, y3, -, y5, -, -, -, -, y8, y9⟩ := of_decide_eq_true y
  simp only [stm, Ok, forall_mem_append, forall_mem_flatMap] at h
  have fn : (fronts c V)[n]? = some q := by simp [fronts, R, g, q]
  have hr := h.2 (q, n) (mem_zipIdx_iff_getElem?.2 fn)
  simp only [row, forall_mem_append] at hr
  obtain ⟨⟨⟨g1, -⟩, -⟩, cp⟩ := hr
  generalize hb : R c.s.t (posB c (more (q.getLastD default) 0)) = b at cp
  generalize hv : (b.zipIdx.flatMap fun x => top c V n x.1 x.2) = v at cp
  have lv : v.length = c.s.t * 4 := by rw [← hv, flat_len (n := 4) _ fun _ _ => top_len .., length_zipIdx, ← hb, R_len]
  have lc : (cut 8 v.length v).length = c.nc := by rw [cut_len _ _ le_rfl, lv, nb, Par.nc]; omega
  have ne := cut_ne (v := v) (by omega)
  have p1 : ∀ n, ∀ m ∈ msgs c V n, 0 < m.1.length := fun n => forall_mem_map.2 fun x m => by have := fr0 (fst_mem_of_mem_zipIdx m); rw [R_len]; omega
  have p9 : ∀ m ∈ jmsgs c V, 0 < m.1.length := forall_mem_map.2 fun x m => by rw [jl m]; rcases ax12 (fst_mem_of_mem_zipIdx m) with k | k <;> (rw [k]; omega)
  have e1 : (msgs c V n).map (fun m => (nb m.1.length, true)) = c.sf := by simp only [msgs, map_map, Function.comp_def, R_len]; exact zm (fun x : ℕ × ℕ => (nb (2 * x.1), true)) ..
  have e9 : (jmsgs c V).map (fun m => (nb m.1.length, true)) = c.sj := by rw [jmsgs, map_map, Par.sj, ← zm _ c.ax 0]; exact map_congr_left fun x m => congrArg (nb ·, true) (jl m)
  have s1 : ((msgs c V n).map fun m => nb m.1.length).sum + (1 + c.nc) = c.nr := by rw [Par.nr, ← e1, map_map, add_comm]; rfl
  have s9 : c.G + ((jmsgs c V).map fun m => nb m.1.length).sum ≤ 256 := by rw [← e9, map_map, Function.comp_def] at y2; exact y2
  have sc : ∀ i, N.sc i = if i < c.nr then tg 1 i 0 else tg 9 (n + i - c.nr) 0 := fun i => by simp only [N, Par.ln, Nat.mod_eq_of_lt y1]
  have S0 : Sc N 0 _ := fun _ _ => rfl
  obtain ⟨t, a, m, ec⟩ := ab_hc (k := 1) (c := Z) (hi := false) _ (hd c V n) ne
  have cp' := cp; rw [plainStep, ec] at cp'
  have so : Some ρ L0 (absorb 1 Z false (cut 8 v.length v) (hd c V n)).1 := by rw [ec]; exact ⟨_, .head _, X_in (cp' _ (.head _)).2 _ (.tail _ (.head _))⟩
  have bk := ab_back _ _ ne so
  have z0 : (Z.v ρ).toNat < 2 ^ 32 := (by decide : (0 : K).toNat < _)
  obtain ⟨x0, M0, E0, -, w0, -⟩ := ab (N := N) (hi := false) (.inl rfl) z0 [R 8 (V n 0)] (c.DK.map C, 0) [] (by simp) (by simp [y8]) (by simp) (take_some (hc_len ..) bk.1) (fun j l => by simp at l; rw [sc, if_pos (by simp; omega)]; rfl)
    fun z i k _ => .start (by rwa [sc, if_pos (by omega)]) (k.trans (by rw [vl, map_map]; exact congrArg (dg · 0) (map_id _)))
  obtain rfl : M0 = [] := by simpa using congrArg length w0
  obtain ⟨x1, M1, E1, n1, w1, -⟩ := ab (N := N) (.inl rfl) z0 _ (hd c V n) [(x0, ce ρ x0)] ne (hc_len ..) (show 1 + _ ≤ _ by omega) so (fun j l => by rw [sc, if_pos (by simp; omega)]; rfl)
    fun z i k _ => E0.nx (.inl rfl) (by rw [sc, if_pos (by simp [Par.nc] at *; omega)]; rfl) (show 1 < 256 by omega) z i k
  have l1 : M1.length + 1 = c.nc := by simpa [lc] using congrArg length w1
  have E2 : End ρ L0 N 1 _ x1 (capS c V n) := ⟨E1.1, E1.2.1, by
      rw [← E1.2.2.1, ec]; simp only [capS, hc, outs, R, range_succ, range_zero, Bool.false_eq_true, if_false, map_cons, map_nil, nil_append, cons_append, zipWith_cons_cons, forall_mem_cons, X2_v] at cp' ⊢
      exact D.ext (BitVec.xor_eq_zero_iff.1 cp'.1.1) (BitVec.xor_eq_zero_iff.1 cp'.2.1.1) (BitVec.xor_eq_zero_iff.1 cp'.2.2.1.1) (BitVec.xor_eq_zero_iff.1 cp'.2.2.2.1.1),
    le_rfl, by rw [E1.2.2.2.2.1, n1, lc]; rfl, show 1 + c.nc ≤ _ by omega⟩
  have ll : (M1 ++ [(x0, ce ρ x0)]).length = c.nc := by simpa using l1
  have G1 := grd _ _ (p1 n) g1
  obtain ⟨x2, U2, M2, ys, E3, f2, n2, S2, w2, F2⟩ := rn (r := (c.G - n, false) :: c.sj) (.inl rfl) _ _ _ _ E2 ll.ge (by rw [ll, e1, add_comm]; exact S0.tl.tl) (show 1 + c.nc + _ ≤ _ by omega) (fun j l => by rw [sc, if_pos (by omega), ll, add_comm c.nc]; rfl) G1.1 G1.2.1
  have nn : ∀ n, run 1 (capS c V n) (msgs c V n) ≠ [] := fun n => by rw [← length_pos_iff, run_len]; simp [msgs, Par.fr]
  have G9 := grd _ _ p9 h.1
  unfold joint at *
  generalize hj : ((fronts c V).flatMap fun x => (x.getLastD default).1.take 4 ++ [Z, Z, Z, Z]) = vj at *
  have f8 : ∀ x ∈ fronts c V, ((x.getLastD default).1.take 4 ++ [Z, Z, Z, Z]).length = 8 := forall_mem_map.2 fun k _ => by
    have := run4 (k := 1) _ (capS c V k) (p1 k) le_rfl; rw [last_ne (nn k) _ default] at this; simp only [length_append, length_take, length_cons, length_nil]; omega
  have lj : (cut 8 vj.length vj).length = c.G := by rw [cut_len _ _ le_rfl, ← hj, flat_len _ f8, fronts, R_len, nb]; omega
  obtain ⟨s, es, s2, s4⟩ := ab_drop (k := 9) (c := Z) (hi := false) n (cut 8 vj.length vj) (c.JK.map C, 0) (by omega) (by simp [y9])
  rw [plainStep, es] at G9 ⊢
  have nd : (cut 8 vj.length vj).drop n ≠ [] := by rw [← length_pos_iff, length_drop]; omega
  dsimp only at s2
  obtain ⟨x3, M3, E4, n3, w3, -⟩ := ab (N := N) (.inr rfl) z0 _ s ((x2, ce ρ x2) :: U2) nd s4 (by rw [length_drop]; omega) (G9.2.2 (by simp [jmsgs, Par.ax]) (by obtain ⟨_, _, _, k⟩ := ab_hc (k := 9) (c := Z) (hi := false) _ s nd; rw [k]; exact hc_len ..))
    (fun j l => by rw [sc, length_cons, if_neg (by omega)]; congr 1; omega) fun z i _ k => .more E3.1 E3.2.1 (by rw [sc, if_neg (by omega)]; convert i using 2; omega) (by
      have := E3.2.2.2.2.2
      rw [E3.2.2.2.2.1, TowerProofs.SqueezeOracle.part, i.1, kd_tg (by omega), kd_tg (by omega), if_neg (by omega), if_pos (by unfold tg; omega), k]
      refine Eq.trans (dg_w fun i l => ?_) E3.2.2.1
      have := E3.2.2.2.1
      rw [headD_eq_head?_getD, head?_drop, getElem?_eq_getElem (by omega), Option.getD_some, cut_w _ _ _ _ (getElem?_eq_getElem _) _ (by omega), ← hj, w, w, getD_eq_getElem?_getD, getD_eq_getElem?_getD, flat (by omega) _ _ f8, fn, Option.bind_some,
        last_ne (nn n) _ (capS c V n), getElem?_append_left (by rw [length_take]; omega), getElem?_take_of_lt (by omega)])
  have l3 : M3.length + 1 = c.G - n := by simpa [lj] using congrArg length w3
  have l4 : (M3 ++ (x2, ce ρ x2) :: U2).length + 1 = U2.length + 1 + (c.G - n) := by simp; omega
  rw [length_drop] at n3
  obtain ⟨x4, U4, M4, yj, E5, f4, -, -, w4, F4⟩ := rn (r := []) (.inr rfl) _ _ _ _ E4 (show c.nc ≤ _ by omega) (by rw [l4, e9, append_nil]; exact S2.tl) (by omega) (fun j l => by rw [sc, if_neg (by omega)]; congr 1; omega) G9.1 G9.2.1
  have er : N.rs (x4 :: U4.map (·.1)) = x0 :: (x1 :: M1.map (·.1)).reverse := by
    rw [show x4 :: U4.map (·.1) = ((x4, ce ρ x4) :: U4).map (·.1) from rfl, f4, f2, ← cons_append, ← append_assoc, ← append_assoc, map_append, Ln.rs, reverse_append, take_left' (by simp; exact l1)]; simp
  refine ⟨U4, x4, ce ρ x1, ys, yj, E5.1, E5.2.1, ?_, ?_, E2.cv, F2, F4, fun j => ?_⟩
  · rw [er]; exact (cons.inj w0).1
  · rw [w4, ← cons_append, Sc.mid (L := _ :: U2) S2 (_ :: M3) (.inr ⟨l3, rfl⟩), w2, ← cons_append, Sc.fin (L := [_]) S0.tl l1 l1.ge, if_pos (by exact l1), Ln.past0 [_] (show 1 ≤ c.nc by omega)]; simp [fl]
  · have j2 : j / 2 < c.nc := by unfold Par.nc; omega
    generalize hp : pos c.s.d _ j = p
    have dv : (p + 2 ^ c.s.d * j : ℕ) / 2 ^ c.s.d = j := by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt p.2, Nat.zero_add]
    obtain ⟨B, eB⟩ : ∃ B, (cut 8 v.length v)[j.1 / 2]? = some B := ⟨_, getElem?_eq_getElem (by omega)⟩
    obtain ⟨z, ez, wz⟩ := Option.map_eq_some_iff.1 ((getElem?_map ..).symm.trans ((congrArg (·[j.1 / 2]?) w1).trans ((getElem?_map ..).trans (congrArg _ eB))))
    have tw : ∀ i < 4, w B (4 * (j % 2) + i) = w (top c V n (posB c (more (q.getLastD default) 0) j) j) (0 + i) := fun i l => by
      rw [cut_w _ _ _ _ eB _ (by omega), show 8 * (j.1 / 2) + (4 * (j.1 % 2) + i) = 4 * j.1 + i by omega, ← hv, w, w, getD_eq_getElem?_getD, getD_eq_getElem?_getD, flat l _ _ fun _ _ => top_len .., ← hb]; simp [R]
    have pa := path e o (L0 := L0) (V := V) (n := n) (j := j) (p := p) (fun i l => hp ▸ e.posB_v ρ (by omega) _ j l) ⟨_, w_mem (by rw [top_len]; omega), tw 0 (by omega) ▸ bk.2 B (mem_of_getElem? eB) _ (by omega)⟩
    obtain ⟨i, li, iz⟩ : ∃ i ≤ c.nc, Is z (N.sc i) := ll ▸ E1.1.all z (by rw [map_append, ← cons_append]; exact mem_append_left _ (mem_reverse.1 (mem_of_getElem? ez)))
    rw [sc, if_pos (by omega)] at iz
    obtain ⟨k, m, f, r, eh, u⟩ := rt_hd (p + 2 ^ c.s.d * j) c.s.d
    rw [dv] at eh
    refine ⟨z, by rw [er]; show _[1 + _ / _ / 2]? = _; rw [dv, add_comm, getElem?_cons_succ, ez], _, congrArg head? eh, by rw [iz.1]; simp only [tg]; omega, ?_⟩
    rw [TowerProofs.SqueezeOracle.part, iz.1, kd_tg (by omega), kd_tg (by omega), if_neg (by omega), show tg k m j % 2 = j.1 % 2 by unfold tg; omega]
    have dl : ∀ {a b : Dg}, a.l = b.l → a = b := fun h => by simp only [D.l, cons.injEq] at h; exact D.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1
    have := append_inj wz rfl
    rw [dl this.1, dl this.2, ← dg_w tw] at *
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] at pa ⊢ <;> exact pa
#print axioms line
end CompiledCircuits.BlakeRowVerifier
