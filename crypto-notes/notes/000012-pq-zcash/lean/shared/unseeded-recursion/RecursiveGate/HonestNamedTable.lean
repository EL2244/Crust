import RecursiveGate.HonestTrees
/-! The honest log: full honest trees under the roots of an accepted run make the committed table THE named one. -/
open Finset Classical
open Polynomial hiding roots
set_option linter.deprecated false
set_option linter.ambiguousOpen false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep SeededPinCounts
open HiddenFolds (ek ptE xw cmb_ev)
open ChildLayoutSteps (Cell)
variable {α β γ : Type} (G : Sg)
/-- the run of p on G from segment j: its words W, unread words b, the roots to come -/
def Tc : IOP (List K) Cell (List K) α → List K → List K → ℕ → List Rows.D → α → Prop
  | .ret x, _, _, _, _, a => x = a
  | .rej, _, _, _, _, _ => False
  | .send n k, W, b, j, ρ, a => Tc (k (b.take n)) W (b.drop n) j ρ a
  | .commit _ k, W, b, j, ρ, a => ∃ d ρ', ρ = d :: ρ' ∧ (j < G.length → d = w4 W 0) ∧ Tc k W (b.drop 4) j ρ' a
  | .coin _ k, W, _, j, ρ, a => ∃ c V, G[j]? = some (W, c) ∧ Tc (k c) V V (j + 1) ρ a
  | .read _ _ k, W, b, j, ρ, a => ∃ s, Tc (k s) W b j ρ a
/-- n coins on every path -/
def Cnt : IP (List K) Cell α → ℕ → Prop
  | .ret _, n => n = 0
  | .rej, _ => True
  | .send _ k, n => ∀ m, Cnt (k m) n
  | .coin _ k, n => ∃ m, n = m + 1 ∧ ∀ c, Cnt (k c) m
theorem Cnt.bind {p : IP (List K) Cell α} {f : α → IP (List K) Cell β} {m} (g : ∀ x, Cnt (f x) m) : ∀ {n}, Cnt p n → Cnt (p.bind f) (m + n) := by
  induction p with
  | ret => rintro _ rfl; exact g _
  | rej => exact id
  | send _ _ i => exact fun h m => i m (h m)
  | coin _ _ i => rintro _ ⟨_, rfl, h⟩; exact ⟨_, rfl, fun c => i c (h c)⟩
theorem cn_ret (x : α) : Cnt (.ret x) 0 := rfl
theorem cnt_chal {π : Cell → Option β} {k : β → IP (List K) Cell α} {m} (h : ∀ y, Cnt (k y) m) : Cnt (IP.chal π k) (m + 1) := fun _ => ⟨m, rfl, fun c => by dsimp only; split; exacts [trivial, h _]⟩
theorem cnt_sr (π) : ∀ n c l, Cnt (sr dE π n c l) n
  | 0, _, _ => rfl
  | n + 1, _, _ => fun _ => cnt_chal fun _ => (congrArg _ (Nat.zero_add n)).mp (Cnt.bind (fun _ => cn_ret _) (cnt_sr π n _ _))
theorem cn_er (π) : ∀ r c l, Cnt (er dE π r c l) r.length
  | [], _, _ => rfl
  | _ :: r, _, _ => fun _ => cnt_chal fun _ => (congrArg _ (Nat.zero_add r.length)).mp (Cnt.bind (fun _ => cn_ret _) (cn_er π r _ _))
theorem cn_front (N : Fr FF Cell) (e : N.r6.length = 6) (x) : Cnt (N.front dE x) (19 + N.nb + 2 * N.zk.toNat + 1) := by
  have z : ∀ n c l, Cnt (N.zr dE n c l) N.zk.toNat := fun n c l => by unfold Fr.zr; cases N.zk; exacts [rfl, fun _ => cnt_chal fun _ => rfl]
  refine cnt_chal fun p _ => ?_
  rw [show 19 + N.nb + 2 * N.zk.toNat = 0 + 1 + N.zk.toNat + 8 + 1 + N.zk.toNat + (N.r6 ++ OracleLayers.kr p (N.nb + 2)).length + 1 by rw [List.length_append, OracleLayers.kr_len, e]; omega]
  exact cnt_chal fun _ => Cnt.bind (fun _ => Cnt.bind (fun _ _ => cnt_chal fun _ => Cnt.bind (fun _ => Cnt.bind (fun _ _ => cnt_chal fun _ => cn_ret _) (z ..)) (cnt_sr ..)) (z ..)) (cn_er ..)
theorem bat (p : IP (List K) Cell α) (f : α → IP (List K) Cell β) (k : β → IOP (List K) Cell (List K) γ) : (p.bind f).andThen k = p.andThen fun a => (f a).andThen k := by induction p <;> simp only [IP.bind, IP.andThen, *]
variable {G} {W b : List K} {j : ℕ} {ρ : List Rows.D} {a : α}
theorem gd {y} (e : G[j]? = some y) : G.getD j default = y := by rw [List.getD_eq_getElem?_getD, e]; rfl
theorem tc_cn {p : IP (List K) Cell β} {f} : ∀ {n W b j}, Cnt p n → Tc G (p.andThen f) W b j ρ a → (0 < n → ∃ c, G[j]? = some (W, c)) ∧ ∃ x V d, Tc G (f x) V d (j + n) ρ a := by
  induction p with
  | ret => rintro _ _ _ _ rfl h; exact ⟨nofun, _, _, _, h⟩
  | rej => exact fun _ h => h.elim
  | send _ _ i => exact fun c h => i _ (c _) h
  | coin _ _ i => rintro _ _ _ _ ⟨_, rfl, c⟩ ⟨y, V, e, h⟩; exact ⟨fun _ => ⟨y, e⟩, by rw [add_comm _ 1, ← add_assoc]; exact (i _ (c y) h).2⟩
theorem tc_chal {π : Cell → Option γ} {k : γ → IP (List K) Cell β} {f} (h : Tc G ((IP.chal π k).andThen f) W b j ρ a) : ∃ c y V, G[j]? = some (W, c) ∧ π c = some y ∧ Tc G ((k y).andThen f) V V (j + 1) ρ a := by
  obtain ⟨c, V, e, h⟩ := h; dsimp only at h; split at h; exacts [h.elim, ⟨c, _, V, e, ‹_›, h⟩]
theorem tc_s {n} {k : List K → IP (List K) Cell β} {f} (h : Tc G ((IP.send n k).andThen f) W b j ρ a) : Tc G ((k (b.take n)).andThen f) W (b.drop n) j ρ a := h
theorem tc_sr : ∀ n {c l f W b j}, Tc G ((sr dE ch n c l).andThen f) W b j ρ a → ∃ o V d, o.1 = cns G j n ∧ Tc G (f o) V d (j + n) ρ a
  | 0, _, _, _, _, _, _, h => ⟨_, _, _, rfl, h⟩
  | n + 1, _, _, _, _, _, j, h => by
    rw [sr] at h; obtain ⟨c, y, V, e, ⟨⟩, h⟩ := tc_chal (tc_s h); rw [bat] at h; obtain ⟨o, V, d, u, h⟩ := tc_sr n h
    refine ⟨_, V, d, ?_, by rw [add_comm n, ← add_assoc]; exact h⟩
    simp only [u, cns, Rn, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, add_zero, cn, gd e, add_assoc, add_comm 1]
theorem tc_end {p : IOP (List K) Cell (List K) β} {x} : ∀ {W b j ρ}, Tc G (p.bind fun _ => .ret x) W b j ρ a → x = a := by
  induction p with
  | ret => exact id
  | rej => exact False.elim
  | send _ _ i => exact i _
  | commit _ _ i => exact fun ⟨_, _, _, _, h⟩ => i h
  | coin _ _ i => exact fun ⟨_, _, _, h⟩ => i _ h
  | read _ _ _ i => exact fun ⟨_, h⟩ => i _ h
theorem tc_rd {l} : ∀ t {x k}, Tc G (readF l t x k) W b j ρ a → ∃ c, Tc G (k c) W b j ρ a
  | 0, _, _, h => ⟨_, h⟩
  | t + 1, _, _, ⟨_, h⟩ => let ⟨_, h⟩ := tc_rd t h; ⟨_, h⟩
theorem tc_z3 {s : Shp} {mb c f} (t : Tc G (((s.builtIop mb).z3 c).andThen f) W b j ρ a) : ∃ y V d, y.1 = (if s.zk then cn G j else 1) ∧ Tc G (f y) V d (j + s.zk.toNat) ρ a := by
  unfold NarrowIop.z3 at t; by_cases z : s.zk
  · rw [if_pos z] at t ⊢; obtain ⟨c, _, _, e, ⟨⟩, t⟩ := tc_chal (tc_s t); rw [show s.zk.toNat = 1 by rw [z]; rfl]; exact ⟨(el c 0, _), _, _, by rw [cn, gd e], t⟩
  · rw [if_neg z] at t ⊢; rw [show s.zk.toNat = 0 by simp [z]]; exact ⟨(1, _), _, _, rfl, t⟩
/-- output and roots of the narrow verifier, read off G -/
theorem vu_read {s : Shp} {kl F h} {o : Ov} (f : Hw.Of h s G) (t : Tc G (s.VU kl F) W b 0 ρ o) :
    (∃ r, ρ = h.r0 :: h.r1 :: r) ∧ o.1.2 = h.e ∧ o.2.1 = [Rn s.k0 (dE h.rr), [dE h.l3 0]] ∧ (∀ j : Fin (s.r + 1), o.2.2.1 j = (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0))) ∧ o.2.2.2 = h.g := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := f
  simp only [Shp.VU, NarrowIop.VK, NarrowIop.opnK, ask, IOP.bind, then_bind, readF_bind, bind3, bat] at t
  obtain ⟨_, V, -, d, _, rfl, e0, t⟩ := t
  rw [Tc] at t
  obtain ⟨e, _, _, _, t⟩ := tc_cn (cn_front _ r6_ok.1 _) t; obtain ⟨_, e⟩ := e (by omega)
  obtain ⟨q, _, _, u, t⟩ := tc_sr _ t
  rw [show 0 + 1 + (19 + s.nb + 2 * s.zk.toNat + 1) = 21 + s.nb + 2 * s.zk.toNat by omega] at t u
  generalize 21 + s.nb + 2 * s.zk.toNat = c at *
  obtain ⟨y, _, _, v, t⟩ := tc_z3 t; rw [← f5] at v; rw [IP.andThen] at t
  obtain ⟨_, _, rfl, e1, t⟩ := t
  obtain ⟨_, _, _, e2, ⟨⟩, t⟩ := tc_chal t
  have t := tc_s t; rw [IP.andThen] at t
  obtain ⟨_, _, _, e3, -, t⟩ := tc_chal t
  rw [IP.andThen] at t
  obtain ⟨_, t⟩ := tc_rd _ t
  cases tc_end t
  rw [gd e] at f1 f3; rw [gd e2] at f2 f6; rw [gd e3] at f7
  exact ⟨⟨_, by rw [f1, f2, e0 (List.getElem?_eq_some_iff.1 e).1, e1 (List.getElem?_eq_some_iff.1 e2).1]⟩, f3.symm, by rw [f4, ← u, ← v], fun j => by
    rw [f6 _ (by omega), f6 _ (by omega)]; simp only [Fin.ofNat_val_eq_self], f7.symm⟩
section
variable {N : WholeMessageStep.Lay} {x : N.X} {C : Log Wi Cell} (one : ∀ i, N.cm x (i + 1) = true → N.en x i = true)
include one
theorem seg_one {i s o c} (g : N.Seg C x i s o c) : N.cm x (i + o.length - 1) = true → o.length = 1 := by
  induction g with
  | last => exact fun _ => rfl
  | @more i _ _ _ o _ _ e _ _ ih => intro h; rw [List.length_cons, show i + (o.length + 1) - 1 = i + 1 + o.length - 1 by omega] at h; rw [ih h] at h; rw [one i h] at e; cases e
theorem acc2 (np : ∀ e, C e → dg e ≠ N.key) {p : IOP (List K) Cell (List K) α} {i s o b r f} (h : N.Ex C x p i s o b r f G a) : ∀ L F, L.length = i → (N.st x L).2 = [] → r = roots ((N.st x L).1 ++ seg f o) → (∀ z, N.Lk x i s z → N.Tx C x L z) →
    ∃ suf, (N.fmt.Acc C x (norm p b) ((N.st x L).1 ++ seg f o) suf a ∧ coins suf = G.map (·.2)) ∧ Tc (F ++ G) p (wds o) b F.length ((roots suf).map fun z => w4 (ms z) 4) a ∧ (G ≠ [] → f = true → o.length = 1) := by
  induction h with
  | ret => exact fun _ _ _ _ _ _ => ⟨[], ⟨.ret, rfl⟩, rfl, fun n => (n rfl).elim⟩
  | send _ ih => exact ih
  | @commit n k i s z o b r G a _ ih =>
    intro L F l e q t
    obtain ⟨suf, u, v, w⟩ := ih L F l e (by simp [q, seg, roots_append, roots]) t
    refine ⟨_, ⟨.commit (r := z) (by simpa [seg] using u.1), u.2⟩, ⟨_, _, rfl, fun y => ?_, v⟩, nofun⟩
    cases List.length_eq_zero_iff.1 (Nat.succ.inj (w (by rintro rfl; simp at y) rfl)); simp [wds, w4, Rows.D.of]
  | @coin n k i s o b r G a c o' g _ ih =>
    intro L F l e q t
    obtain ⟨L', z, a1, a2, a4, a5, a6, a7⟩ := g.tx np L l t
    have y := seg_one one g
    rw [e, List.nil_append] at a6
    rw [← a4, Nat.add_sub_cancel] at q y ⊢
    have s1 : N.st x ((z, c) :: L') = ((N.st x L).1 ++ seg (N.cm x L'.length) o ++ [.coin c], []) := by rw [Lay.st, if_pos a7, a5, a6]
    obtain ⟨suf, u, v, -⟩ := ih ((z, c) :: L') (F ++ [(wds o, c)]) a4 (by rw [s1]) (by rw [s1, q]; simp [seg, roots_append, roots]) fun u v => .more a1 a2 v.1 (np _ a2)
    rw [s1] at u
    exact ⟨_, ⟨.coin ⟨L', a1, by rw [a5, a6]⟩ a2 (.send u.1), congrArg (c :: ·) u.2⟩, ⟨c, _, by simp, by simpa [roots] using v⟩, fun _ => y⟩
  | read m o _ ih => exact fun L F a b c t => (ih L F a b c t).imp fun _ k => ⟨⟨.read (c ▸ m) o k.1.1, k.1.2⟩, ⟨_, k.2.1⟩, k.2.2⟩
end
theorem enc_eq (n t X) : enc n t X = ∑ i ∈ range n, xw (ptE X) i * ek (t i) := cmb_ev ..
theorem iF3 (x y z : K) : iF ⟨x, y, z⟩ = ek x + ek y * yF + ek z * yF ^ 2 := rfl
theorem gt {n i} (c : List K) (h : i < n) : (c.take n).getD i 0 = c.getD i 0 := by simp [h]
/-- honest columns at every place: the table decodes -/
theorem tb_of {s : Shp} {kl h t t1 L0 L1} {u v : Tab (List K)} {U} {o : Ov} (k : s.ok) (c : Cols s h t t1 L0 L1) (hu : ∀ X < s.t0 * 2 ^ s.d0, u X = some ((L0 X).take (s.ns + s.R + 3 * s.zk.toNat)))
    (hv : ∀ X < s.t1 * 2 ^ s.d1, v X = some ((L1 X).take (3 * 2 ^ s.kk))) (l : s.R ≤ 2 ^ s.k0)
    (e : o.1.2 = h.e ∧ o.2.1 = [Rn s.k0 (dE h.rr), [dE h.l3 0]] ∧ (∀ j : Fin (s.r + 1), o.2.2.1 j = (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0))) ∧ o.2.2.2 = h.g) : s.Tb kl (u :: v :: U) o (tbv s t) := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  let f : ℕ → ℕ → FF := fun ρ => trunc (2 ^ s.kk * (2 ^ s.mm * s.H)) fun i => if ρ = 0 then (if s.zk then iF ⟨t s.R i, t (s.R + 1) i, t (s.R + 2) i⟩ else 0) else trunc s.R (fun a => ek (t a i)) (ρ - 1)
  have un : ∀ X < s.t0 * 2 ^ s.d0, ∀ a < s.R + 3 * s.zk.toNat, s.un h.e ((L0 X).take (s.ns + s.R + 3 * s.zk.toNat)) a = ∑ i ∈ range (2 ^ s.kk * (2 ^ s.mm * s.H)), xw (ptE X) i * ek (t a i) := fun X m a n => by
    rw [← enc_eq, ← c.c0 X m a n, Shp.un, Shp.un, gt _ (by omega)]; exact congrArg _ (sum_congr rfl fun i m => by rw [gt _ (by have := mem_range.1 m; omega)])
  have ev : ∀ X < s.t0 * 2 ^ s.d0, ∀ ρ, ∑ i ∈ range (2 ^ s.kk * (2 ^ s.mm * s.H)), xw (ptE X) i * f ρ i = s.dc h.e ((L0 X).take (s.ns + s.R + 3 * s.zk.toNat)) ρ := fun X m ρ => by
    rw [sum_congr rfl fun i m => by rw [show f ρ i = _ from if_pos (mem_range.1 m)], Shp.dc]; unfold TowerProofs.trunc; split_ifs with p z z
    · have : s.zk.toNat = 1 := by rw [z]; rfl
      rw [sum_range_succ, sum_range_succ, sum_range_one, un X m _ (by omega), un X m _ (by omega), un X m _ (by omega)]; simp only [iF3, mul_sum, ← sum_add_distrib, add_zero]; exact sum_congr rfl fun _ _ => by ring
    · simp
    · rw [un X m _ (by omega)]
    · simp
  have ag : ∀ x, x ∈ (s.builtIop fun q r => mbL (kl q r)).Ag (2 ^ s.k0 + 1) (fun x => (u x).map (s.dc h.e)) f := fun x =>
    mem_filter.2 ⟨mem_univ _, _, congrArg (Option.map _) (hu _ x.2), fun ρ _ => by rw [s.pt_builtIop, cmb_ev]; exact ev _ x.2 ρ⟩
  have an : ∀ I : Finset (Fin (s.t0 * 2 ^ s.d0)), (∀ x, x ∈ I) → s.a ≤ #I := fun I i => by rw [eq_univ_of_forall i, card_fin]; exact k.2.2.2.2.2.2.2.2.2.1
  refine ⟨f, ⟨⟨fun ρ i m => ?_, e1 ▸ an _ ag⟩, fun i => mle (Rn s.k0 (dE h.rr)) (fun ρ => f (ρ + 1) i) + dE h.l3 0 * f 0 i, fun i m => ?_, ⟨?_, ?_⟩, an _ fun x => ?_, fun x _ => e1 ▸ ag x⟩, fun y => ?_⟩
  · simp only [f, TowerProofs.trunc]; split_ifs <;> first | rfl | (exfalso; unfold NarrowIop.kd Pn.k at m; dsimp only at m; omega)
  · simp only [show ∀ ρ, f ρ i = 0 from fun _ => if_neg (not_lt.2 m), mle_c, mul_zero, add_zero]
  · refine le_trans (by rw [card_map, card_fin]) (card_le_card (s := univ.map (Fin.castLEEmb c.g.1)) fun x m => ?_)
    obtain ⟨y, -, rfl⟩ := mem_map.1 m
    refine mem_filter.2 ⟨mem_univ _, _, hv _ (Fin.castLE c.g.1 y).2, (algebraMap KK FF).injective ?_⟩
    have := c.g.2 y y.2
    rw [← eval_map_apply, cmb_map, pt_eq, e4, map_sum]; rw [enc_eq, sum_range (n := 3 * _)] at this
    refine Eq.trans (sum_congr rfl fun _ _ => mul_comm ..) (this.trans (sum_congr rfl fun i _ => ?_))
    rw [map_mul, ← gt _ i.2]; refine congrArg₂ (· * ·) ?_ (io_eq _).symm
    simp only [zv, id, e3, map_sum, map_mul, map_pow, sum_range]
    exact sum_congr rfl fun j _ => by rw [io_eq, io_eq, ← pt_eq, xw_map, Algebra.algebraMap_self_apply, xw]; rfl
  · rw [filter_false_of_mem, card_empty]; omega
    rintro x - ⟨_, q, -, ρ, m, n⟩; cases (hv _ x.2).symm.trans q; refine n ?_
    have m : ρ < 2 ^ s.kk := m
    rw [pt_eq, cmb_ev, Pn.row, sum_range_succ, sum_range_succ, sum_range_one]; simp only [dF, io_eq]
    rw [gt _ (by omega), gt _ (by omega), gt _ (by omega), c.c1 _ x.2 _ (by omega), c.c1 _ x.2 _ (by omega), c.c1 _ x.2 _ (by omega)]
    simp only [enc_eq, mul_sum, ← sum_add_distrib, add_zero]; refine sum_congr rfl fun i w => ?_
    have w := mem_range.1 w; have y := c.f ρ m i w; have p : ρ + 2 ^ s.kk * i < 2 ^ s.kk * (2 ^ s.mm * s.H) := by have : i < 2 ^ s.mm * s.H := w; nlinarith
    simp only [show ∀ a, f a (ρ + 2 ^ s.kk * i) = _ from fun _ => if_pos p, Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, mul_ite, mul_zero]
    rw [← y, iF3]; ring
  · refine mem_filter.2 ⟨mem_univ _, _, hu _ x.2, ?_⟩
    simp only [e1, e2, List.getD_cons_zero, List.getD_cons_succ, s.pt_builtIop, cmb_ev, ← ev _ x.2, mle_s, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  · simp only [NarrowIop.wd, f, tbv, TowerProofs.trunc, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]; split_ifs <;> first | (exfalso; omega) | with_reducible rfl | exact HiddenFolds.ek_0.symm
/-- root segments have one step -/
def one1 (sg : List (ℕ × Bool)) : Bool := (List.range (steps sg).length).all fun j => !((steps sg).getD (j + 1) default).2 || ((steps sg).getD j default).1
theorem one_of : ∀ sg : List (ℕ × Bool), (∀ a ∈ sg, a.2 = true → a.1 ≤ 124) → ∀ j, ((steps sg).getD (j + 1) default).2 = true → ((steps sg).getD j default).1 = true
  | [], _, _, m => nomatch m
  | a :: r, h, j, m => by
    have l : ∀ f : ℕ → Bool × Bool, (Rn ((a.1 + 123) / 124) f).length = (a.1 + 123) / 124 := fun _ => by simp [Rn]
    have g : ∀ (f : ℕ → Bool × Bool) i, i < (a.1 + 123) / 124 → (Rn ((a.1 + 123) / 124) f ++ steps r).getD i default = f i := fun f i u => by rw [List.getD_append _ _ _ _ (by rwa [l])]; simp [Rn, u]
    rw [steps, List.flatMap_cons, ← steps] at m ⊢
    rcases lt_trichotomy (j + 1) ((a.1 + 123) / 124) with u | u | u
    · rw [g _ _ u] at m; have := h a (.head _) m; omega
    · rw [g _ _ (by omega)]; exact beq_iff_eq.2 (by omega)
    · rw [List.getD_append_right _ _ _ _ (by rw [l]; omega), l] at m ⊢; rw [Nat.succ_sub (by omega)] at m; exact one_of r (fun a v => h a (.tail _ v)) _ m
/-- from the sizes -/
theorem one1_sh {s : Shp} (h : s.R + s.ns ≤ 118) : one1 (s.sh 0).sg = true := List.all_eq_true.2 fun j _ => by
  have := one_of (s.sh 0).sg (by simp only [Shp.sh, Tag.segs, List.forall_mem_append, List.forall_mem_cons, List.mem_replicate]; cases s.zk <;> simp <;> omega) j
  revert this; cases (List.getD _ (j + 1) default : Bool × Bool).2 <;> simp
theorem Rg.named_of {R : Rg} {B n s h t t1 L0 L1} (k : R.Ok) (e : R.sh n.id = .inl s) (pn : s.lv = []) (l : s.R ≤ 2 ^ s.k0) (o : one1 (s.sh 0).sg = true) (hc : ¬ sig.Col B) (np : ∀ e, B e → dg e ≠ R.key) (f : Hw.Of h s n.G)
    (c : Cols s h t t1 L0 L1) (p : Full B s.t0 s.d0 L0 h.r0) (q : Full B s.t1 s.d1 L1 h.r1) (r : RowsW s (R.kl n.id) (ProductDecider.Gm (R.C n.id)) n.x (tbv s t)) (a : R.Acc B n) : R.Named B n (tbv s t) := by
  obtain ⟨i, -, -, -, _, _, a⟩ := a
  have un : Sx.un (.inl s) = none := Sx.pin pn
  have ly : R.ly n.id = s.sh 0 := by rw [Rg.ly, e, Sx.ly, un]; rfl
  obtain ⟨y, a, g⟩ := Lay.Ex.unbind (·.1) (show R.lay.Ex _ _ ((R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos i, Sx.VN_eq]; exact a)
  obtain ⟨tr, u, v, -⟩ := acc2 (fun j m => by
    simp only [one1, List.all_eq_true, List.mem_range, ← ly] at o
    have := o j (by_contra fun z => by dsimp only at m; rw [List.getD_eq_default _ _ (by omega)] at m; cases m); dsimp only at m ⊢; rwa [m] at this) np a [] [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1
  rw [Rg.VN, if_pos i, e, Sx.VN, un] at v
  obtain ⟨⟨_, w⟩, z⟩ := vu_read f v
  obtain ⟨z0, _, w, w0, w1⟩ := List.map_eq_cons_iff.1 w; obtain ⟨z1, _, rfl, w1, -⟩ := List.map_eq_cons_iff.1 w1
  have g : y.1.1 = n.x := congrArg Prod.fst g
  refine ⟨_, y, ⟨.send u.1, u.2⟩, g, by rw [Rg.s, e, g]; exact r, ?_⟩
  rw [e, Sx.Tb, un, Fmt.tabs, roots, w, List.mapIdx_cons, List.mapIdx_cons]
  exact tb_of (by have := (k.2.2 _ i).2.1; rwa [e, Sx.Ok, un] at this) c (fun X m => (R.lay.fmt.tab_iff hc).2 ⟨_, by dsimp only; rw [ly, w0]; exact p X m, by dsimp only; rw [ly]; rfl⟩)
    (fun X m => (R.lay.fmt.tab_iff hc).2 ⟨_, by dsimp only; rw [ly, w1]; exact q X m, by dsimp only; rw [ly]; rfl⟩) l z
example : one1 (shZ.sh 0).sg ∧ one1 (shO.sh 0).sg := by decide +kernel
#print axioms one1_sh
#print axioms Rg.named_of
end RecursiveGate
