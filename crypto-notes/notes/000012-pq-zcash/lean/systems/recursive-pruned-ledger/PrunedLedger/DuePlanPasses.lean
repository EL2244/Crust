import PrunedLedger.CoinPlanEvidence
import PrunedLedger.SupplyLocality
import PrunedLedger.PruneChecks
/-! A due plan passes at its place -/
namespace PrunedLedger.M
variable {T : Table} {H : Hash Nat} {S : Scheme Nat} {J : Job} {ch : WChain} {r : Row}
theorem F_app {c : Chain} {b f} (h : f < c.length / T.P.E) : F T.P (c ++ [b]) f = F T.P c f := by
  rw [F_snoc, if_neg h.ne, List.append_nil]
theorem Cells.move {P c b b' h Y} (l : h ≤ c.length) (e : Y.e ≤ c.length / T.P.E) (C : Cells T H P (c ++ [b]) h Y) :
    Cells T H P (c ++ [b']) h Y := fun j hj => by
  obtain ⟨ℓ, q, v, a⟩ := C j hj
  refine ⟨ℓ, q, ?_, fun s hs f hf hb => ?_⟩
  · rw [(an_app _ (q.trans l)).1, (an_app _ (q.trans l)).2] at v ⊢; exact v
  · have := a s hs f hf hb; rwa [F_app (by omega)] at this ⊢
theorem absent (hT : T.Ok) {N : Full Nat} (c : Clean H (calls T H ch ++ N.calls H (epochs T.P ch))) (W : Wd T H ch)
    (cr : Credited T.P H ch.pub N) {f} (hf : f ∈ epochs T.P ch) (f') : N.nf H f ∉ 0 :: F T.P ch.pub f' := by
  obtain ⟨G, i, g⟩ := transfer c
  have W := (chain_loc (ag_append.1 g).1).wd W; have l := Full.loc (ag_append.1 g).2
  have cr := (W.credited_iff hT i).1 ((cred_loc hT i W.wv l (by rw [epochs_pub])).2 cr)
  rw [← l.nf f hf]; intro m
  rcases List.mem_cons.1 m with m | m
  · exact i.ne m
  · obtain ⟨u, hu, m⟩ := F_shows m
    obtain ⟨v, hv, rfl⟩ := of_mem_pub hu
    exact cr.2 (mem_spent.2 ⟨v, hv, W.shown_nf hT i cr.1 hv m⟩)
theorem Wd.snoc {b Y} (W : Wd T H (ch ++ [b])) (le : ∀ x ∈ forms (ch ++ [b]), x.2.e ≤ x.1 / T.P.E)
    (p : Pub T ch.length Y.toForm) (e : Y.e ≤ ch.length / T.P.E)
    (C : Cells T H (T.at ch.length) (WChain.pub (ch ++ [b])) ch.length Y)
    (n : N4 T.P (ch.pub ++ [b.map (·.toForm) ++ [Y.toForm]])) (u : Unused (WChain.pub (ch ++ [b])) Y.eff.id) :
    Wd T H (ch ++ [b ++ [Y]]) := by
  have e1 : WChain.pub (ch ++ [b ++ [Y]]) = ch.pub ++ [b.map (·.toForm) ++ [Y.toForm]] := by simp [pub_concat]
  refine ⟨e1 ▸ n, ?_, fun x hx => ?_⟩
  · rw [N6, e1, forms_snoc, ← pub_concat, List.pairwise_append]
    refine ⟨W.2.1, by simp, fun x hx y hy n => ?_⟩
    rw [List.mem_singleton.1 hy]
    exact u.elim (fun z => z ▸ n) fun u => u x hx
  · rw [forms_snoc, List.mem_append, List.mem_singleton] at hx; rw [e1]
    rcases hx with hx | rfl
    · have l : x.1 ≤ ch.pub.length := by have := forms_lt hx; simp at this ⊢; omega
      exact (W.2.2 x hx).imp_right (.imp_right fun c =>
        .move l ((le x hx).trans (Nat.div_le_div_right l)) (pub_concat ch b ▸ c))
    · exact .inr ⟨p, .move (by simp) (by simpa using e) (pub_concat ch b ▸ C)⟩
theorem Wd.counter (hT : T.Ok) (hH : Inj H) {b} (W : Wd T H (ch ++ [b])) :
    val (·.change.v) b ≤ PrunedLedger.pool (WChain.pub (ch ++ [b])) := by
  have n := (W.psi_nodup hT hH).of_map
  have e : made H (ch ++ [b]) = made H ch ++ b.flatMap (·.makes H) := by simp [made, forms_concat, List.flatMap_map]
  have s : (b.map (·.change)).Sublist (b.flatMap (·.makes H)) := by
    rw [List.map_eq_flatMap]; exact flat_sub fun _ _ => List.sublist_append_right ..
  rw [e, List.nodup_append] at n
  rw [W.pool hT hH]
  refine (val_map Tri.v WForm.change b).ge.trans (val_subperm ((n.2.1.sublist s).subperm fun t m =>
    (mem_unspent hH).2 ⟨e ▸ List.mem_append_right _ (s.subset m), fun k => ?_⟩))
  obtain ⟨N, k', rfl⟩ := List.mem_map.1 k
  obtain ⟨x, hx, k'⟩ := mem_spent.1 k'
  obtain ⟨y, hy, l, g⟩ := (W.base hT hH).earlier hT hH hx k'
  have := forms_lt hx
  rw [forms_concat, List.mem_append] at hy
  refine n.2.2 _ (mem_made.2 ⟨y, hy.resolve_right fun q => ?_, g⟩) _ (s.subset m) rfl
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 q; simp at this l; omega
theorem extend (hT : T.Ok) {b Y} {Ns : List (Full Nat)} (c : Clean H (calls T H (ch ++ [b]) ++
      formCalls T H (T.at ch.length) (WChain.pub (ch ++ [b])) Y ++ Ns.flatMap (·.calls H (epochs T.P (ch ++ [b])))))
    (W : Wd T H (ch ++ [b])) (n1 : N1 (T.at ch.length) Y.toForm) (n2 : N2 T.P ch.length Y.toForm) (n7 : N7 T ch.length Y.toForm)
    (C : Cells T H (T.at ch.length) (WChain.pub (ch ++ [b])) ch.length Y) (pm : Y.ins.Perm Ns) (nd : Ns.Nodup)
    (ss : (Y.acts.filterMap CoinPlans.s).Nodup) (cr : ∀ N ∈ Ns, Credited T.P H (WChain.pub (ch ++ [b])) N)
    (u : Unused (WChain.pub (ch ++ [b])) Y.eff.id) :
    Wd T H (ch ++ [b ++ [Y]]) ∧ val (·.change.v) (b ++ [Y]) ≤ pool (WChain.pub (ch ++ [b ++ [Y]])) := by
  obtain ⟨G, i, g⟩ := transfer c
  simp only [ag_append, ag_flat] at g
  have f := chain_loc g.1.1; have W' := f.wd W
  have A : AtAnchor T G (T.row ch.length) (ch ++ [b]) ch.length Y := at_loc f g.1.2 ⟨(hT.row _).1, by simp, n1, C⟩
  have cr : ∀ N ∈ Y.ins, Credited T.P G (WChain.pub (ch ++ [b])) N := fun N m => have m := pm.mem_iff.1 m
    (cred_loc hT i W'.wv (Full.loc (g.2 N m)) (by rw [epochs_pub])).2 (cr N m)
  have n3 := ring_nForm (hT.at _) i A.ring ((pm.nodup_iff.2 nd).map_on fun N m N' m' e => W'.mk_inj hT i
    ((W'.credited_iff hT i).1 (cr N m)).1 ((W'.credited_iff hT i).1 (cr N' m')).1 e) (ss_psi i ss)
  have n4 := n4_snoc (pub_concat ch b ▸ W.1) n3 (pub_concat ch b ▸ fresh_form hT i _ _ _ Y W' A cr u)
  have le := fun x hx => W'.wv.le hT i (x := x) hx
  have e := n2.2.2.trans (ep_le n2.1)
  exact ⟨W.snoc le ⟨n1, n2.2.1, n3, n7⟩ e C n4 u,
    (W'.snoc le ⟨n1, n2.2.1, n3, n7⟩ e A.2.2.2 n4 u).counter hT i⟩
theorem big (f : Row → Nat) : ∀ l : List Row, l ≠ [] → ∃ r ∈ l, ∀ r' ∈ l, f r' ≤ f r
  | [a], _ => ⟨a, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨r, m, h⟩ := big f (b :: l) nofun
    rcases Nat.le_total (f a) (f r) with c | c
    exacts [⟨r, .tail _ m, List.forall_mem_cons.2 ⟨c, h⟩⟩,
      ⟨a, .head _, List.forall_mem_cons.2 ⟨le_rfl, fun x y => (h x y).trans c⟩⟩]
theorem Sized.bnd (hT : T.Ok) {c : Chain} (s : Sized T c) : ∃ r ∈ T.rows, ∀ ℓ, Bnd (T.par r) (c.take ℓ) := by
  obtain ⟨r, m, h⟩ := big (·.ν) T.rows (List.ne_nil_of_mem (hT.row 0).1)
  refine ⟨r, m, fun ℓ => ⟨(List.length_take_le' ..).trans_lt s.1, fun b hb => ?_⟩⟩
  obtain ⟨i, hi⟩ := mem_zip 0 (List.mem_of_mem_take hb); exact (s.2 _ hi).trans (h _ (hT.row i).1)
theorem passes (hT : T.Ok) {b ℓ fee} (c : Clean H (J.calls T H ch b ℓ fee)) (W : Wd T H (ch ++ [b])) (s : Sized T ch.pub)
    (k : J.Ok T H S) (d : J.Due T H ch b ℓ fee) : Passes T H J ch b ℓ fee := by
  have hP := hT.par _ k.row
  obtain ⟨d1, d2, d3, d4⟩ := d.n2
  have len : (ch.pub.take ℓ).length = ℓ := by simp [d1]
  have e1 : (J.form T H ch.pub ℓ fee).ℓ = ℓ := len
  have e2 : (J.form T H ch.pub ℓ fee).e = ep T.P ℓ := congrArg (ep T.P) len
  have pm : (J.form T H ch.pub ℓ fee).ins.Perm (J.ins H) := build_ins hP
  have n2 : N2 T.P ch.length (J.form T H ch.pub ℓ fee).toForm := ⟨e1.le.trans d1,
    e2 ▸ Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hP.L)).2 d2), by rw [e1, e2]⟩
  obtain ⟨r, mr, bn⟩ := s.bnd hT
  have le : ep T.P ℓ ≤ ch.pub.length / T.P.E := ep_le (by simpa)
  have cell : ∀ j < (J.form T H ch.pub ℓ fee).eff.c, _ ∧ _ ∧ _ := fun j hj => by
    have ab : ∀ N ∈ ((J.form T H ch.pub ℓ fee).v j).ins, Leaf (ch.pub.take ℓ) (N.cm H) ∧
        ∀ f < ep T.P ℓ, N.nf H f ∉ 0 :: F T.P ch.pub f := fun N n => by
      have m := pm.mem_iff.1 (mem_Yins.2 ⟨j, hj, n⟩)
      refine ⟨(d.ins N m).2, fun f hf => ?_⟩
      have := absent hT (c.mono (List.append_subset.2 ⟨fun _ a => List.mem_append_left _ (List.mem_append_left _ a),
        fun _ a => List.mem_append_right _ (List.mem_flatMap.2 ⟨N, m, a⟩)⟩)) W (d.ins N m).1
        (ep_mem (ℓ := ℓ) (f := f) (by simp; omega) (by omega)) f
      rwa [pub_concat, F_app (by omega)] at this
    have fd : ∀ N ∈ ((J.form T H ch.pub ℓ fee).v j).ins, Found (T.par r) H (ch.pub.take ℓ) N := fun N n =>
      ⟨(born_take (ab N n).1).1, fun f hf m => by
        have hf : f < ep T.P ℓ := by have := List.mem_range'_1.1 hf; rw [len] at this; exact this.2.trans_le (by
          have := this.1.trans_lt this.2; show _ ≤ ep (T.par r) ℓ; omega)
        exact (ab N n).2 f hf ((List.mem_cons.1 m).elim (· ▸ .head _) fun m => .tail _ ((F_final hT hf).1 m))⟩
    have hj' : j < J.q.c (T.par J.r) := build_c ▸ hj
    obtain ⟨-, v2, v3, v4, v5, v6⟩ := build_V (z := J.coins H) (dec := id) (memo := (J.eff T H).memo) (sig := 0)
      (ch := ch.pub.take ℓ) hP k.req (len.symm ▸ d3) d4 hj'
    have bv : (J.form T H ch.pub ℓ fee).v j = _ := build_v hj'
    have sp : ∀ s ∈ ((J.form T H ch.pub ℓ fee).v j).spends, s.1 ∈ ((J.form T H ch.pub ℓ fee).v j).ins ∧
        s.2 = evid (T.par r) H (ch.pub.take ℓ) s.1 := fun s m => ⟨(List.of_mem_zip m).1, by
      rw [bv, Wit.spends, List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map] at m
      obtain ⟨N, -, rfl⟩ := List.mem_map.1 m; rfl⟩
    have ev := fun s m => (evid_iff (hT.par r mr) (bn ℓ)).2 (fd _ (sp s m).1)
    refine (⟨⟨by rw [bv]; exact congrArg (fun e => H .an (e :: _)) e2.symm, v2, v3, v4, v5, v6, by rw [bv]; exact List.length_map _, fun s m => ?_⟩,
      fun y => ⟨fun s m => ?_, ?_⟩, fun N n f hf => (ab N n).2 f (e2 ▸ hf)⟩ :
      let Y := J.form T H ch.pub ℓ fee; let x := Y.inst (T.par J.r) (an T H ch.pub ℓ) j
      VRest H (T.par J.r) x (Y.v j) (span T H (ancs T H ch.pub ℓ)) ∧ (J.Young T H ch.pub ℓ → V8 (T.par J.r) H x (Y.v j)) ∧
      ∀ N ∈ (Y.v j).ins, ∀ f < Y.e, N.nf H f ∉ 0 :: F T.P ch.pub f)
    · rw [(sp s m).2, bv]; exact (ev s m).1
    · rw [(sp s m).2, bv]; exact (ev s m).2
    · have := y _ (List.mem_map_of_mem (List.mem_range.2 hj'))
      rw [bv] at fd ⊢
      rw [List.map_map]
      exact (congrArg List.sum (List.map_congr_left fun N n => (evid_len (fd N n)).trans (by rw [len]; rfl))).le.trans this
  have at' : T.par J.r = T.at ch.length := congrArg _ d.n7.1
  obtain ⟨w, p⟩ := extend (Y := J.form T H ch.pub ℓ fee) hT (at' ▸ c) W (at' ▸ build_N1 hP k.req) n2
    ⟨d.n7.1 ▸ k.br, d.n7.2⟩ (fun j hj => ⟨ℓ, d1, by
      rw [pub_concat, (an_app _ (by simpa)).1, (an_app _ (by simpa)).2, ← at']; exact (cell j hj).1,
      fun s hs f hf _ m => by
        rw [pub_concat, F_app (by omega)] at m; exact (cell j hj).2.2 _ (List.of_mem_zip hs).1 f hf (.tail _ m)⟩)
    pm (by
      apply List.Nodup.of_map (·.cm H)
      rw [Job.ins, List.map_map, List.map_congr_left (g := fun x => (x.2.tri H).cm H)]
      · exact k.req.2.2.2.2.2.2.2.1
      · intro y hy; simp only [Function.comp, Full.cm, Full.tri, full_note k.req hy])
    (build_ss hP k.pads) (fun N m => (d.ins N m).1) d.id
  exact ⟨w, n2, pm, p, cell⟩
end PrunedLedger.M
