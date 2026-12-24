import Proofs.PackCalls
/-! Lots, dressed. -/
set_option linter.deprecated false
namespace PrimeDesign
variable {α β : Type} {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop} {v : View Hi}
theorem ok_strip {t : Tx} {id} (h1 : Ok E C t.ok id) : Ok E C (strip t).ok id := by
  simp only [Tx.ok, strip, ok_bind, ok_need] at h1 ⊢
  obtain ⟨u, ⟨a1, a2, a3, _, a5, a6⟩, h1⟩ := h1
  exact ⟨u, ⟨a1, a2, a3, nofun, by split <;> simp_all, a6⟩, h1⟩
theorem ok_host {t : Tx} {id z} (h1 : Ok E C t.ok id) (on : t.body.eff.on = true) (h2 : z.guests.Pairwise (· < ·)) : Ok E C (Tx.mk t.body t.sigs (some z)).ok id := by
  simp only [Tx.ok, ok_bind, ok_need, on, ite_true] at h1 ⊢
  obtain ⟨u, ⟨a1, a2, a3, _, a5⟩, h1⟩ := h1
  exact ⟨u, ⟨a1, a2, a3, fun _ h => by cases h; exact h2, a5⟩, h1⟩
theorem fits {t : Tx} {id} (h1 : Ok E C t.ok id) (h2 : t.body.eff.on ∨ t.body.chg = 0) (h3 : (Wire.encTx t).length < 2 ^ 32) : Wire.Fits t := by
  obtain ⟨f0, f1, f2, _⟩ := tx_facts h1
  obtain ⟨g1, g0, g2, g3, g4⟩ := txid_wf f0
  simp only [Tx.ok, ok_bind, ok_need] at h1
  obtain ⟨_, ⟨_, _, _, _, a5, a6, _⟩, _⟩ := h1
  refine ⟨fun off => ?_, a6, f1, g1, f2, g2, g3, txid_exp f0, h3⟩
  obtain ⟨⟨⟨ins, outs, rest, exp, on, vb, rks, fcw, memo⟩, pairs, fee, chg⟩, sigs, st⟩ := t
  simp only at off g0 g4 a5 h2 f1
  subst off
  obtain ⟨rfl, rfl, rfl⟩ := g4 rfl
  simp_all
theorem bare_body : ∀ (is : List W) (r : List Tx), r.length = is.length → (bareOf is (r.map strip)).map (·.2.body) = (r.map (·.body)).filter (·.eff.on)
  | [], [], _ => rfl
  | i :: is, t :: r, h => by
    have := bare_body is r (Nat.succ.inj h)
    cases ho : t.body.eff.on <;> simp_all [bareOf, strip]
def sz (t : Tx) : Nat := let x := t.body.eff
  (x.rest ++ x.memo ++ x.ins.flatMap TIn.key ++ t.sigs.flatten).length + 96 * (x.rks.length + x.ins.length + x.outs.length + 2)
theorem sz_sum : ∀ {l : List Tx}, (∀ t ∈ l, t.body.pairs.length = t.body.eff.rks.length) → 192 * l.length ≤ (l.map sz).sum ∧ (∀ t ∈ l, sz t ≤ (l.map sz).sum) ∧
    ((l.map strip).flatMap Wire.encTx).length + 32 * l.length ≤ (l.map sz).sum
  | [], _ => ⟨Nat.le_refl _, nofun, Nat.le_refl _⟩
  | t :: l, h => by
    obtain ⟨h1, h2, h3⟩ := sz_sum fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h4 : (Wire.encTx (strip t)).length ≤ _ := Wire.tx_len (sg := t.sigs) (st := none) (h t List.mem_cons_self)
    have h5 : 192 ≤ sz t ∧ (Wire.encTx (strip t)).length + 32 ≤ sz t := by simp only [sz, Wire.trE, List.length_nil] at h4 ⊢; omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons, List.length_append, List.forall_mem_cons]
    exact ⟨by omega, ⟨by omega, fun u hu => by have := h2 u hu; omega⟩, by omega⟩
theorem words_ge : ∀ bs : List Body, bs.length ≤ (bs.flatMap (·.words)).length
  | [] => Nat.le_refl _
  | b :: l => by have := words_ge l; simp only [List.flatMap_cons, Body.words, List.length_append, List.length_cons] at this ⊢; omega
theorem words_sz : ∀ {l : List Tx}, (∀ t ∈ l, t.body.pairs.length = t.body.eff.rks.length) →
    48 * (((l.map (·.body)).filter (·.eff.on)).flatMap (·.words)).length ≤ (l.map sz).sum
  | [], _ => Nat.le_refl _
  | t :: l, h => by
    have := words_sz fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h1 : t.body.words.length = 2 * t.body.pairs.length + 1 := by simp [Body.words, List.length_flatMap, List.map_const', List.sum_replicate_nat]; omega
    have h2 : 48 * t.body.words.length ≤ sz t := by have := h t List.mem_cons_self; simp only [sz]; omega
    simp only [List.map_cons, List.filter_cons, List.sum_cons]; split <;> (try simp only [List.flatMap_cons, List.length_append]) <;> omega
def Ap (E : Env) (C : Ev → Prop) (a b : Body) : Prop := ∀ i, Ok E C a.eff.txid i → ¬ Ok E C b.eff.txid i
theorem nd_of {l is} (h1 : All2 (fun (t : Tx) i => Ok E C t.ok i) l is) (h2 : (l.map (·.body)).Pairwise (Ap E C)) : is.Nodup :=
  h1.pairwise (Q := (· ≠ ·)) (P := fun a b => Ap E C a.body b.body) (fun _ _ _ _ a b n e => n _ (tx_facts a).1 (e ▸ (tx_facts b).1)) (List.pairwise_map.mp h2)
theorem bare_sub {is : List W} {l : List Tx} (h1 : l.length = is.length) : ((bareOf is l).map (·.1)).Sublist is := by
  have := (List.filter_sublist (l := is.zip l) (p := fun x => x.2.body.eff.on ∧ x.2.stamp.isNone)).map (·.1)
  rwa [List.map_fst_zip (Nat.le_of_eq h1.symm)] at this
theorem c_oks {l : List Tx} (h2 : ∀ t ∈ l, t.body.eff.rks.length + t.body.eff.ins.length ≤ 21000) : Cost E (l.mapM (·.ok)) (l.length * 2 ^ 17) :=
  Cost.mapM fun t ht => (c_ok t).le (by have := h2 t ht; omega)
/-- What pile gives of one lot. -/
structure Lf (c : Cfg) (E : Env) (C : Ev → Prop) (v : View Hi) (u : Lot) : Prop where
  ok : ∀ t ∈ u.l, (∃ i, Ok E C t.ok i) ∧ t.body.eff.rks.length + t.body.eff.ins.length ≤ 21000
  pw : (u.l.map (·.body)).Pairwise (Ap E C)
  nd : (u.on.flatMap (·.words)).Nodup
  a : u.on = [] ∨ (u.l.take 1).any (·.body.eff.on) ∧ (u.e, u.a) ∈ Hi.seen v.st ∧ c.names v.ch.len u.e ∧ (u.on.flatMap (·.words)).length < c.room
  b : (u.on.flatMap (·.eff.rks)).Nodup ∧ (u.on.map fun b => (b.eff.fcw, b.fee)).Nodup ∧ ∀ b ∈ u.on, 2 * b.pairs.length + 2 ≤ c.room
variable {u : Lot} {us : List Lot}
theorem on_le (u : Lot) : u.on.length ≤ u.l.length := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_map _))
theorem Lf.pk (k : Lf c E C v u) : ∀ b ∈ u.on, Pk c E C b ∧ 0 ∉ b.words := fun b hb => by
  obtain ⟨m, on⟩ := List.mem_filter.mp hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨_, h⟩, h3⟩ := k.ok t ht
  obtain ⟨_, f1, _, f3, _, _, m, hm, _⟩ := tx_facts h
  simp only [Tx.ok, ok_bind, ok_need, on, ite_true] at h
  obtain ⟨_, h, _⟩ := h
  exact ⟨⟨⟨m, hm⟩, ⟨f1, k.b.2.2 _ hb, h3⟩, lt_nodup f3⟩, h.2.2.2.2.1⟩
def fullOf (l : List Tx) : List (Body × StampPart) := l.filterMap fun t => t.stamp.map (t.body, ·)
def St (c : Cfg) (E : Env) (C : Ev → Prop) (Z : List (W × Tx)) (x : Body × StampPart) (u : Lot) : Prop := ∃ b n guests, x.2 = ⟨u.a, n, guests, u.pf⟩ ∧ List.Sublist b Z ∧
  guests.Perm (b.map (·.1)) ∧ x.1 :: b.map (·.2.body) = u.on ∧ Ok E C (name c .tg (sorted (u.on.flatMap (·.words)))) n
/-- The dressed lots. -/
structure Gl (c : Cfg) (E : Env) (C : Ev → Prop) (us : List Lot) (is : List W) (l : List Tx) : Prop where
  ok : All2 (fun (t : Tx) i => Ok E C t.ok i) l is
  bd : l.map (·.body) = us.flatMap (·.l.map (·.body))
  pm : ((fullOf l).flatMap (·.2.guests)).Perm ((bareOf is l).map (·.1))
  st : All2 (St c E C (bareOf is l)) (fullOf l) (us.filter (·.on ≠ []))
  sz : (l.flatMap Wire.encTx).length ≤ ((us.flatMap (·.l)).map sz).sum + (us.map (·.pf.length + 96)).sum
theorem Gl.all : ∀ {us ds}, All2 (fun u d => ∃ is, Gl c E C [u] is d) us ds → ∃ is, Gl c E C us is ds.flatten
  | _, _, .nil => ⟨[], .nil, rfl, .nil, .nil, Nat.le_refl _⟩
  | _, _, .cons (a := u) (b := d) (l := us) (m := ds) ⟨i, a⟩ k => by
    obtain ⟨j, b⟩ := Gl.all k
    have e : bareOf (i ++ j) (d ++ ds.flatten) = bareOf i d ++ bareOf j ds.flatten := by rw [bareOf, List.zip_append a.ok.len.symm, List.filter_append]; rfl
    have e' : fullOf (d ++ ds.flatten) = fullOf d ++ fullOf ds.flatten := List.filterMap_append
    refine ⟨i ++ j, all2_app b.ok a.ok, ?_, ?_, ?_, ?_⟩ <;> rw [List.flatten_cons]
    · rw [List.map_append, a.bd, b.bd]; simp
    · rw [e, e', List.flatMap_append, List.map_append]; exact a.pm.append b.pm
    · rw [e, e', ← List.singleton_append (x := u), List.filter_append]
      exact all2_app (b.st.imp fun _ _ ⟨z, n, q, h1, h2, h3⟩ => ⟨z, n, q, h1, h2.trans (List.sublist_append_right _ _), h3⟩)
        (a.st.imp fun _ _ ⟨z, n, q, h1, h2, h3⟩ => ⟨z, n, q, h1, h2.trans (List.sublist_append_left _ _), h3⟩)
    · have := a.sz; have := b.sz
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, List.length_append] at *; omega
theorem dress_tot (hc : c.Ok) (k : Lf c E C v u) : Tot E C (dress c u) (fun d => ∃ is, Gl c E C [u] is d) (u.l.length * (3 * 2 ^ 17) + 2) := by
  obtain ⟨is, hi⟩ := All2.of_forall fun t ht => (k.ok t ht).1
  have pr : ∀ t ∈ u.l, t.body.pairs.length = t.body.eff.rks.length := fun t ht => let ⟨_, h⟩ := (k.ok t ht).1; (tx_facts h).2.1
  have fs : ∀ r : List Tx, fullOf (r.map strip) = [] := fun r => by simp [fullOf, strip]
  unfold dress; split
  · rename_i h0
    have := (sz_sum pr).2.2
    refine .pure ⟨is, all2_ml (hi.imp fun _ _ => ok_strip), by simp [strip], ?_, by rw [fs]; simpa [h0] using All2.nil, by simp only [List.flatMap_singleton]; omega⟩
    rw [fs, List.map_eq_nil_iff.mp ((bare_body _ _ hi.len).trans h0)]; exact .nil
  rename_i h0
  obtain ⟨on, _, _, rm⟩ := k.a.resolve_left h0
  have p7 : 0 ∉ sorted (u.on.flatMap (·.words)) := fun z => let ⟨b, hb, z⟩ := List.mem_flatMap.mp (mem_sorted.mp z); (k.pk b hb).2 z
  have nd := nd_of hi k.pw
  have := hc.2.2.1
  obtain ⟨e, a, l, pf⟩ := u
  obtain _ | @⟨t, i, r, is, i0, i1⟩ := hi
  · cases on
  have on : t.body.eff.on = true := by simpa using on
  have i1' : All2 (fun t i => Ok E C t.ok i) (r.map strip) is := all2_ml (i1.imp fun _ _ => ok_strip)
  rw [← (sorted_perm _).length_eq] at rm
  refine Tot.get_ rfl ((((ok_mapM.mpr i1').tot (c_oks fun x hx => ?_)).bind (m := 2 ^ 18 + 2) fun _ _ z => ?_).le (by simp only [List.length_map, List.length_cons]; omega))
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (k.ok y (List.mem_cons_of_mem _ hy)).2
  cases (z : _ = is).symm
  refine (name_tot hc (Nat.le_of_lt rm) (sorted_lt k.nd) p7).then fun n hn _ => .pure ?_
  have sub := bare_sub i1'.len
  have pm := sorted_perm ((bareOf is (r.map strip)).map (·.1))
  have lt := sorted_lt ((List.nodup_cons.mp nd).2.sublist sub)
  have l2 := i1.len ▸ pm.length_eq ▸ sub.length_le
  rw [List.tail_cons]
  generalize sorted ((bareOf is (r.map strip)).map (·.1)) = guests at *
  have e1 : ∀ is, bareOf (i :: is) (Tx.mk t.body t.sigs (some ⟨a, n, guests, pf⟩) :: r.map strip) = bareOf is (r.map strip) := fun _ => by
    rw [bareOf, List.zip_cons_cons, List.filter_cons_of_neg (by simp)]; rfl
  have e2 : fullOf (Tx.mk t.body t.sigs (some ⟨a, n, guests, pf⟩) :: r.map strip) = [(t.body, ⟨a, n, guests, pf⟩)] := by simp [fullOf, strip]
  have s1 := Wire.tx_len (sg := t.sigs) (st := some ⟨a, n, guests, pf⟩) (tx_facts i0).2.1
  have s2 := Wire.tr_len (a := a) (n := n) (guests := guests) (pf := pf)
  have s3 := (sz_sum (l := r) fun x hx => pr x (List.mem_cons_of_mem _ hx)).2.2
  refine ⟨_, .cons (ok_host i0 on lt) i1', by simp [strip], by rw [e1, e2]; simpa using pm, ?_, ?_⟩
  · rw [e1, e2, List.filter_cons_of_pos (by exact decide_eq_true h0)]
    exact .cons ⟨_, n, guests, rfl, .refl _, pm, by rw [bare_body _ _ i1.len]; simp [Lot.on, on], hn⟩ .nil
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at s1 ⊢
    rw [PrimeDesign.sz]; simp only [List.length_append]; omega
theorem ons_eq : ∀ us : List Lot, ((us.flatMap (·.l)).map (·.body)).filter (·.eff.on) = us.flatMap (·.on)
  | [] => rfl | u :: us => by rw [List.flatMap_cons, List.map_append, List.filter_append, ons_eq us]; rfl
theorem pile_lf (hp : Ok E C (pile c v us) ()) : (∀ u ∈ us, Lf c E C v u) ∧ (us.flatMap (·.l)).length ≤ 10500 ∧ us.length ≤ 21000 ∧
    (us.flatMap (·.on.flatMap (·.words))).length ≤ 2 ^ 16 ∧ ((us.flatMap (·.l)).map (·.body)).Pairwise (Ap E C) := by
  simp only [pile, ok_bind, ok_need, ok_mapM] at hp
  obtain ⟨ids, hi, _, ⟨a1, _, a3, _⟩, _, b, _, _, _, _, _, _, s⟩ := hp
  have pr : ∀ t ∈ us.flatMap (·.l), t.body.pairs.length = t.body.eff.rks.length := fun t ht => let ⟨_, _, h, _⟩ := hi.left t ht; (tx_facts h).2.1
  obtain ⟨h1, h2, _⟩ := sz_sum pr
  have h3 := words_sz pr
  rw [ons_eq, List.flatMap_assoc] at h3
  have s : ((us.flatMap (·.l)).map sz).sum + (us.map (·.pf.length + 96)).sum ≤ 1999000 := s
  rw [sum_add, List.map_const', List.sum_replicate_nat] at s
  have pw : ((us.flatMap (·.l)).map (·.body)).Pairwise (Ap E C) :=
    List.pairwise_map.mpr (hi.flip.pairwise (fun _ _ _ _ a b n _ x y => n (((tx_facts a).1.fn x).trans (y.fn (tx_facts b).1))) a1)
  refine ⟨fun u hu => ?_, by omega, by omega, by omega, pw⟩
  obtain ⟨_, _, ⟨_, b1, b2⟩, _⟩ := b.left u hu
  refine ⟨fun t ht => ?_, (List.pairwise_flatMap.mp (List.map_flatMap ▸ pw)).1 u hu, (List.pairwise_flatMap.mp a3).1 u hu, b1, b2⟩
  have m := List.mem_flatMap.mpr ⟨u, hu, ht⟩
  exact ⟨let ⟨i, _, h, _⟩ := hi.left t m; ⟨i, h⟩, by have := h2 t m; simp only [sz] at this; omega⟩
end PrimeDesign
