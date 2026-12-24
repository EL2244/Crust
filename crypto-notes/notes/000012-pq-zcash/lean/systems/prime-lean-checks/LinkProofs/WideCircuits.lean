import LinkProofs.SyncReads
import LinkProofs.SigningCircuit
import LinkProofs.SwitchingNetworks
import LinkTest.WideCircuits
/-! Soundness of the check for the wide circuits wr and wc, which gather long lists. -/
namespace PrimeDesign.CircuitLink.FundsRows
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop} {base : Base}
attribute [local irreducible] swap Dv.w Dv.val ev
section
variable {P : Nat → W → List W → Prop} (hP : ∀ {h a b r l m}, P h a l → P h b m → Hs E C .nd [a, b] r → P (h + 1) r (l ++ m)) (w : Wd X y E C)
include hP w
theorem pairsG_ok {h} : ∀ {n x ms}, All2 (fun (a : Dv) => P h (a.w y)) x ms → x.length = 2 * n → Sp (pairsG X x) fun r => r.length = n ∧
    (0 < n → Hs E C .nd [(x.headD d0).w y, (x.tail.headD d0).w y] ((r.headD d0).w y)) ∧ ∃ ns, All2 (fun (a : Dv) => P (h + 1) (a.w y)) r ns ∧ ns.flatten = ms.flatten
  | 0, [], _, .nil, _ => Sp.pure ⟨rfl, nofun, [], .nil, rfl⟩
  | n + 1, _ :: _ :: _, _, .cons h1 (.cons h2 h3), e => (h1_ok w).bind fun _ c => (pairsG_ok (n := n) h3 (by simp at e; omega)).bind fun _ ⟨k1, _, ns, k2, k3⟩ =>
    Sp.pure ⟨congrArg (· + 1) k1, fun _ => c, _ :: ns, .cons (hP h1 h2 c) k2, by simp [k3]⟩
theorem upG_ok : ∀ {n h x ms}, All2 (fun (a : Dv) => P h (a.w y)) x ms → x.length = 2 ^ n → Sp (upG X x n) fun t => t.1.length = n ∧
    Ch y E C ((x.headD d0).w y) t.1 (t.2.w y) ∧ P (h + n) (t.2.w y) ms.flatten
  | 0, _, [_], _, .cons h1 .nil, _ => Sp.pure ⟨rfl, rfl, by simpa using h1⟩
  | n + 1, h, _, _, h1, e => (pairsG_ok hP w (n := 2 ^ n) h1 (by rw [e, Nat.pow_succ, Nat.mul_comm])).bind fun _ ⟨k1, k2, _, k3, k4⟩ => (upG_ok k3 k1).bind fun _ ⟨j1, j2, j3⟩ =>
    Sp.pure ⟨congrArg (· + 1) j1, ⟨rfl, _, k2 (Nat.two_pow_pos n), j2⟩, by rw [← k4, show h + (n + 1) = h + 1 + n by omega]; exact j3⟩
end
theorem chunks_tre (w : Wd X y E C) : ∀ {c : List (List Dv × Dv)}, (∀ r ∈ c, r.1.length = 16 ∧ Cl X y .ch (r.1.map (·.val y)) (r.2.val y)) →
    ∃ ms, All2 (fun (a : Dv) => Tre cf E C 0 (a.w y)) (c.map (·.2)) ms ∧ ms.flatten = nz ((c.flatMap (·.1)).map (·.w y))
  | [], _ => ⟨[], .nil, rfl⟩
  | r :: c, h => by
    obtain ⟨ms, a, b⟩ := chunks_tre w (c := c) fun r m => h r (List.mem_cons_of_mem _ m)
    obtain ⟨h1, h2⟩ := h r List.mem_cons_self
    exact ⟨nz (r.1.map (·.w y)) :: ms, .cons ⟨_, ok_bind.mpr ⟨(), ok_need.mpr (by rw [List.length_map, h1]; rfl), ok_h.mpr (h2.w w (by rw [h1]; rfl))⟩, .refl _⟩ a,
      by rw [List.flatten_cons, b, List.flatMap_cons, List.map_append, nz_append]⟩
def Chs (y : Tab) (E : Env) (C : Ev → Prop) (d : Nat) (c : List Dv × List (Dv × Dv) × Dv) : Prop :=
  c.2.1.length = d ∧ (∃ s, Ch y E C s c.2.1 (c.2.2.w y)) ∧ Tre cf E C d (c.2.2.w y) (nz (c.1.map (·.w y)))
theorem chunksG_ok (w : Wd X y E C) {d} : Sp (chunksG X d) (Chs y E C d) := (Sp.mapM fun _ _ => chunk_ok w.toOk).bind fun c hc => by
  obtain ⟨ms, a, b⟩ := chunks_tre w (c := c) fun r m => let ⟨_, _, h, _⟩ := hc.right r m; h
  exact (upG_ok Tre.node w a (by rw [List.length_map, ← hc.len, List.length_range])).bind fun t ⟨h1, h2, h3⟩ => Sp.pure ⟨h1, ⟨_, h2⟩, by rw [Nat.zero_add, b] at h3; exact h3⟩
theorem nameG_ok (w : Wd X y E C) {l s m} {top : Dv} (hl : l.length ≤ 9) (h1 : Ch y E C s l (top.w y)) (h2 : Tre cf E C l.length (top.w y) m) :
    Sp (nameG X l top) fun n => ∃ u, Ok E C ((Op.list .wd u).name cf) (n.w y) ∧ (nz u).Perm m :=
  (bitOn_ok w.toOk).bind fun b _ => named_ok (X := { X with us := [b, X.k 1] :: X.us }) { w with } hl h1 h2
theorem tieK (o : X.Ok y) {g : Form} {a b : Dv} : Sp (dot0 X [(g, a.add b)]) fun _ => ev y g ≠ 0 → a.val y = b.val y := Sp.chk.mono fun _ h u => by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, List.map_cons, List.map_nil] at h
  have k : ∀ {f}, X.has [(g, f)] [] = true → ev y f = 0 := fun h => (kmul_eq_zero ((xz _).symm.trans ((has_ok o h).trans ev_nil))).resolve_left u
  exact x1 (by rw [← val_add, Dv.val, k h.1, k h.2.1, k h.2.2.1, k h.2.2.2.1, w4_zero])
theorem moveG_ok (w : Wd X y E C) {on a t} : ∀ {q}, (∀ x ∈ q, Anc y E C x t) → Sp (moveG X on a t q) fun _ => ev y on = 1 → Moves E C (a.w y) (t.w y)
  | none, _ => (tieb w.toOk).mono fun _ e u => by rw [weq (e u)]; exact fun _ _ _ d => d
  | some q, hq => Sp.any.bind fun g _ => (tieK w.toOk).bind fun _ e0 => (neIf_ok w.toOk).bind fun _ ne => (climb_ok w.toOk).bind fun _ hp => (tieb w.toOk).bind fun _ e =>
    (tieb w.toOk).mono fun _ e' u => by
    by_cases z : ev y g = 0
    · have : ev y (add g on) = 1 := by rw [ev_add, z, u, zx]
      exact under_mv w (hq q rfl) hp (e this) (ne this) (e' this)
    · rw [weq (e0 z)]; exact fun _ _ _ d => d
theorem liveG_ok (o : X.Ok y) {a} : ∀ {i}, Sp (liveG X a i) fun b => ev y b = 1 ∨ i ≠ 0 ∧ ev y b = 0
  | 0 => Sp.pure (.inl (ev_k o 1))
  | _ + 1 => (bitOn_ok o).mono fun _ h => h.symm.imp id fun h => ⟨nofun, h⟩
/-- A loose stamp at t on n parts at most, with the words ws. -/
def Acc (E : Env) (C : Ev → Prop) (base : Base) (t : W) (n : Nat) (ws : List W) : Prop :=
  ∃ A p, Der E C base (.loose (.stamp t A) p) ∧ Keyed E C p ∧ p.length ≤ n ∧ (p.flatMap (·.mem)).Perm (nz ws)
theorem slot_ok (w : Wd X y E C) {f dc dy t q i} (hb : Kids X f y E C base) (hd : dc ≤ 9) (hq : ∀ x ∈ q, Anc y E C x t) : Sp (slot X f dc dy t q i) fun s =>
    Chs y E C dy s.2 ∧ (Acc E C base (t.w y) 1 (s.1.map (·.w y)) ∨ i ≠ 0 ∧ nz (s.1.map (·.w y)) = []) := have o := w.toOk
  (head_ok o).bind fun h hh => (eqd_ok o).bind fun _ e => Sp.chk.bind fun _ hi => (chunksG_ok w).bind fun c ⟨c1, ⟨_, c2⟩, c3⟩ =>
    (nameG_ok w (m := nz (c.1.map (·.w y))) (by omega) c2 (by rw [c1]; exact c3)).bind fun n ⟨u, n1, n2⟩ => (liveG_ok o).bind fun on ho => (tieb o).bind fun _ e1 => (tieb o).bind fun _ e2 =>
    (tie1 o).bind fun _ e3 => (moveG_ok w hq).bind fun _ m => (chunksG_ok w).bind fun _ k => Sp.pure ⟨k, ho.imp (fun z => by
      have d := (hb i _ (of_decide_eq_true hi) (by rw [← e]; exact hh)).2.2
      rw [o15 ((int_inj (e2 z)).trans (ev_k o 15)), ← weq (e1 z)] at d
      exact ⟨_, _, (m z (.stamp · _) (fun _ _ _ => rfl) d).loosen u, .lst n1, Nat.le_refl _, by rw [lst_mem]; exact n2⟩)
      fun (z : i ≠ 0 ∧ ev y on = 0) => ⟨z.1, by rw [nil_eps w n1 (e3 z.2)] at n2; exact n2.nil_eq.symm⟩⟩
theorem acc_all {t} {α : Type} {g : α → List W} : ∀ {l : List α} {n ws}, n + l.length ≤ 64 → Acc E C base t n ws → (∀ s ∈ l, Acc E C base t 1 (g s) ∨ nz (g s) = []) →
    Acc E C base t (n + l.length) (ws ++ l.flatMap g)
  | [], _, _, _, h, _ => by simpa using h
  | s :: l, n, ws, hn, ⟨A, p, h1, h2, h3, h4⟩, h => by
    rw [List.length_cons] at hn
    rw [List.flatMap_cons, ← List.append_assoc, List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega]
    refine acc_all (by omega) ?_ fun s m => h s (List.mem_cons_of_mem _ m)
    rcases h s List.mem_cons_self with ⟨_, q, k1, k2, k3, k4⟩ | e
    · exact ⟨_, _, h1.stamps k1 (by omega), h2.app k2, by rw [List.length_append]; omega, by rw [List.flatMap_append, nz_append]; exact h4.append k4⟩
    · exact ⟨A, p, h1, h2, by omega, by rw [nz_append, e, List.append_nil]; exact h4⟩
theorem ch_app {t m} : ∀ {l s u}, Ch y E C s l u → Ch y E C u m t → Ch y E C s (l ++ m) t
  | [], _, _, h, k => by cases h; exact k
  | _ :: _, _, _, ⟨h1, s, h2, h3⟩, k => ⟨h1, s, h2, ch_app h3 k⟩
theorem ancG_ok (w : Wd X y E C) {t} : ∀ {b}, Sp (ancG X t b) fun q => ∀ x ∈ q, Anc y E C x t
  | false => Sp.pure fun _ h => by cases h
  | true => (anchorG_ok w).bind fun _ h => Sp.pure fun _ e => by cases e; exact h
theorem outs_tre {d} : ∀ {s : List (List Dv × List Dv × List (Dv × Dv) × Dv)}, (∀ x ∈ s, Chs y E C d x.2) →
    ∃ ms, All2 (fun (a : Dv) => Tre cf E C d (a.w y)) (s.map (·.2.2.2)) ms ∧ ms.flatten = nz ((s.flatMap (·.2.1)).map (·.w y))
  | [], _ => ⟨[], .nil, rfl⟩
  | r :: c, h => by
    obtain ⟨ms, a, b⟩ := outs_tre (s := c) fun r m => h r (List.mem_cons_of_mem _ m)
    exact ⟨_ :: ms, .cons (h r List.mem_cons_self).2.2 a, by rw [List.flatten_cons, b, List.flatMap_cons, List.map_append, nz_append]⟩
theorem wide_ok {sp lv dc dy} (h1 : dc ≤ 9) (h2 : dy + lv ≤ 9) (h3 : 2 ^ lv ≤ 64) : App.Sound (wide sp lv dc dy) := fun X f y E C base w _ hb => by
  have o := w.toOk
  refine (Sp.mapM fun _ _ => head_ok o).bind fun _ _ => pub_ok o fun x => Sp.seek.bind fun _ _ => (ancG_ok w).bind fun q hq => (slot_ok w hb h1 hq).bind fun a ha =>
    (Sp.mapM fun _ _ => slot_ok w hb h1 hq).bind fun s hs => ?_
  have p := Nat.two_pow_pos lv
  have ls : s.length = 2 ^ lv - 1 := hs.len.symm.trans List.length_range'
  obtain ⟨ms, m1, m2⟩ := outs_tre (s := a :: s) (List.forall_mem_cons.mpr ⟨ha.1, fun r m => let ⟨_, _, h, _⟩ := hs.right r m; h.1⟩)
  obtain ⟨a1, ⟨_, a2⟩, _⟩ := ha.1
  obtain ⟨A, ps, d, k1, _, k2⟩ := acc_all (g := fun s => s.1.map (·.w y)) (l := s) (by omega) (ha.2.resolve_right fun h => h.1 rfl)
    fun r m => let ⟨_, _, h, _⟩ := hs.right r m; h.2.imp id (·.2)
  refine (upG_ok Tre.node w m1 (by rw [List.length_map, List.length_cons]; omega)).bind fun t ⟨t1, t2, t3⟩ =>
    (nameG_ok w (m := ms.flatten) (by rw [List.length_append]; omega) (ch_app a2 t2) (by rw [List.length_append, a1, t1]; exact t3)).bind fun n ⟨u, n1, n2⟩ =>
    (out_ok o).bind fun _ e => (netK_ok o).mono fun _ net => ?_
  rw [List.flatMap_cons, List.map_append, List.map_flatMap, ← m2] at net
  rw [e]; refine ⟨fit0 (ev_k o 15), deep0 (ev_k o 15), ?_⟩
  rw [o15 (ev_k o 15)]; exact d.exact1 rfl k1 n1 (k2.trans (net.trans n2.symm))
theorem planWr_ok : Plan.Sound planWr := fun _ a ha => by cases List.mem_singleton.mp ha; exact wide_ok (by decide) (by decide) (by decide)
theorem planWc_ok : Plan.Sound planWc := fun _ a ha => by cases List.mem_singleton.mp ha; exact wide_ok (by decide) (by decide) (by decide)
end PrimeDesign.CircuitLink.FundsRows
#print axioms PrimeDesign.CircuitLink.FundsRows.planWr_ok
