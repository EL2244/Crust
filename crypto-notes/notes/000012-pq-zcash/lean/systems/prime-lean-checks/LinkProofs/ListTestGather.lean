import LinkProofs.PairLists
import LinkProofs.SwitchingNetworks
/-! The list test; row Gather. -/
namespace PrimeDesign.CircuitLink
variable {X : Ctx} {y : Tab} {E : Env} {C : Ev → Prop}
attribute [local irreducible] swap Dv.val ev md
theorem key_lst {k n l} (h : Ok E C ((Op.list k l).name cf) n) : Ok E C ((lst k n l).key cf) [1, n] :=
  ok_bind.mpr ⟨n, h, ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_pure.mpr rfl⟩⟩
theorem nz_len (l : List W) : (nz l).length ≤ l.length := List.length_filter_le ..
theorem words_mem : ∀ l : List W, (l.map Part.word).flatMap (·.mem) = nz l
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.flatMap_cons, words_mem l]; exact (nz_append (l := [x])).symm
theorem Der.one {base wt x o} (h1 : Der E C base x) (h2 : Ok E C (PrimeDesign.step cf wt (some x) none) o) : Der E C base o :=
  .step wt _ _ (fun _ e => Option.some.inj e ▸ h1) (fun _ e => by cases e) h2
theorem Der.two {base wt x u o} (h1 : Der E C base x) (h3 : Der E C base u) (h2 : Ok E C (PrimeDesign.step cf wt (some x) (some u)) o) : Der E C base o :=
  .step wt _ _ (fun _ e => Option.some.inj e ▸ h1) (fun _ e => Option.some.inj e ▸ h3) h2
theorem cat_ok {p q : List PrimeDesign.Part} (h : p.length + q.length ≤ 64) : Ok E C (cat p q) (p ++ q) :=
  ok_bind.mpr ⟨(), ok_need.mpr (by first | omega | (rw [List.length_append]; omega)), ok_pure.mpr rfl⟩
theorem Der.loosen {base a Y} (l) (h : Der E C base (.stamp a Y)) : Der E C base (.loose (.stamp a Y) [lst .wd Y l]) := h.one (wt := .loosen l) (ok_pure.mpr rfl)
theorem Der.stamps {base a Y Y' p q} (h : Der E C base (.loose (.stamp a Y) p)) (h' : Der E C base (.loose (.stamp a Y') q)) (n : p.length + q.length ≤ 64 := by simp) :
    Der E C base (.loose (.stamp a 0) (p ++ q)) :=
  h.two h' (wt := .merge ⟨0, [], [], [], 0⟩) (ok_bind.mpr ⟨(), ok_need.mpr rfl, ok_bind.mpr ⟨_, cat_ok n, ok_pure.mpr rfl⟩⟩)
theorem Der.spend {base id n0 n1 a pk v th ak nk t sw al rk d} (h : Der E C base (.sph id n0 n1 a pk v)) (c1 : Hs E C .pk [ak, nk] pk) (z0 : n0 ≠ 0) (z1 : n1 ≠ 0)
    (c2 : Hs E C .sp [th, id] al) (c3 : Hs E C .rk [al, ak] rk) (hd : Ok E C (dRoot rk t (turn sw (n0, n1))) d) : Der E C base (.loose (.act a (.ofNat 72 v) 0) [.word d]) :=
  h.one (wt := .soft (.spendRoot th ak nk t sw)) (ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr c1, ok_bind.mpr ⟨(),
    ok_need.mpr ⟨rfl, z0, z1⟩, ok_bind.mpr ⟨_, ok_bind.mpr ⟨_, ok_h.mpr c2, ok_h.mpr c3⟩, hd⟩⟩⟩, ok_pure.mpr rfl⟩)
theorem obj12 {x : Hd} (h : x.t = 12) : x.obj = .sph (swap x.c) (swap x.a) (swap x.e) (swap x.b) (swap x.d) x.i.toNat := by unfold Hd.obj; rw [h]; rfl
theorem obj13 {x : Hd} (h : x.t = 13) : x.obj = .ouh (swap x.a) (swap x.b) x.i.toNat := by unfold Hd.obj; rw [h]; rfl
theorem obj14 {x : Hd} (h : x.t = 14) : x.obj = .act (swap x.b) (.ofNat 72 (x.i.toNat + 2 ^ 64 * x.j.toNat)) (swap x.c) := by unfold Hd.obj; rw [h]; rfl
theorem obj15 {x : Hd} (h : x.t = 15) : x.obj = .stamp (swap x.b) (swap x.c) := by unfold Hd.obj; rw [h]; rfl
theorem obj16 {x : Hd} (h : x.t = 16) : x.obj = .auths (swap x.d) (swap x.e) (swap x.c) := by unfold Hd.obj; rw [h]; rfl
theorem obj18 {x : Hd} (h : x.t = 18) : x.obj = .bun (swap x.b) (swap x.d) (swap x.c) := by unfold Hd.obj; rw [h]; rfl
theorem hf12 {x : HF} (h : ev y x.t = 12) : (x.val y).obj = .sph (x.c.w y) (x.a.w y) (x.e.w y) (x.b.w y) (x.d.w y) (ev y x.i).toNat := obj12 h
theorem hf13 {x : HF} (h : ev y x.t = 13) : (x.val y).obj = .ouh (x.a.w y) (x.b.w y) (ev y x.i).toNat := obj13 h
theorem hf14 {x : HF} (h : ev y x.t = 14) : (x.val y).obj = .act (x.b.w y) (.ofNat 72 ((ev y x.i).toNat + 2 ^ 64 * (ev y x.j).toNat)) (x.c.w y) := obj14 h
theorem hf15 {x : HF} (h : ev y x.t = 15) : (x.val y).obj = .stamp (x.b.w y) (x.c.w y) := obj15 h
theorem hf16 {x : HF} (h : ev y x.t = 16) : (x.val y).obj = .auths (x.d.w y) (x.e.w y) (x.c.w y) := obj16 h
theorem hf18 {x : HF} (h : ev y x.t = 18) : (x.val y).obj = .bun (x.b.w y) (x.d.w y) (x.c.w y) := obj18 h
theorem w_d0 : d0.w y = 0 := by rw [Dv.w, val_d0, swap_zero]
theorem out_has (o : X.Ok y) {base} {t : K} {h x : HF} (ht : ev y x.t = t) (d : Der E C base (x.val y).obj) (h1 : 12 ≤ t.toNat ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 17 := by decide) :
    Sp (out X h x) fun _ => Has E C base (h.val y) := (out_ok o).mono fun _ e => e ▸ ⟨fit0 ht h1.1, deep0 ht h1.2, d⟩
theorem actOut_ok (o : X.Ok y) {base h i j} {a A : Dv} (d : Der E C base (.act (a.w y) (.ofNat 72 ((ev y i).toNat + 2 ^ 64 * (ev y j).toNat)) (A.w y))) :
    Sp (actOut X h i j a A) fun _ => Has E C base (h.val y) := out_has o (ev_k o 14) (by rw [hf14 (ev_k o 14)]; exact d)
theorem stampOut_ok (o : X.Ok y) {base h} {a A : Dv} (d : Der E C base (.stamp (a.w y) (A.w y))) :
    Sp (stampOut X h a A) fun _ => Has E C base (h.val y) := out_has o (ev_k o 15) (by rw [hf15 (ev_k o 15)]; exact d)
theorem bunOut_ok (o : X.Ok y) {base h} {a A z : Dv} (d : Der E C base (.bun (a.w y) (z.w y) (A.w y))) :
    Sp (bunOut X h a A z) fun _ => Has E C base (h.val y) := out_has o (ev_k o 18) (by rw [hf18 (ev_k o 18)]; exact d)
theorem w_ne {a : Dv} (h : a.val y ≠ 0) : a.w y ≠ 0 := fun e => h (swap_inj (e.trans swap_zero.symm))
theorem dg_ok (w : Wd X y E C) {rk t p q} : Sp (dg X rk t p q) fun d => p.w y ≠ 0 ∧ q.w y ≠ 0 ∧ ∃ (u : Dv) (sw : Bool), Ok E C (dRoot (rk.w y) ((t.getD u).w y) (turn sw (p.w y, q.w y))) (d.w y) := by
  refine (nzd_ok w.toOk).bind fun _ n1 => (nzd_ok w.toOk).bind fun _ n2 => (gate_ok w.toOk).bind fun g hg => (hh_ok w.toOk).bind ?_
  rintro ⟨u, o⟩ ⟨⟨v, (rfl : u = _), f⟩, cl⟩
  obtain ⟨x, rfl⟩ : ∃ x, v = [t.getD x, p.add g.2, q.add g.2] := by
    cases t with
    | none => obtain ⟨x, _, rfl, _, rfl, _, rfl, rfl⟩ := f; exact ⟨x, rfl⟩
    | some x => obtain ⟨_, rfl, _, rfl, _, rfl, rfl⟩ := f; exact ⟨x, rfl⟩
  have hs : Hs E C .dg [rk.w y, (t.getD x).w y, (p.add g.2).w y, (q.add g.2).w y] (o.w y) := cl.w w
  refine Sp.pure ⟨w_ne n1, w_ne n2, x, ?_⟩
  rcases hg with ⟨_, e⟩ | ⟨_, e⟩
  · rw [w_eq (a := p.add g.2) (b := p) (by rw [val_add, e, xz]), w_eq (a := q.add g.2) (b := q) (by rw [val_add, e, xz])] at hs
    exact ⟨false, ok_h.mpr hs⟩
  · rw [w_eq (a := p.add g.2) (b := q) (by rw [val_add, e, val_add, ← BitVec.xor_assoc, xs, zx]),
      w_eq (a := q.add g.2) (b := p) (by rw [val_add, e, val_add, BitVec.xor_comm (p.val y), ← BitVec.xor_assoc, xs, zx])] at hs
    exact ⟨true, ok_h.mpr hs⟩
theorem nil_eps (w : Wd X y E C) {k l} {n : Dv} (h : Ok E C ((Op.list k l).name cf) (n.w y)) (e : n.val y = (X.cw (eps X.z k)).val y) : nz l = [] :=
  eps_mem w (by rw [Dv.w, e, val_cw w.toOk] at h; exact h)
theorem Der.loose {base} {o : O} {k A f} (l) (h : Der E C base o) (n : o.named = pure (k, A, f) := by rfl) : Der E C base (.loose o [lst k A l]) :=
  h.one (wt := .loosen l) (ok_bind.mpr ⟨_, n ▸ ok_pure.mpr rfl, ok_pure.mpr rfl⟩)
def Keyed (E : Env) (C : Ev → Prop) (p : List PrimeDesign.Part) : Prop := ∀ q ∈ p, ∃ k, Ok E C (q.key cf) k
theorem Keyed.nil : Keyed E C [] := fun _ m => by cases m
theorem Keyed.words {ws : List W} : Keyed E C (ws.map .word) := fun q m => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact ⟨_, ok_pure.mpr rfl⟩
theorem Keyed.app {p q} (h1 : Keyed E C p) (h2 : Keyed E C q) : Keyed E C (p ++ q) := fun u m => (List.mem_append.mp m).elim (h1 u) (h2 u)
theorem Keyed.lst {k n l} (h : Ok E C ((Op.list k l).name cf) n) : Keyed E C [lst k n l] := List.forall_mem_singleton.mpr ⟨_, key_lst h⟩
theorem lst_mem {k n l} : [lst k n l].flatMap (·.mem) = nz l := List.append_nil _
theorem Der.exact {base} {o : O} {k A f p Y lY} {ds : List (W × List W)} (h : Der E C base (.loose o p)) (n : o.named = pure (k, A, f)) (h0 : k = .wd ∨ ∀ d ∈ ds, nz d.2 = [])
    (h1 : Keyed E C (p ++ lst k Y lY :: ds.map fun d => lst k d.1 d.2)) (h2 : (p.flatMap (·.mem)).Perm ((lst k Y lY :: ds.map fun d => lst k d.1 d.2).flatMap (·.mem))) :
    Der E C base (f Y) :=
  let ⟨_, a⟩ := All2.of_forall h1
  h.one (wt := .exact ⟨0, [], [], lY, Y⟩ ds) (ok_bind.mpr ⟨_, n ▸ ok_pure.mpr rfl, ok_bind.mpr ⟨_, ok_mapM.mpr a, ok_bind.mpr ⟨(), ok_need.mpr ⟨h0, h2⟩, ok_pure.mpr rfl⟩⟩⟩)
theorem Der.exact1 {base} {o : O} {k A f p Y lY} (h : Der E C base (.loose o p)) (n : o.named = pure (k, A, f)) (h1 : Keyed E C p) (hY : Ok E C ((Op.list k lY).name cf) Y)
    (h2 : (p.flatMap (·.mem)).Perm (nz lY)) : Der E C base (f Y) := h.exact (ds := []) n (.inr nofun) (h1.app (.lst hY)) (lst_mem ▸ h2)
theorem nz_zero (n : Nat) : nz (List.replicate n 0) = [] := by simp [nz]
/-- The words under L, R and ws are those under Y, D. -/
def Ex (y : Tab) (s : Sm) (ws : List W) : Prop := (nz (s.xw.map (·.w y)) ++ nz ws).Perm (nz (s.yw.map (·.w y)))
theorem Ex.perm {s ws vs} (h : Ex y s ws) (p : (nz vs).Perm (nz ws)) : Ex y s vs := (p.append_left _).trans h
theorem extra_ok (o : X.Ok y) {s : Sm} {l} : Sp (extra X s l) fun _ => Ex y s (l.map (·.w y)) := by
  unfold extra; split <;> [refine (netG_ok o).mono fun _ e => ?_; refine (netK_ok o).mono fun _ e => ?_] <;>
    rwa [List.map_append, List.map_append, nz_append, nz_append, List.map_replicate, w_d0, nz_zero, List.append_nil] at e
/-- A loose object on p and the added words is tied to the name Y. -/
def Fin (y : Tab) (E : Env) (C : Ev → Prop) (s : Sm) (k : Kind) (p : List PrimeDesign.Part) : Prop := ∀ {base} {o : O} {A f ws}, Ex y s ws →
  Der E C base (.loose o (p ++ ws.map .word)) → o.named = pure (k, A, f) → Der E C base (f (s.Y.w y))
theorem sums_fin (w : Wd X y E C) {k} : Sp (sums X k) fun s => ∃ lD lL lR, Ok E C ((Op.list k lD).name cf) (s.D.w y) ∧
    Ok E C ((Op.list k lL).name cf) (s.L.w y) ∧ Ok E C ((Op.list k lR).name cf) (s.R.w y) ∧
    ∀ {p}, k = .wd ∨ nz lD = [] → Keyed E C p → p.flatMap (·.mem) = nz lL ++ nz lR → Fin y E C s k p :=
  (pair_ok w (by split <;> decide)).bind fun a ha => (pair_ok w (by split <;> decide)).bind fun b hb => by
  generalize ite (255 < X.one) 3 9 = d at *
  simp only
  split <;> [(rename' a => p, b => r); (rename' a => r, b => p, ha => hb, hb => ha)] <;> obtain ⟨lY, lD, p1, p2, p3, _⟩ := ha <;> obtain ⟨lL, lR, r1, r2, r3, _⟩ := hb <;>
  exact Sp.pure ⟨lD, lL, lR, p2, r1, r2, fun h0 hk e _ _ _ _ _ ex d nm => d.exact (ds := [(p.2.1.w y, lD)]) nm (h0.imp id List.forall_mem_singleton.mpr)
      ((hk.app .words).app ((Keyed.lst p1).app (.lst p2))) (by
        rw [List.flatMap_append, e, words_mem, List.flatMap_cons, List.map_singleton, lst_mem]; exact ((r3.symm.append_right _).trans ex).trans p3)⟩
theorem lone_ok (w : Wd X y E C) {k} : Sp (lone X k) fun s => Fin y E C s k [] :=
  (sums_fin w).bind fun _ ⟨_, _, _, hD, hL, hR, f⟩ => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (eqd_ok w.toOk).bind fun _ e3 =>
    Sp.pure (f (.inr (nil_eps w hD e1)) .nil (by rw [nil_eps w hL e2, nil_eps w hR e3]; rfl))
theorem left_ok (w : Wd X y E C) {l} : Sp (left X l) fun s => ∃ lL, Fin y E C s .act [lst .act (l.c.w y) lL] :=
  (sums_fin w).bind fun _ ⟨_, lL, _, hD, hL, hR, f⟩ => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (eqd_ok w.toOk).bind fun _ e3 =>
    Sp.pure ⟨lL, f (.inr (nil_eps w hD e1)) (.lst (w_eq e2 ▸ hL)) (by rw [nil_eps w hR e3, lst_mem, List.append_nil])⟩
theorem both_ok (w : Wd X y E C) {l r} : Sp (both X l r) fun s => ∃ lL lR, ∀ {base} {o : O} {A f},
    Der E C base (.loose o ([lst .act (l.c.w y) lL] ++ [lst .act (r.c.w y) lR])) → o.named = pure (.act, A, f) → Der E C base (f (s.Y.w y)) :=
  (sums_fin w).bind fun _ ⟨_, lL, lR, hD, hL, hR, f⟩ => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (eqd_ok w.toOk).bind fun _ e3 =>
    (extra_ok w.toOk).bind fun _ ex => Sp.pure ⟨lL, lR, fun d n => f (.inr (nil_eps w hD e1)) ((Keyed.lst (w_eq e2 ▸ hL)).app (.lst (w_eq e3 ▸ hR)))
      (by rw [List.flatMap_append, lst_mem, lst_mem]) ex (by rw [List.map_nil, List.map_nil, List.append_nil]; exact d) n⟩
theorem root_words {k ws} {x : Sub} {r} (h1 : (nz x.l).Perm ws) (h2 : Ok E C (chunks cf x.e x.l) r) : Ok E C (x.root cf k (ws.map .word)) r := by
  have : ∀ (f : PrimeDesign.Part → Pg W), (∀ u, f (.word u) = pure u) → ∀ l : List W, Ok E C ((l.map .word).mapM f) l := fun f hf l => ok_mapM.mpr (by
    induction l with
    | nil => exact .nil
    | cons u l ih => exact .cons (hf u ▸ ok_pure.mpr rfl) ih)
  unfold Sub.root; split
  · rename_i e; cases ws <;> cases e
  · exact ok_bind.mpr ⟨_, this _ (fun _ => rfl) ws, ok_bind.mpr ⟨(), ok_need.mpr h1, h2⟩⟩
theorem Der.pack {base} {o : O} {k A f ws u r n} (h : Der E C base (.loose o (ws.map .word))) (nm : o.named = pure (k, A, f)) (h1 : (nz u).Perm ws) (h2 : u.length = 16)
    (h3 : Hs E C .ch u r) (h4 : Hs E C .list [k.w, num 0, r] n) : Der E C base (f n) := h.one (wt := .pack ⟨0, 0, 0, u⟩) (ok_bind.mpr ⟨_, nm ▸ ok_pure.mpr rfl,
  ok_bind.mpr ⟨r, root_words h1 (ok_bind.mpr ⟨(), ok_need.mpr h2, ok_h.mpr h3⟩), ok_bind.mpr ⟨n, ok_bind.mpr ⟨(), ok_need.mpr (Nat.zero_le _), ok_h.mpr h4⟩, ok_pure.mpr rfl⟩⟩⟩)
theorem oneChunk_ok (w : Wd X y E C) {k l} (hl : l.length ≤ 16 := by simp) : Sp (oneChunk X k l) fun n => ∀ {base} {o : O} {A f}, 0 ∉ l.map (·.w y) →
    Der E C base (.loose o ((l.map (·.w y)).map .word)) → o.named = pure (k, A, f) → Der E C base (f (n.w y)) :=
  have e : (l ++ List.replicate (16 - l.length) d0).length = 16 := by rw [List.length_append, List.length_replicate]; omega
  (h1_ok w (by rw [e]; rfl)).bind fun r hr => (h1_cl w.toOk).mono fun n hn _ _ _ _ z d nm => d.pack nm (by
    rw [List.map_append, nz_append, nz_self z, List.map_replicate, w_d0]; simp [nz]) (by rwa [List.length_map]) hr (hn.hs w (by
      rw [Dv.w, list_frame k (Nat.zero_le 9)]; simp only [List.map_cons, List.map_nil, int, Dv.val, ev_k w.toOk, ev_nil]; rfl))
theorem gather_core (w : Wd X y E C) {base} {l r o : HF} (l2 : Der E C base (.stamp (l.b.w y) (l.c.w y))) (r2 : Der E C base (.stamp (r.b.w y) (r.c.w y))) :
    Sp (gather X l r o) fun _ => Has E C base (o.val y) :=
  (sums_fin w).bind fun s ⟨_, lL, lR, _, hL, hR, f⟩ => (eqd_ok w.toOk).bind fun _ e1 => (eqd_ok w.toOk).bind fun _ e2 => (extra_ok w.toOk).bind fun _ ex =>
    (eqd_ok w.toOk).bind fun _ e3 => stampOut_ok w.toOk (f (.inl rfl) ((Keyed.lst hL).app (.lst hR)) (by rw [List.flatMap_append, lst_mem, lst_mem]) (o := .stamp (l.b.w y) 0) ex (by
      rw [w_eq e1, w_eq e2, List.map_nil, List.map_nil, List.append_nil]; rw [← w_eq e3] at r2; exact (l2.loosen lL).stamps (r2.loosen lR)) rfl)
theorem gather_ok : Rule.Sound ⟨15, 15, gather⟩ := fun _ _ _ _ _ _ _ _ w _ hl hr =>
  gather_core w (hf15 (hl (by decide)).1 ▸ (hl (by decide)).2.2.2) (hf15 (hr (by decide)).1 ▸ (hr (by decide)).2.2.2)
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.gather_ok
