import Proofs.LiveJoin
/-! The lines of a pressed group, and what ready says of them. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist} {o : Order}
theorem line_tot {G : Group} {avk m t : W} {e : Nat} {y : Item} {w : Link} (ha : Ok E C G.acct.avk avk) (ht : Ok E C o.x.txid t) (h1 : Ok E C (G.link y) w) :
    Tot E C (line o G avk m t e y) (fun l => (l.it = y ∧ l.avk = avk ∧ l.acct = G.acct) ∧ (l.fee, l.w) = w ∧ LnF c E C o m e l) 16 := by
  simp only [Group.link, ok_bind, ok_h, ok_need, ok_ite, ok_pure, ok_mapM] at h1
  obtain ⟨_, ⟨b1, b3, _⟩, ak, h2, h3⟩ := h1
  unfold line
  refine Tot.h_ fun nk hnk => Tot.h_ fun cm hcm => Tot.h_ fun mk hmk => ?_
  cases hr : y.role <;> simp only [hr, reduceCtorEq, false_and, true_and, not_true, not_false_eq_true, or_false, false_or, decide_true, decide_false, Act.rk, rkIn, rkOut,
    Note.fcw, ok_bind, ok_h, ok_need, ok_pure, ite_true, ite_false, Bool.false_eq_true] at h3 ⊢
  · obtain ⟨_, rfl, w', ⟨_, _, cm', c1, al, c3, c4⟩, rfl⟩ := h3
    cases c1.fn (ok_h.mpr hcm)
    cases ho : y.own with
    | none => exact absurd ho (b3 hr)
    | some j =>
      rw [ho] at h2 hnk
      cases h2 with
      | cons h2 _ =>
      obtain ⟨q, h4, _, h5, rfl⟩ := h2
      have h6 := h4
      simp only [Acct.addr, ok_bind, ok_h, ok_pure] at h6
      obtain ⟨_, d1, beta, d2, au, d3, _, d4, pk, d5, rfl⟩ := h6
      cases d1.fn ha; cases d4.fn hnk; cases h5
      exact d2.k_ <| d3.k_ <| c3.k_ <| c4.k_ <| Tot.h_ fun n0 e0 => Tot.h_ fun n1 e1 => Tot.h_ fun d e2 => Tot.h_ fun ar e3 => .pure ⟨⟨rfl, rfl, rfl⟩, by simp [Ln.fee, hr],
        b1, c1, ⟨ht, rfl⟩, ok_h.mpr hmk, d3, by simpa [Ln.fee, hr] using c4, by simpa [Ln.fee, hr, aRoot] using e3,
        fun _ => ⟨by simp only [ho]; exact h4, d5, c3, ok_h.mpr e0, ok_h.mpr e1⟩, fun h => by simp [hr] at h, fun _ => ok_h.mpr e2, fun h => by simp [hr] at h⟩
  · obtain ⟨_, d1, beta, d2, au, d3, w', ⟨_, _, al, c3, c4⟩, rfl⟩ := h3
    cases d1.fn ha
    exact d2.k_ <| d3.k_ <| c3.k_ <| c4.k_ <| Tot.h_ fun n1 e1 => Tot.h_ fun n0 e0 => Tot.h_ fun d e2 => Tot.h_ fun ar e3 => .pure ⟨⟨rfl, rfl, rfl⟩, by simp [Ln.fee, hr],
      b1, ok_h.mpr hcm, ⟨ht, rfl⟩, ok_h.mpr hmk, d3, by simpa [Ln.fee, hr] using c4, by simpa [Ln.fee, hr, aRoot] using e3,
      fun h => by simp [hr] at h, fun _ => ⟨c3, ok_h.mpr e1, e0⟩, fun _ => ok_h.mpr e2, fun h => by simp [hr] at h⟩
  · obtain ⟨_, d1, beta, d2, au, d3, w', ⟨_, c5, r, c2, al, c3, c4⟩, rfl⟩ := h3
    cases d1.fn ha
    simp only [Note.change, bind_assoc, pure_bind]
    exact d2.k_ <| d3.k_ <| c2.k_ <| c3.k_ <| c4.k_ <| Tot.h_ fun cg eg => Tot.h_ fun n0 e0 => Tot.h_ fun d e2 => Tot.h_ fun ar e3 => .pure ⟨⟨rfl, rfl, rfl⟩, by simp [Ln.fee, hr],
      b1, ok_h.mpr hcm, ⟨ht, rfl⟩, ok_h.mpr hmk, d3, by simpa [Ln.fee, hr] using c4, by simpa [Ln.fee, hr, aRoot] using e3,
      fun h => by simp [hr] at h, fun h => by simp [hr] at h, fun h => absurd hr h,
      fun _ => ⟨ok_bind.mpr ⟨(), ok_need.mpr c5, ok_bind.mpr ⟨r, ok_h.mpr c2, ok_bind.mpr ⟨al, ok_h.mpr c3, ok_h.mpr c4⟩⟩⟩,
        ⟨_, ok_bind.mpr ⟨cg, ok_h.mpr eg, ok_pure.mpr rfl⟩, ok_h.mpr e0⟩, ok_h.mpr e2⟩⟩
/-- What ready says of group g and its words. -/
def Gr (c : Cfg) (E : Env) (C : Ev → Prop) (o : Order) (g : Group × List (Nat × Str)) (ws : List Link) : Prop := ∃ c0 M,
  Ok E C (g.1.items.mapM g.1.link) ws ∧ Hs E C .c0 [] c0 ∧ Ok E C (approval g.1.acct o.x c0 ws) M ∧ ws ≠ [] ∧
  g.2.length = g.1.acct.t ∧ (g.2.map (·.1)).Pairwise (· < ·) ∧ ∀ k ∈ g.2, ∃ y, g.1.acct.ks[k.1]? = some y ∧ E.vf g.1.acct.alg y.1 M k.2
theorem Gr.fn {g ws ws'} (h1 : Gr c E C o g ws) (h2 : Gr c E C o g ws') : ws = ws' :=
  let ⟨_, _, a, _⟩ := h1; let ⟨_, _, b, _⟩ := h2; a.fn b
structure GpF (c : Cfg) (E : Env) (C : Ev → Prop) (o : Order) (m : W) (e : Nat) (p : Gp) : Prop where
  pol : PolF E C p.a p.z p.ls
  avk : p.z.m = m ∧ Ok E C p.a.avk p.z.avk ∧ Hs E C .on [p.z.avk, m] p.u
  sg : ∃ M, Hs E C .msg [p.z.m, p.z.cl, p.z.avk] M ∧ p.sg.length = p.a.t ∧ (p.sg.map (·.1)).Pairwise (· < ·) ∧
    ∀ k ∈ p.sg, ∃ y, p.a.ks[k.1]? = some y ∧ E.vf p.a.alg y.1 M k.2
  ne : p.ls ≠ []
  ls : ∀ l ∈ p.ls, LnF c E C o m e l ∧ l.avk = p.z.avk ∧ l.acct = p.a
theorem lines1_tot {e : Nat} {g ws m t} (h0 : Gr c E C o g ws) (a0 : Ok E C o.x.m m) (h5 : Ok E C o.x.txid t) :
    Tot E C (lines1 o m t e g) (fun p => GpF c E C o m e p ∧ p.a = g.1.acct ∧ p.ls.map (·.it) = g.1.items ∧ p.ls.map (fun l => (l.fee, l.w)) = ws)
      (64 + g.1.items.length * 17) := by
  obtain ⟨c0, M, h1, h2, h3, h7, h8⟩ := h0
  simp only [approval, ok_bind, ok_h] at h3
  obtain ⟨_, a1, cl, a2, avk, a3, a4⟩ := h3
  cases a1.fn a0
  have a5 := a3
  simp only [Acct.avk, ok_bind, ok_h, ok_need] at a5
  obtain ⟨_, b0, ls, b1, kr, b2, hv, b3, b4⟩ := a5
  have h1 := ok_mapM.mp h1
  unfold lines1
  refine b1.k_ (n := 32) ((Cost.mapM (n := 1) fun _ _ => Cost.h).le) <|
    b2.k_ (n := 15) (tree_cost (k := 0) fun _ => .pure) <| b3.k_ <| b4.k_ <|
    (Tot.mapM (R := fun y l => (l.it = y ∧ l.avk = avk ∧ l.acct = g.1.acct) ∧ Ok E C (g.1.link y) (l.fee, l.w) ∧ LnF c E C o m e l) (n := 16)
      fun y hy => let ⟨w, _, hw, _⟩ := h1.left y hy; (line_tot a3 h5 hw).mono (fun _ _ h => ⟨h.1, h.2.1 ▸ hw, h.2.2⟩) (Nat.le_refl _)).then fun l _ hl => ?_
  have e1 : l.map (fun l => (l.fee, l.w)) = ws := by
    simpa using (All2.map_eq (g := id)).mp ((hl.flip.comp h1.flip).imp fun _ _ ⟨_, a, b⟩ => a.2.1.fn b)
  have e2 : l.map (·.it) = g.1.items := by simpa using (All2.map_eq (g := id)).mp (hl.flip.imp fun _ _ a => a.1.1)
  have := h1.len
  exact h2.k_ <| Ok.k_ (n := g.1.items.length) (e1 ▸ a2) (links_cost.le (by simp [← e2])) <| Tot.h_ fun u hu => .pure
    ⟨⟨⟨by dsimp only; omega, ok_mapM.mp b1, b2, b4, h2, e1 ▸ a2⟩, ⟨rfl, a3, hu⟩, ⟨M, a4, h8⟩, fun (k : l = []) => h7 (by rw [← e1, k]; rfl),
      fun x hx => let ⟨_, _, h, _⟩ := hl.right x hx; ⟨h.2.2, h.1.2⟩⟩, rfl, e2, e1⟩
theorem lines_tot {e : Nat} {wss m} (h1 : All2 (Gr c E C o) o.gs wss) (a0 : Ok E C o.x.m m) (h2 : Cost E o.x.m (2 ^ 16)) (h3 : o.items.length ≤ 2 ^ 15) :
    Tot E C (lines o e) (fun z => z.2 = z.1.flatMap (·.ls) ∧ z.2.map (fun l => (l.fee, l.w)) = wss.flatten ∧
      All2 (fun g p => GpF c E C o m e p ∧ p.a = g.1.acct ∧ p.ls.map (·.it) = g.1.items) o.gs z.1) (2 ^ 17 + o.gs.length * 2 ^ 20) := by
  obtain ⟨t, hm⟩ := m_txid a0
  unfold lines
  refine a0.k_ h2 <| hm.k_ (c_txid _) <| (Tot.mapM (n := 2 ^ 20) (R := fun g p => (GpF c E C o m e p ∧ p.a = g.1.acct ∧ p.ls.map (·.it) = g.1.items) ∧
    Gr c E C o g (p.ls.map fun l => (l.fee, l.w))) fun g hg => ?_).then fun zs _ hz => .pure ⟨rfl, ?_, hz.imp fun _ _ h => h.1⟩
  · obtain ⟨ws, _, hw, _⟩ := h1.left g hg
    have : g.1.items.length ≤ o.items.length := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun g : Group × List (Nat × Str) => g.1.items) hg)).length_le
    exact (lines1_tot hw a0 hm).mono (fun _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2 ▸ hw⟩) (by omega)
  · rw [List.map_flatMap, List.flatMap_def]
    exact congrArg _ (by simpa using (All2.map_eq (g := id)).mp ((hz.flip.comp h1.flip).imp fun _ _ ⟨_, a, b⟩ => a.2.fn b))
/-- A whole group is one fee line and the actions in wire order. -/
theorem shape {ls : List Ln} {fcw : W} {rks : List W} (h1 : (ls.map fun l => (l.fee, l.w)).Perm ((true, fcw) :: rks.map (false, ·))) (h2 : rks.Pairwise (· < ·)) :
    ∃ f, ls.filter (·.fee) = [f] ∧ f.w = fcw ∧ ls.Perm (f :: order ls) ∧ (order ls).map (·.w) = rks ∧ ∀ l ∈ order ls, l ∈ ls ∧ l.fee = false := by
  have p0 : (order ls).Perm (ls.filter (!·.fee)) := List.mergeSort_perm _ _
  have p1 := (h1.filter (·.1)).map (·.2)
  have p2 := (h1.filter (!·.1)).map (·.2)
  simp only [List.filter_map, List.map_map, List.filter_cons, Function.comp_def, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
    show rks.filter (fun _ => false) = [] by simp, show rks.filter (fun _ => true) = rks by simp, List.map_cons, List.map_id', List.perm_singleton] at p1 p2
  obtain ⟨f, e1, e2⟩ := List.map_eq_singleton_iff.mp p1
  refine ⟨f, e1, e2, ?_, ?_, fun l hl => by simpa using p0.subset hl⟩
  · have := (List.filter_append_perm (·.fee) ls).symm; rw [e1] at this; exact this.trans (p0.symm.cons f)
  · refine ((p0.map _).trans p2).eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => BitVec.le_antisymm) (List.pairwise_map.mpr ?_) (h2.imp BitVec.le_of_lt)
    exact (List.pairwise_mergeSort (le := fun a b : Ln => a.w ≤ b.w) (fun a b c h g => by simp only [decide_eq_true_eq] at *; exact BitVec.le_trans h g)
      (fun a b => by simpa using BitVec.le_total a.w b.w) _).imp of_decide_eq_true
theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by induction h <;> (try simp only [List.sum_cons]) <;> omega
theorem sv_sum : ∀ ls : List Ln, (ls.map (·.sv)).sum = ((((ls.map (·.it)).filter (·.role = .spend)).map (·.o.v)).sum : Nat) -
    ((((ls.map (·.it)).filter (·.role ≠ .spend)).map (·.o.v)).sum : Nat)
  | [] => rfl
  | l :: ls => by
    have := sv_sum ls
    by_cases h : l.it.role = .spend <;> simp [Ln.sv, h] at this ⊢ <;> omega
theorem All2.of_map {γ : Type} {R : α → β → Prop} {f : γ → α} : ∀ {l : List γ} {m}, All2 R (l.map f) m → All2 (fun a b => R (f a) b) l m
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by cases h with | cons a b => exact .cons a b.of_map
theorem All2.sub {γ : Type} {f : α → List γ} {g : β → List γ} : ∀ {l m}, All2 (fun a b => (f a).Sublist (g b)) l m → (l.flatMap f).Sublist (m.flatMap g)
  | _, _, .nil => .slnil
  | _, _, .cons a b => a.append b.sub
theorem pair_sub {l : List α} {i : Nat} {a b : α} (h1 : l[i]? = some a) (h2 : l[i + 1]? = some b) : [a, b].Sublist l := by
  obtain ⟨x, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨y, rfl⟩ := List.getElem?_eq_some_iff.mp h2
  refine List.Sublist.trans ?_ (List.drop_sublist i l)
  rw [List.drop_eq_getElem_cons x, List.drop_eq_getElem_cons y]; exact ((List.nil_sublist _).cons₂ _).cons₂ _
theorem mem_epw {B : List Blk} {e : Nat} {x : W} : x ∈ epw c B e ↔ ∃ t, c.ep t = e ∧ Filed B t x := by
  simp only [epw, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, Filed, Blk.words, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨_, h2, _, h1, h3⟩, fun ⟨t, h2, b, h1, h3⟩ => ⟨(b, t), ⟨h1, h2⟩, h3⟩⟩
/-- What ready looked up is what the line holds. -/
theorem look_line {m : W} {e n : Nat} {l : Ln} {k : Look} (h1 : LnF c E C o m e l) (hs : l.it.role = .spend)
    (h2 : Ok E C (do let q ← l.acct.addr (l.it.own.getD 0); Held.look n ⟨l.it.o, q.1, q.2.1, o.e0 l.it.o⟩) k) :
    k.cm = l.cm ∧ k.e0 = l.e0 ∧ ∀ f, f < n → ∃ x, k.nfs[f]? = some x ∧ Ok E C (nf l.mk' f) x := by
  simp only [Held.look, master, ok_bind, ok_need, ok_pure, ok_mapM] at h2
  obtain ⟨q, a1, _, _, cm, a2, mk, ⟨_, _, _, _, _, a3, a5⟩, nfs, a6, rfl⟩ := h2
  cases a1.fn (h1.sp hs).1; cases a2.fn h1.cm; cases a3.fn h1.cm; cases a5.fn h1.mk'
  exact ⟨rfl, h1.tx.2.symm, fun f hf => a6.get f f (by simp [hf])⟩
end PrimeDesign
