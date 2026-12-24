import Proofs.DeviceOpenings
/-! What a press gives. -/
set_option linter.deprecated false
namespace PrimeDesign.AuthorityProofs
variable {E : Env} {C : Ev → Prop}
/-- The word w of item y. -/
structure Lk (E : Env) (C : Ev → Prop) (Gr : Group) (y : Item) (w : Link) : Prop where
  v : y.o.v ≤ MAX
  own : y.own ≠ none → ∃ j q, Ok E C (Gr.acct.addr j) q ∧ q.2.2 = y.o.pk
  own' : ∀ j ∈ y.own, ((Gr.acct.addr j).run E).map (·.2.2) = some y.o.pk
  au : ∃ avk beta au, Ok E C Gr.acct.avk avk ∧ Hs E C .ak [avk, beta] au ∧
    ((y.role = .fee ∧ w.1 = true ∧ Ok E C (y.o.fcw au y.em y.fm) w.2 ∧ ∃ k, Hs E C .be (k :: Gr.ins) beta) ∨
     (y.role ≠ .fee ∧ w.1 = false ∧ Ok E C (Act.rk ⟨y.role = .spend, y.o, y.theta, au⟩) w.2))
  fm : y.role = .fee → y.own = none → y.o.v = y.fm
  sp : y.role = .spend → y.own ≠ none
theorem link_open {Gr : Group} {y : Item} {w : Link} (h1 : Ok E C (Gr.link y) w) :
    (y.o.v ≤ MAX ∧ (y.role = .spend → y.own ≠ none) ∧ (y.role = .fee → y.own = none → y.o.v = y.fm)) ∧
    ∃ ak, All2 (fun j b => ∃ q, Ok E C (Gr.acct.addr j) q ∧ q.2.2 = y.o.pk ∧ q.1 = b) y.own.toList ak ∧
    ∃ au, (y.role = .spend ∧ ak.headD 0 = au ∨ y.role ≠ .spend ∧ ∃ avk, Ok E C Gr.acct.avk avk ∧ ∃ be, Hs E C .be (y.k :: if y.role = .fee then Gr.ins else []) be ∧ Hs E C .ak [avk, be] au) ∧
      (y.role = .fee ∧ w.1 = true ∧ Ok E C (y.o.fcw au y.em y.fm) w.2 ∨ y.role ≠ .fee ∧ w.1 = false ∧ Ok E C (Act.rk ⟨y.role = .spend, y.o, y.theta, au⟩) w.2) := by
  simp only [Group.link, ok_bind, ok_h, ok_need, ok_ite, ok_pure, ok_mapM, exists_const] at h1
  obtain ⟨b, ak, h2, h3⟩ := h1
  refine ⟨b, ak, h2, ?_⟩
  rcases h3 with ⟨hs, au, h4, h3⟩ | ⟨hs, avk, h4, be, h5, au, h6, h3⟩ <;>
    refine ⟨au, by first | exact .inl ⟨hs, h4⟩ | exact .inr ⟨hs, avk, h4, be, h5, h6⟩, ?_⟩ <;>
    rcases h3 with ⟨hf, _, h8, rfl⟩ | ⟨hf, _, h8, rfl⟩ <;> first | exact .inl ⟨hf, rfl, h8⟩ | exact .inr ⟨hf, rfl, h8⟩
theorem link_ok {Gr : Group} {y : Item} {w : Link} (h1 : Ok E C (Gr.link y) w) : Lk E C Gr y w := by
  obtain ⟨⟨b1, b3, b5⟩, ak, h2, au, h3, h7⟩ := link_open h1
  have own : y.own ≠ none → ∃ j q, Ok E C (Gr.acct.addr j) q ∧ q.2.2 = y.o.pk ∧ ak.headD 0 = q.1 := fun hn => by
    cases ho : y.own with
    | none => exact absurd ho hn
    | some j =>
      rw [ho] at h2
      cases h2 with
      | cons h2 _ => obtain ⟨q, h4, h5, rfl⟩ := h2; exact ⟨j, q, h4, h5, rfl⟩
  refine ⟨b1, fun hn => let ⟨j, q, h4, h5, _⟩ := own hn; ⟨j, q, h4, h5⟩, fun j hj => ?_, ?_, b5, b3⟩
  · obtain ⟨_, _, ⟨q, h4, h5, _⟩, _⟩ := h2.left j (Option.mem_toList.mpr hj)
    rw [h4.1, ← h5]; rfl
  · rcases h3 with ⟨hs, rfl⟩ | ⟨hs, avk, h4, beta, h5, h6⟩
    · obtain ⟨j, q, h4, _, h5⟩ := own (b3 hs)
      obtain ⟨avk, beta, h6, h8, _⟩ := addr_open h4
      exact ⟨avk, beta, _, h6, h5 ▸ h8, .inr (h7.resolve_left fun h => by rw [hs] at h; cases h.1)⟩
    · exact ⟨avk, beta, au, h4, h6, h7.imp (fun h => ⟨h.1, h.2.1, h.2.2, y.k, by rwa [if_pos h.1] at h5⟩) id⟩
variable {Gr Gr' : Group} {y y' : Item} {w : Link}
theorem Lk.kind (h1 : Lk E C Gr y w) : w.1 = true ↔ y.role = .fee := by
  obtain ⟨_, _, _, _, _, h | h⟩ := h1.au <;> simp [h.1, h.2.1]
theorem Lk.acct (h1 : Lk E C Gr y w) : ∃ avk, Ok E C Gr.acct.avk avk ∧ Opn E C avk w := by
  obtain ⟨avk, beta, au, h2, h3, ⟨_, h4, h5, _⟩ | ⟨_, h4, h5⟩⟩ := h1.au
  · obtain ⟨x, h6⟩ := fcw_au h5; exact ⟨avk, h2, beta, au, x, h3, by rw [h4]; exact h6⟩
  · obtain ⟨x, h6⟩ := act_au h5; exact ⟨avk, h2, beta, au, x, h3, by rw [h4]; exact h6⟩
theorem opn_inj (G : Good E C) {a b : W} (h1 : Opn E C a w) (h2 : Opn E C b w) : a = b := by
  obtain ⟨_, _, _, a1, a2⟩ := h1
  obtain ⟨_, _, _, b1, b2⟩ := h2
  have e := (G.hs a2 b2).2
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨_, rfl⟩ := e
  have e := (G.hs a1 b1).2
  simp only [List.cons.injEq, and_true] at e
  exact e.1
theorem Lk.apart (G : Good E C) (h1 : Lk E C Gr y w) (h2 : Lk E C Gr' y' w) : Gr.acct = Gr'.acct ∧ (w.1 → Gr.ins = Gr'.ins) := by
  obtain ⟨_, a1, a2⟩ := h1.acct
  obtain ⟨_, b1, b2⟩ := h2.acct
  cases opn_inj G a2 b2
  refine ⟨avk_inj G a1 b1, fun hw => ?_⟩
  obtain ⟨_, _, _, _, a2, ⟨_, _, a4, _, a5⟩ | ⟨_, a3, _⟩⟩ := h1.au
  · obtain ⟨_, _, _, _, b2, ⟨_, _, b4, _, b5⟩ | ⟨_, b3, _⟩⟩ := h2.au
    · cases (fcw_inj G h1.v h2.v a4 b4).2.1
      have e := (G.hs a2 b2).2
      simp only [List.cons.injEq, and_true] at e
      obtain ⟨_, rfl⟩ := e
      exact (List.cons.inj (G.hs a5 b5).2).2
    · rw [hw] at b3; cases b3
  · rw [hw] at a3; cases a3
structure Pr (E : Env) (C : Ev → Prop) (p : Shown) : Prop where
  key : p.seed.key ∈ p.grp.acct.ks
  tks : ∀ i ∈ p.eff.pick p.grp.ins, (i.alg, i.key) ∈ p.seed.tks
  ids : p.grp.ins ⊆ p.eff.ins.map (·.id)
  mine : p.grp.ins ≠ [] → p.grp.acct = p.seed.acct ∧ (p.eff.on → ∃ y ∈ p.grp.items, y.role = .fee)
  all : All2 (Lk E C p.grp) p.grp.items p.words
  nd2 : (p.words ++ p.seen.map fun x => (false, x.2)).Nodup
  sub2 : p.words ++ p.seen.map (fun x => (false, x.2)) ⊆ p.eff.links
  whole : (p.whole → p.eff.links ⊆ p.words) ∧ (p.eff.on ∨ p.eff.pick p.grp.ins = p.eff.ins)
  seen : ∀ x ∈ p.seen, Ok E C x.1.rk x.2 ∧ x.1.spend = false
  far : ∀ y ∈ p.far, Ok E C y.1.link y.2 ∧ y.2 ∈ p.eff.links
  sig : ∃ m c0 M, Ok E C p.eff.m m ∧ Hs E C .c0 [] c0 ∧ Ok E C (approval p.grp.acct p.eff c0 p.words) M ∧
    ∀ u ∈ p.signed, (u.2.2 = M ∧ u.2.1 = p.seed.key.1) ∨ ∃ i ∈ p.grp.ins, Hs E C .tsig [m, i] u.2.2
variable {p q : Shown}
theorem Pr.nd (h : Pr E C p) : p.words.Nodup := (List.nodup_append.mp h.nd2).1
theorem Pr.sub (h : Pr E C p) : p.words ⊆ p.eff.links := fun _ hx => h.sub2 (List.mem_append_left _ hx)
theorem Pr.lk (h1 : Pr E C p) : p.grp.items.length = p.words.length ∧ ∀ x ∈ p.words.zip p.grp.items, Lk E C p.grp x.2 x.1 :=
  ⟨h1.all.len, h1.all.flip.zip⟩
/-- A group with own inputs, in an effect that is on, holds fcw. -/
theorem Pr.fcw (h1 : Pr E C p) (h2 : p.grp.ins ≠ []) (on : p.eff.on = true) : (true, p.eff.fcw) ∈ p.words := by
  obtain ⟨y, hy, hf⟩ := (h1.mine h2).2 on
  obtain ⟨w, hw, h5, _⟩ := h1.all.left y hy
  have h6 := h5.kind.mpr hf
  have h7 := h1.sub hw
  simp only [Eff.links, on, ite_true, List.mem_cons, List.mem_map] at h7
  rcases h7 with rfl | ⟨_, _, rfl⟩
  · exact hw
  · cases h6
theorem Pr.off (h1 : Pr E C p) (off : p.eff.on = false) : p.grp.items = [] :=
  List.eq_nil_of_length_eq_zero (h1.lk.1.trans (congrArg _ (List.subset_nil.mp (by simpa [Eff.links, off] using h1.sub))))
theorem Pr.pick (h1 : Pr E C p) (off : p.eff.on = false) : p.eff.pick p.grp.ins = p.eff.ins :=
  h1.whole.2.resolve_left (by rw [off]; nofun)
theorem all2_mr {α β γ : Type} {R : α → γ → Prop} {f : β → γ} : ∀ {l m}, All2 (fun a b => R a (f b)) l m → All2 R l (m.map f)
  | _, _, .nil => .nil | _, _, .cons a b => .cons a (all2_mr b)
theorem press_ok {s : Seed} {wh : Bool} {x : Eff} {seen : List Act} {far : List Far} (h1 : Ok E C (press s wh Gr x seen far) p) : Pr E C p := by
  simp only [press, ok_bind, ok_need, ok_pure] at h1
  obtain ⟨_, ⟨_, a2, a4, a5, a6, a7⟩, ws, h6, fs, h7, gs, g7, _, ⟨h8, h9, h10⟩, m, h11, c0, h12, M, h13, ts, h14, rfl⟩ := h1
  have h7 := ok_mapM.mp h7
  have e : ((seen.zip fs).map fun x => ((false, x.2) : Link)) = fs.map (false, ·) := by
    conv => rhs; rw [← List.map_snd_zip (l₁ := seen) (Nat.le_of_eq h7.len.symm), List.map_map]
    rfl
  refine ⟨a2, a4, a5, a7, (ok_mapM.mp h6).imp fun _ _ => link_ok, e ▸ (List.nodup_append.mp h8).1, e ▸ (List.append_subset.mp h9).1, h10,
    fun x hx => ⟨h7.zip x hx, a6 _ (List.of_mem_zip hx).1⟩, fun y hy => ⟨(ok_mapM.mp g7).zip y hy, h9 (List.mem_append_right _ (List.of_mem_zip hy).2)⟩,
    m, c0, M, h11, ok_h.mp h12, h13, fun u hu => ?_⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨i, hi, h15, _⟩ := (ok_mapM.mp h14).right u hu
    simp only [ok_bind, ok_h, ok_pure] at h15
    obtain ⟨_, h15, rfl⟩ := h15
    exact .inr ⟨i.id, by simpa using (List.mem_filter.mp hi).2, h15⟩
theorem approval_open {a : Acct} {x : Eff} {c0 M : W} {l : List Link} : Ok E C (approval a x c0 l) M ↔
    ∃ m, Ok E C x.m m ∧ ∃ cl, Ok E C (links c0 l) cl ∧ ∃ avk, Ok E C a.avk avk ∧ Hs E C .msg [m, cl, avk] M := by
  simp only [approval, ok_bind, ok_h]
theorem apart (G : Good E C) (hp : Pr E C p) (hq : Pr E C q) (h1 : w ∈ p.words) (h2 : w ∈ q.words) :
    p.grp.acct = q.grp.acct ∧ (w.1 → p.grp.ins = q.grp.ins) :=
  let ⟨_, _, h3, _⟩ := hp.all.right w h1; let ⟨_, _, h4, _⟩ := hq.all.right w h2; h3.apart G h4
end PrimeDesign.AuthorityProofs
