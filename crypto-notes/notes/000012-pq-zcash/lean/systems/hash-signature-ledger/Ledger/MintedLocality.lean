import Ledger.MintedClaims
import Ledger.LiftedAnchorLocality
namespace PrunedLedger
variable {P : Params} {H H' : Hash Nat} {ch : WChain}
theorem flat_inj : ∀ {a b : List (Nat × Nat)}, (a.flatMap fun p => [p.1, p.2]) = (b.flatMap fun p => [p.1, p.2]) → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [Prod.ext h.1 h.2.1, flat_inj h.2.2]
theorem item_inj {G : Hash Nat} {x y : Inst} (c : Clean G (x.itemCalls G ++ y.itemCalls G))
    (e : x.item G = y.item G) : x = y := by
  have a := c.1 (.an, _) (by simp [Inst.itemCalls]) (.an, _) (by simp [Inst.itemCalls]) e
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at a
  have b := c.1 (.cell, x.body) (by simp [Inst.itemCalls]) (.cell, y.body) (by simp [Inst.itemCalls]) a.1
  obtain ⟨_, _, _, _, _, _, f, l⟩ := x; obtain ⟨_, _, _, _, _, _, f', l'⟩ := y
  simp only [Inst.body, Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq, true_and] at a b
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := b
  simp only [Inst.mk.injEq]
  refine ⟨a.2, b1, b2, b3, b4, flat_inj b11, ?_, ?_⟩
  · cases f <;> cases f' <;> simp at b5 b6 b7 ⊢; omega
  · cases l <;> cases l' <;> simp at b8 b9 b10 ⊢; exact Prod.ext b9 b10
namespace MintedItems
theorem Mint.facts {Y} (m : Mint H Y) : Y.eff.id ≠ 0 ∧ Y.eff.n = 0 ∧ Y.eff.A = [H .pub [Y.eff.id, 0]] ∧ Y.pairs = [] ∧
    Y.makes H = [Y.change] ∧ Y.change.ψ = H .pub [Y.eff.id, 0] ∧ Y.cms = Y.change.cm H ∧ Bal H Y ∧ Y.fee = 0 ∧
    PairsOk H Y ∧ Y.spends = [] ∧ ∀ j < Y.eff.c, V7 P H (Y.v j) := by
  obtain ⟨κ, v, a, e⟩ := m
  generalize Y.eff.id = id at a e ⊢; subst e
  refine ⟨a, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, fun j hj => ?_⟩
  · show (0 : Int) = 0 + ((v : Int) - 0) + -(v : Int) + 0; omega
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    exact ⟨rfl, nofun⟩
structure Base (P : Params) (H : Hash Nat) (ch : WChain) : Prop where
  n2 : ∀ x ∈ forms ch, ∀ s ∈ x.2.spends, x.2.e ≤ x.1 / P.E ∧ x.1 / P.E ≤ x.2.e + 1
  n4 : N4 P ch.pub
  pairs : ∀ x ∈ forms ch, PairsOk H x.2
  cms : ∀ x ∈ forms ch, x.2.cms = x.2.change.cm H
  v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, (∀ s ∈ x.2.spends, LiftedAnchors.Lifted P H ch x.1 x.2) ∧ V7 P H (x.2.v j)
  bal : ∀ x ∈ forms ch, Bal H x.2
theorem WitV.ring (h : WitV P H ch) {x} (hx : x ∈ forms ch) : Mint H x.2 ∨ LiftedAnchors.Ring P H 0 x.2 :=
  (h.2 x hx).imp_right fun a => a.2.2.2.ring a.1
theorem WitV.le (hP : P.Ok) (hH : Inj H) (h : WitV P H ch) {x} (hx : x ∈ forms ch) : x.2.e ≤ x.1 / P.E := by
  rcases h.2 x hx with ⟨_, _, _, e⟩ | a
  · rw [e]; exact Nat.zero_le _
  obtain ⟨ℓ, l, v⟩ := a.2.2.2 0 (a.1.c_pos hP)
  have e : ep P (ch.pub.take ℓ).length = x.2.e := (List.cons.inj (hH.eq.1 v.1).2).1
  exact e ▸ ep_le (by rw [List.length_take]; omega)
theorem WitV.base (hP : P.Ok) (hH : Inj H) (h : WitV P H ch) : Base P H ch :=
  have no : ∀ {Y : WForm} {s}, s ∈ Y.spends → ¬ Mint H Y := fun a m => by
    rw [(m.facts (P := P)).2.2.2.2.2.2.2.2.2.2.1] at a; cases a
  { n2 := fun x hx _ a => ⟨h.le hP hH hx, ((h.2 x hx).resolve_left (no a)).2.1⟩
    n4 := h.1
    pairs := fun _ hx => (h.ring hx).elim (fun m => (m.facts (P := P)).2.2.2.2.2.2.2.2.2.1) (·.pairs hP)
    cms := fun _ hx => (h.ring hx).elim (fun m => (m.facts (P := P)).2.2.2.2.2.2.1) fun r => (r.last hP).2.2.2
    v := fun x hx j hj => ⟨fun _ a => ((h.2 x hx).resolve_left (no a)).2.2.2, (h.2 x hx).elim
      (fun m => m.facts.2.2.2.2.2.2.2.2.2.2.2 j hj) fun a => (a.2.2.2 j hj).choose_spec.2.2.2.2.2.2.2.1⟩
    bal := fun _ hx => (h.ring hx).elim (fun m => (m.facts (P := P)).2.2.2.2.2.2.2.1) (·.bal hP hH) }
theorem part (hP : P.Ok) (hH : Inj H) {X Y : WForm} (m : Mint H X) (r : LiftedAnchors.Ring P H 0 Y) :
    ¬ SamePsi H X Y ∧ (∀ a ∈ X.eff.A, a ∉ Y.eff.A) ∧ X.eff.tx H ≠ Y.eff.tx H := by
  obtain ⟨-, n, A, -, k, ψ, -⟩ := m.facts (P := P)
  refine ⟨fun ⟨t, a, u, b, e⟩ => ?_, fun a ha hb => ?_, fun e => ?_⟩
  · rw [k, List.mem_singleton] at a; rw [a, ψ] at e
    obtain ⟨j, -, ⟨s, g⟩ | g⟩ := r.psi hP b <;> rw [g] at e <;> cases (hH.eq.1 e).1
  · obtain ⟨j, hj, e⟩ := Eff.mem_A.1 hb
    rw [A, List.mem_singleton] at ha; rw [ha, ← r.desc hj] at e; cases (hH.eq.1 e).1
  · have := r.1.1; rw [← (Eff.tx_inj hH).1 e, n] at this; cases this
theorem share (hP : P.Ok) (hH : Inj H) {X Y : WForm} (x : Mint H X ∨ LiftedAnchors.Ring P H 0 X) (y : Mint H Y ∨ LiftedAnchors.Ring P H 0 Y)
    (s : SamePsi H X Y ∨ (∃ a ∈ X.eff.A, a ∈ Y.eff.A) ∨ X.eff.tx H = Y.eff.tx H) :
    (∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id) := by
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨i, -, A, -, k, ψ, -⟩ := x.facts (P := P); obtain ⟨-, -, A', -, k', ψ', -⟩ := y.facts (P := P)
    refine .inr ⟨i, ?_⟩
    rcases s with s | s | s
    · simpa [SamePsi, k, k', ψ, ψ', hH.eq] using s
    · simpa [A, A', hH.eq] using s
    · rw [(Eff.tx_inj hH).1 s]
  · obtain ⟨a, b, c⟩ := part hP hH x y
    exact (s.elim a (·.elim (fun ⟨w, p, q⟩ => b w p q) c)).elim
  · obtain ⟨a, b, c⟩ := part hP hH y x
    exact (s.elim (a ·.symm) (·.elim (fun ⟨w, p, q⟩ => b w q p) (c ·.symm))).elim
  · exact (LiftedAnchors.shared_ground hP hH _ _ _ _ x y s).2
theorem Base.leaf (hH : Inj H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {t : Tri Nat} :
    ((∃ p ∈ x.2.pairs, p.1 = t.cm H) ∨ t.cm H = x.2.cms) ↔ t ∈ x.2.makes H := by
  rw [B.cms x hx, Tri.cm_inj hH, WForm.makes, List.mem_append, List.mem_singleton]
  refine or_congr_left ⟨?_, fun m => ⟨_, (B.pairs x hx).mem.2 (.inr ⟨t, m, rfl⟩), rfl⟩⟩
  rintro ⟨p, hp, e⟩
  rcases (B.pairs x hx).mem.1 hp with ⟨N, _, rfl⟩ | ⟨t', m, rfl⟩
  · exact absurd e (nf_ne_cm hH)
  · exact (Tri.cm_inj hH).1 e ▸ m
theorem Base.leaf_iff (hH : Inj H) {ch} (B : Base P H ch) {t : Tri Nat} :
    Leaf ch.pub (t.cm H) ↔ t ∈ made H ch := by
  rw [PrunedLedger.leaf_iff, mem_made]
  constructor
  · rintro ⟨y, hy, r⟩; obtain ⟨x, hx, rfl⟩ := of_mem_pub hy; exact ⟨x, hx, (B.leaf hH hx).1 r⟩
  · rintro ⟨x, hx, r⟩; exact ⟨_, mem_pub hx, (B.leaf hH hx).2 r⟩
theorem Base.F_ne (hH : Inj H) {ch} (B : Base P H ch) (f) : 0 ∉ F P ch.pub f := fun m => by
  obtain ⟨y, hy, m⟩ := F_shows m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases (B.pairs x hx).shows.1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · obtain ⟨a, e'⟩ := outs_pad m; exact hH.ne (e'.symm.trans e.symm)
theorem Base.birth_epoch_spends_base (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) {ℓ x w} (hl : ℓ ≤ ch.length)
    (ha : x.an = anchor P H (ch.pub.take ℓ)) (v1 : V1 H x w) (v7 : V7 P H w) (v8 : V8 P H x w) :
    x.e = ep P ℓ ∧ ∀ s ∈ w.spends,
    (index P s.2.π < ℓ ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H) ∧
    ∀ f < x.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  have len : (ch.pub.take ℓ).length = ℓ := by simp [hl]
  have e := v1.symm.trans ha
  simp only [anchor, hH.eq, true_and, List.cons.injEq, and_true, len] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨e1, fun s hs => ⟨?_, fun f hf hb => ?_⟩⟩
  · have c := v7.2 s hs
    rw [e2] at c
    obtain ⟨a, b⟩ := paths_sound hP hH .nd (hH.ne) c
    rw [List.length_map, len] at a
    refine ⟨a, ?_⟩
    have a' : index P s.2.π < ch.length := by omega
    simp only [List.getD, List.getElem?_map, List.getElem?_take, a, if_true, WChain.pub,
      List.getElem?_eq_getElem a', Option.map_some, Option.getD_some, leaves, List.mem_flatMap,
      List.mem_map, List.mem_append, List.mem_singleton] at b
    obtain ⟨_, ⟨Y, hY, rfl⟩, b⟩ := b
    have m : (index P s.2.π, Y) ∈ forms ch := mem_forms.2 ⟨_, List.getElem?_eq_getElem a', hY⟩
    exact ⟨Y, m, (B.leaf hH m).1 b⟩
  · obtain ⟨r, _, i, h1, h2, c⟩ := v8.1 s hs f hf hb
    rw [e3] at c
    obtain ⟨a, b⟩ := paths_sound hP hH .hn (hH.ne) c
    rw [e1] at hf
    simp only [i, files, len, List.getD, List.getElem?_map, List.getElem?_range hf, Option.map_some,
      Option.getD_some, file, List.mem_map, hH.eq, true_and, List.cons.injEq, and_true] at b
    obtain ⟨⟨lo, hi⟩, m, rfl, rfl⟩ := b
    rw [← F_final hP hf]
    exact gap_absent (fun z => B.F_ne hH f ((F_final hP hf).1 z)) m h1 h2
theorem Base.spend (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {s}
    (hs : s ∈ x.2.spends) : (index P s.2.π < x.1 ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧
      s.1.tri H ∈ Y.makes H) ∧ ∀ f < x.2.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  have h0 := hs
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨ℓ, n, a, -, -, -, -, -, b, c⟩ := (B.v x hx j hj).1 s h0 j hj
  have := (B.birth_epoch_spends_base hP hH (n.trans (forms_lt hx).le) rfl a b c).2 s hs
  exact ⟨⟨this.1.1.trans_le n, this.1.2⟩, this.2⟩
theorem Base.sp_spent {ch} (B : Base P H ch) : (sp ch).map (·.2.1) = spent ch := by
  unfold sp spent; rw [List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  rw [List.map_map, ← spends_fst fun j hj => (B.v x hx j hj).2]; rfl
theorem Base.spend_window_base (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) : (sp ch).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1.1 / P.E < b.2.2.birth P := by
  let g : (Nat × WForm) × Full Nat × Evid → Shown := fun a =>
    ⟨a.1.1 / P.E, a.1.2.e, (a.2.1.nf H a.1.2.e, a.2.1.nf H (a.1.2.e + 1))⟩
  have sub : ((sp ch).map g).Sublist (shown P ch.pub) := by
    rw [shown, forms_pub, List.flatMap_map, sp, List.map_flatMap]
    refine flat_sub fun x hx => ?_
    have := ((B.pairs x hx).ins_sub).map fun p => (⟨x.1 / P.E, x.2.e, p⟩ : Shown)
    rw [← spends_fst fun j hj => (B.v x hx j hj).2] at this
    simp only [List.map_map] at this ⊢; exact this
  have p1 := List.pairwise_map.1 (B.n4.sublist sub)
  have p2 : (sp ch).Pairwise fun a b => a.1.1 ≤ b.1.1 := by
    rw [sp, List.pairwise_flatMap]
    refine ⟨fun x _ => by simp [List.pairwise_map, List.pairwise_of_forall], (forms_sorted ch).imp ?_⟩
    intro x y h a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb; exact h
  refine (p1.and p2).imp_of_mem fun {a b} ha hb ⟨⟨c1, c2⟩, le⟩ e => ?_
  have ma := sub.subset (List.mem_map_of_mem ha)
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨n4, n2⟩ := B.n2 _ ha _ ha'
  have fl : (g a).filed = (a.1.1 / P.E, b.2.1.nf H (a.1.1 / P.E)) := by
    simp only [g, Shown.filed, Full.nf, ← e]
    split
    · rename_i c; rw [c]
    · rw [show a.1.1 / P.E = a.1.2.e + 1 by omega]
  have le' : a.1.1 / P.E ≤ b.1.2.e + 1 := (Nat.div_le_div_right le).trans (B.n2 _ hb _ hb').2
  rw [fl] at c1 c2
  by_contra hc
  refine (B.spend hP hH hb hb').2 (a.1.1 / P.E) ?_ (by omega) (mem_F.2 ⟨_, ma, fl⟩)
  have d1 : a.1.1 / P.E ≠ b.1.2.e := fun d => c1 (by rw [d])
  have d2 : a.1.1 / P.E ≠ b.1.2.e + 1 := fun d => c2 (by rw [d])
  omega
theorem Base.ins_sp (B : Base P H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) :
    ∃ s ∈ x.2.spends, s.1 = N := by
  rw [← spends_fst fun j hj => (B.v x hx j hj).2] at m; exact List.mem_map.1 m
theorem Base.earlier (hP : P.Ok) (hH : Inj H) (B : Base P H ch) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) : ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H := by
  obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
  obtain ⟨⟨a, Y, b, c⟩, _⟩ := B.spend hP hH hx hs
  exact ⟨_, b, a, c⟩
theorem Base.spent_made (hP : P.Ok) (hH : Inj H) (B : Base P H ch) {N} (m : N ∈ spent ch) :
    N.tri H ∈ made H ch := by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  obtain ⟨y, hy, _, c⟩ := B.earlier hP hH hx m
  exact mem_made.2 ⟨y, hy, c⟩
theorem spent_once_step (hP : P.Ok) (hH : Inj H) (B : Base P H ch) {h} (A : OneBirth H ch h) :
    (sp ch).Pairwise fun a b => b.1.1 ≤ h → a.2.1 ≠ b.2.1 := by
  refine ((B.spend_window_base hP hH).and (sp_sorted ch)).imp_of_mem fun {a b} ha hb ⟨l, le⟩ hh e => ?_
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨⟨a1, X, a2, a3⟩, _⟩ := B.spend hP hH ha ha'
  obtain ⟨⟨b1, Y, b2, b3⟩, _⟩ := B.spend hP hH hb hb'
  have l := l (by rw [e])
  have : index P a.2.2.π = index P b.2.2.π := by
    by_contra c
    exact A _ a2 _ b2 (by simp only; omega) (by simp only; omega) c ⟨_, a3, _, b3, by rw [e]⟩
  have : b.2.2.birth P ≤ a.1.1 / P.E := Nat.div_le_div_right (by omega)
  omega
theorem unshared_step (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {h} (A : OneBirth H ch h) :
    (forms ch).Pairwise fun x y => y.1 ≤ h → ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) := by
  have B := W.1.base hP hH
  have b := spent_once_step hP hH B A
  rw [sp, List.pairwise_flatMap] at b
  have n := W.2
  rw [N6, forms_pub, List.pairwise_map] at n
  refine (b.2.and n).imp_of_mem fun {x y} hx hy ⟨b, n⟩ hh s => ?_
  rcases share hP hH (W.1.ring hx) (W.1.ring hy) s with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
  · obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
    obtain ⟨s', hs', rfl⟩ := B.ins_sp hy m'
    exact b _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hs') hh ((Full.cm_inj hH).1 e)
  · exact n a e
theorem oneBirth (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (h) : OneBirth H ch h := by
  induction h with
  | zero => intro _ _ _ _ h; omega
  | succ h ih =>
    have c : (forms ch).Pairwise fun x y => x.1 < h + 1 → y.1 < h + 1 → x.1 ≠ y.1 → ¬ SamePsi H x.2 y.2 :=
      (unshared_step hP hH W ih).imp fun c _ b _ s => c (by omega) (.inl s)
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rcases Nat.lt_trichotomy i j with l | rfl | l
    · exact List.pairwise_iff_getElem.1 c i j hi hj l
    · exact fun _ _ n => absurd rfl n
    · exact fun a b n s => List.pairwise_iff_getElem.1 c j i hj hi l b a n.symm s.symm
theorem Wd.far (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) :
    (forms ch).Pairwise fun x y => ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) :=
  (unshared_step hP hH W (oneBirth hP hH W ch.length)).imp_of_mem fun _ hy c => c (forms_lt hy).le
theorem Wd.spent_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : (spent ch).Nodup := by
  have B := W.1.base hP hH
  rw [← B.sp_spent]
  exact List.pairwise_map.2 ((spent_once_step hP hH B (oneBirth hP hH W ch.length)).imp_of_mem
    fun _ hb c => c (forms_lt (mem_sp.1 hb).1).le)
theorem Wd.psi_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : ((made H ch).map (·.ψ)).Nodup := by
  rw [made, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x hx => (W.1.2 x hx).elim (fun m => by simp [(m.facts (P := P)).2.2.2.2.1])
    fun r => (r.2.2.2.ring r.1).makes_nodup hP hH ?_, (W.far hP hH).imp fun c a ha b hb e => ?_⟩
  · have n := r.2.2.1
    have s := (PairsOk.outs_sub ((W.1.base hP hH).pairs x hx)).map (·.2)
    rw [List.map_map] at s
    exact (List.nodup_append.1 n).1.sublist (s.trans (snd_sub _))
  · obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, m', rfl⟩ := List.mem_map.1 hb
    exact c (.inl ⟨t, m, u, m', e⟩)
theorem Wd.psi_inj (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {t u} (a : t ∈ made H ch) (b : u ∈ made H ch)
    (e : t.ψ = u.ψ) : t = u := List.inj_on_of_nodup_map (W.psi_nodup hP hH) a b e
theorem Wd.mk_inj (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {N N' : Full Nat} (a : N.tri H ∈ made H ch)
    (b : N'.tri H ∈ made H ch) (e : N.mk' H = N'.mk' H) : N = N' :=
  (Full.tri_inj hH).1 (W.psi_inj hP hH a b ((Full.mk_inj hH).1 e).2.2.2)
theorem Wd.apart (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : Apart H ch.pub := by
  rw [Apart, forms_pub, List.pairwise_map]
  exact (W.far hP hH).imp fun c => ⟨fun e => c (.inr (.inr e)), fun a m m' => c (.inr (.inl ⟨a, m, m'⟩))⟩
theorem WitV.balfee (hP : P.Ok) (hH : Inj H) (W : WitV P H ch) (x) (hx : x ∈ forms ch) :
    Bal H x.2 ∧ x.2.fee ≤ x.2.last.w := ⟨(W.base hP hH).bal x hx, (W.ring hx).elim
  (fun m => (m.facts (P := P)).2.2.2.2.2.2.2.2.1 ▸ Nat.zero_le _) fun r => (r.last hP).1.trans (r.last hP).2.1⟩
theorem Wd.made_perm (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) :
    (made H ch).Perm (unspent H ch ++ (spent ch).map (·.tri H)) := by
  have n := (W.psi_nodup hP hH).of_map
  refine (List.filter_append_perm _ _).symm.trans (List.Perm.append_left _ ?_)
  refine (List.perm_ext_iff_of_nodup (n.filter _) ((W.spent_nodup hP hH).map
    fun _ _ e => (Full.tri_inj hH).1 e)).2 fun t => ?_
  simp only [List.mem_filter, List.mem_map, Full.cm, Tri.cm_inj hH, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_not, and_iff_right_iff_imp]
  rintro ⟨N, m, rfl⟩; exact (W.1.base hP hH).spent_made hP hH m
theorem Base.not_spent (B : Base P H ch) {N} (c : Credited P H ch.pub N) : N ∉ spent ch := fun m => by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  exact c.2 _ (mem_shown.2 ⟨_, mem_pub hx, _, (B.pairs x hx).mem.2 (.inl ⟨N, m, rfl⟩), rfl⟩) rfl
theorem Wd.pool (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : pool ch.pub = val (·.v) (unspent H ch) := by
  rw [pool_eq (W.1.balfee hP hH), val_perm (W.made_perm hP hH), val_append, val_tri]; omega
theorem Wd.covers (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (Ns) : Covers P H ch.pub Ns := fun c n => by
  have B := W.1.base hP hH
  rw [W.pool hP hH, ← val_tri (H := H)]
  refine val_subperm (List.Nodup.subperm (n.of_map.map fun _ _ e => (Full.tri_inj hH).1 e) fun t m => ?_)
  obtain ⟨N, m', rfl⟩ := List.mem_map.1 m
  refine (mem_unspent hH).2 ⟨(B.leaf_iff hH).1 (c N m').1, fun s => ?_⟩
  obtain ⟨N', s, e⟩ := List.mem_map.1 s
  exact B.not_spent (c N m') ((Full.tri_inj hH).1 e ▸ s)
theorem Wd.mk_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : ((spent ch).map (·.mk' H)).Nodup :=
  have B := W.1.base hP hH
  (W.spent_nodup hP hH).map_on fun _ a _ b e =>
    W.mk_inj hP hH (B.spent_made hP hH a) (B.spent_made hP hH b) e
theorem supply_ok (hP : P.Ok) (hH : Inj H) (ch : WChain) (Ns) : SupplyForm P H ch Ns := fun W =>
  have B := W.1.base hP hH
  ⟨B.bal, fun _ hx _ m => B.earlier hP hH hx m,
    ⟨(W.spent_nodup hP hH).map fun _ _ e => (Full.cm_inj hH).1 e, W.mk_nodup hP hH⟩,
    ⟨W.psi_nodup hP hH, (W.psi_nodup hP hH).of_map.map fun _ _ e => (Tri.cm_inj hH).1 e⟩,
    W.apart hP hH, W.pool hP hH, W.covers hP hH Ns⟩
theorem distinct_nullifiers (hP : P.Ok) (hH : Inj H) (ch : WChain) (N N' f f') : DistinctNullifiers P H ch N N' f f' :=
  fun W a b n e => have B := W.1.base hP hH
  n (by rw [W.mk_inj hP hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) ((Full.nf_inj hH).1 e).1])
theorem Wd.shown_nf (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {N : Full Nat} (a : N.tri H ∈ made H ch)
    {x} (hx : x ∈ forms ch) {f} (m : N.nf H f ∈ x.2.shows) : N ∈ x.2.ins := by
  have B := W.1.base hP hH
  obtain ⟨N', m, e⟩ := (B.pairs x hx).nf hH m
  rwa [W.mk_inj hP hH a (B.spent_made hP hH (mem_spent.2 ⟨x, hx, m⟩)) e]
theorem nf_ok (hP : P.Ok) (hH : Inj H) (ch : WChain) (N f) : NullifierNeedsSpend P H ch N f := by
  intro W l x hx i p hp e
  have B := W.1.base hP hH
  obtain ⟨j, hj, a, ha, g, rfl⟩ := (B.pairs x hx).get hp
  cases a with
  | spend N' θ =>
    have : N'.mk' H = N.mk' H := e.elim (fun e => ((Full.nf_inj hH).1 e).1) fun e => ((Full.nf_inj hH).1 e).1
    rw [← W.mk_inj hP hH (B.spent_made hP hH (mem_spent.2 ⟨x, hx, mem_Yins.2 ⟨j, hj,
      Cell.mem_ins.2 ⟨θ, ha⟩⟩⟩)) ((B.leaf_iff hH).1 l) this]
    exact ⟨θ, g⟩
  | out => simp [Act.pair, Act.tri, Tri.cm, Full.nf, hH.eq] at e
theorem AtAnchor.made (hP : P.Ok) (hH : Inj H) (W : WitV P H ch) {ℓ Y} (A : AtAnchor P H ch ℓ Y) {N}
    (m : N ∈ Y.ins) : N.tri H ∈ PrunedLedger.made H ch := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨ℓ', l, v⟩ := A.2.2 j hj
  rw [← List.map_fst_zip v.2.2.2.2.2.2.1.1.ge] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨⟨_, X, a, b⟩, _⟩ := ((W.base hP hH).birth_epoch_spends_base hP hH (l.trans A.1) rfl v.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2).2 s hs
  exact mem_made.2 ⟨_, a, b⟩
theorem no_preemption (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ Y) : NoPreemption P H ch ℓ Y := by
  intro W A x hx m
  have s : SamePsi H x.2 Y → (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id) := fun s => by
    rcases share hP hH (W.1.ring hx) (.inr (A.2.2.ring A.2.1)) (.inl s) with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
    · exact .inl ⟨N', m', (Full.cm_inj hH).1 e ▸ m⟩
    · exact .inr ⟨e ▸ a, e⟩
  rcases m with m | m
  · rcases meets_cases hH ((W.1.base hP hH).pairs x hx) ((A.2.2.ring A.2.1).pairs hP) m with ⟨N, n, f, m⟩ | m
    · exact .inl ⟨N, n, W.shown_nf hP hH (A.made hP hH W.1 n) hx m⟩
    · exact s m
  · exact s m

theorem wit_loc (h : Agree H H' (callsV P H ch)) (g : Agree H H' (mintCalls ch)) (w : Wd P H ch) : Wd P H' ch := by
  have f := chain_loc h
  simp only [callsV, ag_append, ag_flat] at h
  refine ⟨⟨w.1.1, fun x hx => (w.1.2 x hx).imp (fun ⟨κ, v, a, e⟩ => ⟨κ, v, a, e.trans ?_⟩) fun a =>
    ⟨a.1, a.2.1, a.2.2.1, (LiftedAnchors.lifted_loc f.an (h.2 x hx) _).2 a.2.2.2⟩⟩, w.2⟩
  have p : H' .pub [x.2.eff.id, 0] = H .pub [x.2.eff.id, 0] := g _ (List.mem_map_of_mem hx)
  have c := (f.f x hx).chg; rw [e] at c
  simp only [mint, p]; rw [show Tri.cm H' ⟨κ, H .pub [x.2.eff.id, 0], v⟩ = Tri.cm H ⟨κ, H .pub [x.2.eff.id, 0], v⟩ from c Nat.one_pos]
theorem cred_loc {ch : WChain} {N fs} (hP : P.Ok) (hH : Inj H') (r : WitV P H' ch) (h : FullL H H' N fs)
    (s : epochs P ch.pub ⊆ fs) : Credited P H' ch.pub N ↔ Credited P H ch.pub N := by
  rw [Credited, h.cm]
  refine and_congr_right' (forall₂_congr fun a ha => ?_)
  obtain ⟨y, hy, p, _, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have := r.le hP hH hx; have l := forms_lt hx
  have : x.1 / P.E ≤ (ch.length - 1) / P.E := Nat.div_le_div_right (by omega)
  rw [h.nf _ (s (by simp [epochs]; omega))]
variable (g : Agree H H' (mintCalls ch))
include g
theorem loc_distinct_nullifiers {N N' f f'} (h : Agree H H' (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f']))
    (c : DistinctNullifiers P H' ch N N' f f') : DistinctNullifiers P H ch N N' f f' := by
  simp only [ag_append] at h
  have a := Full.loc h.1.2; have b := Full.loc h.2
  rw [DistinctNullifiers, a.cm, b.cm, a.nf _ (by simp), b.nf _ (by simp)] at c
  exact fun w => c (wit_loc h.1.1 g w)
theorem loc_nullifier_needs_spend {N f} (h : Agree H H' (callsV P H ch ++ N.calls H [f]))
    (c : NullifierNeedsSpend P H' ch N f) : NullifierNeedsSpend P H ch N f := by
  simp only [ag_append] at h
  have a := Full.loc h.2
  rw [NullifierNeedsSpend, a.cm, a.nf _ (by simp)] at c
  exact fun w => c (wit_loc h.1 g w)
theorem loc_no_preemption {ℓ Y} (h : Agree H H' (callsV P H ch ++ Y.callsV P H))
    (c : NoPreemption P H' ch ℓ Y) : NoPreemption P H ch ℓ Y := by
  have k := wit_loc (ag_append.1 h).1 g
  have f := LiftedAnchors.chain_loc (ag_append.1 h).1; have g := WForm.locV (ag_append.1 h).2
  intro a b x hx d
  exact c (k a) ((LiftedAnchors.at_loc f (ag_append.1 h).2).2 b) x hx (d.imp_right (psi_loc (f.f x hx) g).2)
variable (hP : P.Ok) (hH : Inj H')
include hP hH
omit g in
theorem covers_loc {ch : WChain} {Ns : List (Full Nat)} (r : WitV P H' ch)
    (h : Agree H H' (Ns.flatMap (·.calls H (epochs P ch)))) (c : Covers P H' ch.pub Ns) : Covers P H ch.pub Ns := by
  have g := fun N hN => Full.loc (ag_flat.1 h N hN)
  intro a b
  exact c (fun N hN => (cred_loc hP hH r (g N hN) (by rw [epochs_pub])).2 (a N hN))
    (by rwa [List.map_congr_left fun N hN => (g N hN).cm])
theorem loc_supply {Ns : List (Full Nat)}
    (h : Agree H H' (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (c : SupplyForm P H' ch Ns) : SupplyForm P H ch Ns := by
  have f := chain_loc (ag_append.1 h).1
  intro w
  have w' := wit_loc (ag_append.1 h).1 g w
  have mcm : ∀ t ∈ made H ch, t.cm H' = t.cm H := fun t ht =>
    let ⟨x, hx, h⟩ := List.mem_flatMap.1 ht; (f.f x hx).mcm ((w.1.2 x hx).elim
      (fun m => by rw [Eff.c, (m.facts (P := P)).2.2.1]; exact Nat.one_pos) fun r => cpos hP r.1) t h
  have un : unspent H' ch = unspent H ch := by
    rw [unspent, f.made, List.map_congr_left fun N hN => (f.spent N hN).1]
    exact List.filter_congr fun t ht => by rw [mcm t ht]
  obtain ⟨a, b, c, d, e, g, i⟩ := c w'
  rw [List.map_congr_left fun N hN => (f.spent N hN).1, List.map_congr_left fun N hN => (f.spent N hN).2] at c
  rw [f.made, List.map_congr_left mcm] at d
  rw [un] at g
  refine ⟨fun x hx => (f.f x hx).bal.1 (a x hx), fun x hx N hN => ?_, c, d, f.apart.1 e, g,
    covers_loc hP hH w'.1 (ag_append.1 h).2 i⟩
  obtain ⟨y, hy, l, m⟩ := b x hx N hN
  exact ⟨y, hy, l, by rwa [(f.f y hy).makes, ((f.f x hx).ins N hN).tri] at m⟩
end MintedItems
end PrunedLedger
