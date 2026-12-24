import Ledger.Tree
import Ledger.RingLemmas
namespace PrunedLedger
variable {P : Params} {H : Hash Nat}

/-- the pair check for a whole form -/
def PairsOk (H : Hash Nat) (Y : WForm) : Prop := Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e)
structure Base (P : Params) (H : Hash Nat) (ch : WChain) : Prop where
  n2 : ∀ x ∈ forms ch, N2 P x.1 x.2.toForm
  n4 : N4 P ch.pub
  pairs : ∀ x ∈ forms ch, PairsOk H x.2
  cms : ∀ x ∈ forms ch, x.2.cms = x.2.change.cm H
  v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, V1 H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j) ∧
    V7 P H (x.2.v j) ∧ V8 P H (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j)
  bal : ∀ x ∈ forms ch, Bal H x.2
theorem mem_pub {ch : WChain} {x} (hx : x ∈ forms ch) : (x.1, x.2.toForm) ∈ forms ch.pub := by
  rw [forms_pub]; exact List.mem_map.2 ⟨x, hx, rfl⟩
theorem of_mem_pub {ch : WChain} {y} (hy : y ∈ forms ch.pub) : ∃ x ∈ forms ch, y = (x.1, x.2.toForm) := by
  rw [forms_pub] at hy; obtain ⟨x, hx, e⟩ := List.mem_map.1 hy; exact ⟨x, hx, e.symm⟩
theorem WitV.ring {ch : WChain} (h : WitV P H ch) {x} (hx : x ∈ forms ch) :
    Ring P H (anchor P H (ch.pub.take x.2.ℓ)) x.2 := ⟨(h.1.2.2.1 _ (mem_pub hx)).1, h.2 x hx⟩
theorem WitV.base (hP : P.Ok) (hH : Inj H) {ch : WChain} (h : WitV P H ch) : Base P H ch where
  n2 _ hx := (h.1.2.2.1 _ (mem_pub hx)).2.1
  n4 := h.1.2.2.2
  pairs _ hx := (h.ring hx).pairs hP
  cms _ hx := ((h.ring hx).last hP).2.2.2
  v x hx j hj := have v := h.2 x hx j hj; ⟨v.1, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩
  bal _ hx := (h.ring hx).bal hP hH

theorem mem_Yins {Y : WForm} {N} : N ∈ Y.ins ↔ ∃ j < Y.eff.c, N ∈ (Y.v j).ins := by simp [WForm.ins]
theorem mem_Youts {Y : WForm} {t} : t ∈ Y.outs H ↔ ∃ j < Y.eff.c, t ∈ (Y.v j).outs H := by
  simp [WForm.outs]
theorem outs_pad {Y : WForm} {t} (h : t ∈ Y.outs H) : ∃ a, t.ψ = H .pad a := by
  obtain ⟨j, _, h⟩ := mem_Youts.1 h
  obtain ⟨_, _, _, _, e⟩ := Cell.mem_outs.1 h; exact ⟨_, e⟩
theorem PairsOk.mem {Y : WForm} (h : PairsOk H Y) {p} : p ∈ Y.pairs ↔
    (∃ N ∈ Y.ins, p = (N.nf H Y.e, N.nf H (Y.e + 1))) ∨ ∃ t ∈ Y.outs H, p = (t.cm H, t.ψ) := by
  rw [h]; simp only [List.mem_flatMap, List.mem_range, List.mem_map, mem_Yins, mem_Youts]
  constructor
  · rintro ⟨j, hj, a, ha, rfl⟩
    cases a with
    | spend N θ => exact .inl ⟨N, ⟨j, hj, Cell.mem_ins.2 ⟨θ, ha⟩⟩, rfl⟩
    | out ak v θ κ s => exact .inr ⟨_, ⟨j, hj, Cell.mem_outs.2 ⟨ak, θ, s, ha, rfl⟩⟩, rfl⟩
  · rintro (⟨N, ⟨j, hj, m⟩, rfl⟩ | ⟨t, ⟨j, hj, m⟩, rfl⟩)
    · obtain ⟨θ, m⟩ := Cell.mem_ins.1 m; exact ⟨j, hj, _, m, rfl⟩
    · obtain ⟨ak, θ, s, m, e⟩ := Cell.mem_outs.1 m
      refine ⟨j, hj, _, m, ?_⟩; cases t; simp_all [Act.pair, Act.tri]
theorem mem_shows {Y : Form} {w} : w ∈ Y.shows ↔ ∃ p ∈ Y.pairs, p.1 = w ∨ p.2 = w := by
  simp only [Form.shows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, eq_comm]
theorem PairsOk.shows {Y : WForm} (h : PairsOk H Y) {w} : w ∈ Y.shows ↔
    (∃ N ∈ Y.ins, w = N.nf H Y.e ∨ w = N.nf H (Y.e + 1)) ∨ ∃ t ∈ Y.outs H, w = t.cm H ∨ w = t.ψ := by
  simp only [mem_shows, h.mem]
  constructor
  · rintro ⟨p, ⟨N, m, rfl⟩ | ⟨t, m, rfl⟩, e⟩
    · exact .inl ⟨N, m, e.imp .symm .symm⟩
    · exact .inr ⟨t, m, e.imp .symm .symm⟩
  · rintro (⟨N, m, e⟩ | ⟨t, m, e⟩)
    · exact ⟨_, .inl ⟨N, m, rfl⟩, e.imp .symm .symm⟩
    · exact ⟨_, .inr ⟨t, m, rfl⟩, e.imp .symm .symm⟩
theorem nf_ne_cm (hH : Inj H) {N : Full Nat} {f} {t : Tri Nat} : N.nf H f ≠ t.cm H := by
  simp [Full.nf, Tri.cm, hH.eq]
theorem nf_ne_out (hH : Inj H) {N : Full Nat} {f} {Y : WForm} {t} (h : t ∈ Y.outs H) : N.nf H f ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Full.nf, e, hH.eq]
theorem cm_ne_out (hH : Inj H) {t' : Tri Nat} {Y : WForm} {t} (h : t ∈ Y.outs H) : t'.cm H ≠ t.ψ := by
  obtain ⟨a, e⟩ := outs_pad h; simp [Tri.cm, e, hH.eq]
/-- a shown nullifier is one of a spend of the form -/
theorem PairsOk.nf (hH : Inj H) {Y : WForm} (h : PairsOk H Y) {N : Full Nat} {f}
    (m : N.nf H f ∈ Y.shows) : ∃ N' ∈ Y.ins, N.mk' H = N'.mk' H := by
  rcases h.shows.1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact ⟨N', m, ((Full.nf_inj hH).1 e).1⟩
  · exact ⟨N', m, ((Full.nf_inj hH).1 e).1⟩
  · exact absurd e (nf_ne_cm hH)
  · exact absurd e (nf_ne_out hH m)
theorem F_shows {ch : Chain} {f q} (m : q ∈ F P ch f) : ∃ x ∈ forms ch, q ∈ x.2.shows := by
  obtain ⟨a, ha, e⟩ := mem_F.1 m
  obtain ⟨x, hx, p, hp, rfl⟩ := mem_shown.1 ha
  refine ⟨x, hx, mem_shows.2 ⟨p, hp, ?_⟩⟩
  have e : (if _ then p.1 else p.2) = q := congrArg Prod.snd e
  split at e; exact .inl e; exact .inr e
theorem Base.leaf (hH : Inj H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {t : Tri Nat} :
    ((∃ p ∈ x.2.pairs, p.1 = t.cm H) ∨ t.cm H = x.2.cms) ↔ t ∈ x.2.makes H := by
  rw [B.cms x hx, Tri.cm_inj hH, WForm.makes, List.mem_append, List.mem_singleton]
  refine or_congr_left ⟨?_, fun m => ⟨_, (B.pairs x hx).mem.2 (.inr ⟨t, m, rfl⟩), rfl⟩⟩
  rintro ⟨p, hp, e⟩
  rcases (B.pairs x hx).mem.1 hp with ⟨N, _, rfl⟩ | ⟨t', m, rfl⟩
  · exact absurd e (nf_ne_cm hH)
  · exact (Tri.cm_inj hH).1 e ▸ m
theorem mem_made {ch : WChain} {t} : t ∈ made H ch ↔ ∃ x ∈ forms ch, t ∈ x.2.makes H := by
  simp only [made, List.mem_flatMap]
theorem mem_spent {ch : WChain} {N} : N ∈ spent ch ↔ ∃ x ∈ forms ch, N ∈ x.2.ins := by
  simp only [spent, List.mem_flatMap]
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

theorem Base.birth_absence (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) {ℓ x w} (hl : ℓ ≤ ch.length)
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
theorem birth_order (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ x w) : BirthOrder P H ch ℓ x w :=
  fun h hl ha v => (h.base hP hH).birth_absence hP hH hl ha v.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2
theorem leaf_made_form (hP : P.Ok) (hH : Inj H) (ch : WChain) (t) : LeafMade P H ch t :=
  fun h => ((h.base hP hH).leaf_iff hH).1

theorem Base.spend (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {s}
    (hs : s ∈ x.2.spends) : (index P s.2.π < x.1 ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧
      s.1.tri H ∈ Y.makes H) ∧ ∀ f < x.2.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨a, b, c⟩ := B.v x hx j hj
  have n := (B.n2 x hx).1
  have := (B.birth_absence hP hH (n.trans (forms_lt hx).le) rfl a b c).2 s hs
  exact ⟨⟨this.1.1.trans_le n, this.1.2⟩, this.2⟩
theorem spends_fst {Y : WForm} (h : ∀ j < Y.eff.c, V7 P H (Y.v j)) : Y.spends.map (·.1) = Y.ins := by
  unfold WForm.spends WForm.ins; rw [List.map_flatMap]
  exact List.flatMap_congr fun j hj => List.map_fst_zip (h j (List.mem_range.1 hj)).1.ge
theorem flat_sub {α β} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Sublist (g a)) →
    (l.flatMap f).Sublist (l.flatMap g)
  | [], _ => .slnil
  | a :: _, h => (h a (by simp)).append (flat_sub fun b hb => h b (by simp [hb]))
theorem PairsOk.ins_sub {Y : WForm} (h : PairsOk H Y) :
    (Y.ins.map fun N => (N.nf H Y.e, N.nf H (Y.e + 1))).Sublist Y.pairs := by
  rw [h, WForm.ins, List.map_flatMap]
  refine flat_sub fun j _ => ?_
  unfold Cell.ins
  induction (Y.v j).acts with
  | nil => simp
  | cons a l ih =>
    cases a with
    | spend => exact ih.cons_cons _
    | out => exact ih.cons _
theorem PairsOk.outs_sub {Y : WForm} (h : PairsOk H Y) :
    ((Y.outs H).map fun t => (t.cm H, t.ψ)).Sublist Y.pairs := by
  rw [h, WForm.outs, List.map_flatMap]
  refine flat_sub fun j _ => ?_
  unfold Cell.outs
  induction (Y.v j).acts with
  | nil => simp
  | cons a l ih =>
    cases a with
    | spend => exact ih.cons _
    | out => exact ih.cons_cons _
/-- the spends of a chain with their forms -/
def sp (ch : WChain) : List ((Nat × WForm) × Full Nat × Evid) :=
  (forms ch).flatMap fun x => x.2.spends.map fun s => (x, s)
theorem mem_sp {ch a} : a ∈ sp ch ↔ a.1 ∈ forms ch ∧ a.2 ∈ a.1.2.spends := by
  simp only [sp, List.mem_flatMap, List.mem_map]
  exact ⟨by rintro ⟨x, hx, s, hs, rfl⟩; exact ⟨hx, hs⟩, fun h => ⟨_, h.1, _, h.2, rfl⟩⟩
theorem Base.sp_spent {ch} (B : Base P H ch) : (sp ch).map (·.2.1) = spent ch := by
  unfold sp spent; rw [List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  rw [List.map_map, ← spends_fst fun j hj => (B.v x hx j hj).2.1]; rfl
theorem Base.spend_window_base (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) : (sp ch).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1.1 / P.E < b.2.2.birth P := by
  let g : (Nat × WForm) × Full Nat × Evid → Shown := fun a =>
    ⟨a.1.1 / P.E, a.1.2.e, (a.2.1.nf H a.1.2.e, a.2.1.nf H (a.1.2.e + 1))⟩
  have sub : ((sp ch).map g).Sublist (shown P ch.pub) := by
    rw [shown, forms_pub, List.flatMap_map, sp, List.map_flatMap]
    refine flat_sub fun x hx => ?_
    have := ((B.pairs x hx).ins_sub).map fun p => (⟨x.1 / P.E, x.2.e, p⟩ : Shown)
    rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at this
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
  obtain ⟨n1, n2, n3⟩ := B.n2 _ ha
  have n4 := n3.trans (ep_le n1)
  have fl : (g a).filed = (a.1.1 / P.E, b.2.1.nf H (a.1.1 / P.E)) := by
    simp only [g, Shown.filed, Full.nf, ← e]
    split
    · rename_i c; rw [c]
    · rw [show a.1.1 / P.E = a.1.2.e + 1 by omega]
  have le' : a.1.1 / P.E ≤ b.1.2.e + 1 := (Nat.div_le_div_right le).trans (B.n2 _ hb).2.1
  rw [fl] at c1 c2
  by_contra hc
  refine (B.spend hP hH hb hb').2 (a.1.1 / P.E) ?_ (by omega) (mem_F.2 ⟨_, ma, fl⟩)
  have d1 : a.1.1 / P.E ≠ b.1.2.e := fun d => c1 (by rw [d])
  have d2 : a.1.1 / P.E ≠ b.1.2.e + 1 := fun d => c2 (by rw [d])
  omega
theorem spend_window_form (hP : P.Ok) (hH : Inj H) (ch : WChain) : SpendWindow P H ch := fun h => by
  have := (h.base hP hH).spend_window_base hP hH
  rw [show ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)) =
    (sp ch).map fun a => (a.1.1, a.2) by simp [sp, List.map_flatMap, Function.comp_def]]
  exact List.pairwise_map.2 this
end PrunedLedger
