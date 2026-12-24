import PrunedLedger.SupplyLists
import Ledger.MintedLocality
import Ledger.RingWithoutPremise
/-! Supply integrity on witnessed chains (M.Wd), first for an injective H that never outputs 0.
On a clean list of calls, any H agrees with such a function. ChainSupply.lean uses this to state the claims for any H, up to a break. -/
namespace PrunedLedger.M
variable {T : Table} {P : Params} {H : Hash Nat} {ch : WChain} {r : Row}
theorem Table.Ok.row (hT : T.Ok) (h) : T.row h ∈ T.rows ∧ (T.row h).first ≤ h := by
  obtain ⟨r, a, b⟩ := hT.zero
  have : T.rows.filter (·.first ≤ h) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨a, by simp [b]⟩)
  rw [Table.row, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast this]
  exact (List.mem_filter.1 (List.getLast_mem this)).imp_right of_decide_eq_true
theorem Table.Ok.at (hT : T.Ok) (h) : (T.at h).Ok := hT.par _ (hT.row h).1
theorem Cells.ring {c h Y} (l : Cells T H P c h Y) (n : N1 P Y.toForm) : LiftedAnchors.Ring P H 0 Y :=
  ⟨n, fun j hj => let ⟨_, _, ⟨_, a, b, c, d, e, _⟩, _⟩ := l j hj; ⟨trivial, a, b, c, d, e, trivial⟩⟩
theorem Cells.w {c h Y} (l : Cells T H P c h Y) : CellsW T H P c h Y := fun j hj =>
  let ⟨ℓ, q, ⟨a, b, c, _, d⟩, e⟩ := l j hj; ⟨ℓ, q, ⟨a, b, c, d⟩, e⟩
theorem CellsW.ring {c h Y} (l : CellsW T H P c h Y) (n : N1 P Y.toForm) : RingOnly.Ring P H 0 Y :=
  ⟨n, fun j hj => let ⟨_, _, ⟨_, a, b, d, e, _⟩, _⟩ := l j hj; ⟨trivial, a, b, trivial, d, e⟩⟩
theorem Ring.w2 {Y} (l : Ring T H r Y) : LiftedAnchors.Ring (T.par r) H 0 Y :=
  ⟨l.1, fun j hj => let ⟨a, b, c, d, e⟩ := l.2 j hj; ⟨trivial, a, b, c, d, e, trivial⟩⟩
theorem Wd.wv (W : Wd T H ch) : Wv T H ch := ⟨W.1, fun x hx => (W.2.2 x hx).imp_right fun a => ⟨a.1.1, a.1.2.1, a.2.w⟩⟩
theorem Wd.ring (h : Wd T H ch) {x} (hx : x ∈ forms ch) : Mint H x.2 ∨ LiftedAnchors.Ring (T.at x.1) H 0 x.2 :=
  (h.2.2 x hx).imp_right fun a => a.2.ring a.1.1
theorem Mint.facts {Y} (m : Mint H Y) : Y.eff.id ≠ 0 ∧ Y.eff.n = 0 ∧ Y.eff.A = [H .mint [Y.eff.id]] ∧ Y.pairs = [] ∧
    Y.makes H = [Y.change] ∧ Y.change.ψ = H .mint [Y.eff.id] ∧ Y.cms = Y.change.cm H ∧ Bal H Y ∧ Y.fee = 0 ∧
    PairsOk H Y ∧ Y.spends = [] ∧ ∀ j < Y.eff.c, V7 P H (Y.v j) := by
  obtain ⟨κ, v, a, e⟩ := m
  generalize Y.eff.id = id at a e ⊢; subst e
  refine ⟨a, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, fun j hj => ?_⟩
  · show (0 : Int) = 0 + ((v : Int) - 0) + -(v : Int) + 0; omega
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    exact ⟨rfl, nofun⟩
theorem ring_overlap_core {P' : Params} (hP : P.Ok) (hP' : P'.Ok) (hH : Inj H) {X Y : WForm} (hX : LiftedAnchors.Ring P H 0 X)
    (hY : LiftedAnchors.Ring P' H 0 Y) (hs : SamePsi H X Y ∨ (∃ a ∈ X.eff.A, a ∈ Y.eff.A) ∨ X.eff.tx H = Y.eff.tx H) :
    (∃ g ∈ X.grounds H, g ∈ Y.grounds H) ∧
    ((∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id)) := by
  have d : ∀ i j, (X.op P H i).desc H = (Y.op P' H j).desc H → (X.v i).ρ = (Y.v j).ρ :=
    fun i j e => congrArg Opening.ρ ((Opening.desc_inj hH).1 e)
  have : ∃ i < X.eff.c, ∃ j < Y.eff.c, (X.v i).ρ = (Y.v j).ρ := by
    rcases hs with ⟨t, ht, t', ht', e⟩ | ⟨a, ha, ha'⟩ | e
    · obtain ⟨i, hi, a⟩ := hX.psi hP ht
      obtain ⟨j, hj, b⟩ := hY.psi hP' ht'
      refine ⟨i, hi, j, hj, ?_⟩
      rcases a with ⟨s, a⟩ | a <;> rcases b with ⟨s', b⟩ | b <;> rw [a, b] at e
      · simp [hH.eq] at e; exact e.1
      · simp [hH.eq, Opening.desc] at e
      · simp [hH.eq, Opening.desc] at e
      · exact d _ _ e
    · obtain ⟨i, hi, a⟩ := Eff.mem_A.1 ha
      obtain ⟨j, hj, b⟩ := Eff.mem_A.1 ha'
      exact ⟨i, hi, j, hj, d _ _ (by rw [hX.desc hi, hY.desc hj, a, b])⟩
    · have e := (Eff.tx_inj hH).1 e
      exact ⟨0, hX.1.c_pos hP, 0, hY.1.c_pos hP',
        d _ _ (by rw [hX.desc (hX.1.c_pos hP), hY.desc (hY.1.c_pos hP'), e])⟩
  obtain ⟨i, hi, j, hj, e⟩ := this
  obtain ⟨i', _, _, a, ga⟩ := (LiftedAnchors.ring_balance hP hH 0 X hX).2 i hi
  obtain ⟨j', _, _, b, gb⟩ := (LiftedAnchors.ring_balance hP' hH 0 Y hY).2 j hj
  rw [a, b] at e; simp [hH.eq] at e
  rw [← e.2] at gb
  refine ⟨⟨_, ga, gb⟩, ?_⟩
  generalize (X.v i').g = g at *
  simp only [WForm.grounds, List.mem_append, List.mem_map] at ga gb
  rcases ga with ⟨N, hN, a⟩ | a <;> rcases gb with ⟨N', hN', b⟩ | b
  · exact .inl ⟨N, hN, N', hN', a.trans b.symm⟩
  · subst a; simp [Full.cm, Tri.cm, hH.eq] at b
  · subst b; simp [Full.cm, Tri.cm, hH.eq] at a
  · right; simp at a b; refine ⟨a.1, ?_⟩; have := a.2.symm.trans b.2; simpa [hH.eq] using this
theorem part (hP : P.Ok) (hH : Inj H) {X Y : WForm} (m : Mint H X) (r : LiftedAnchors.Ring P H 0 Y) :
    ¬ SamePsi H X Y ∧ (∀ a ∈ X.eff.A, a ∉ Y.eff.A) ∧ X.eff.tx H ≠ Y.eff.tx H := by
  obtain ⟨-, n, A, -, k, ψ, -⟩ := m.facts (P := P)
  refine ⟨fun ⟨t, a, u, b, e⟩ => ?_, fun a ha hb => ?_, fun e => ?_⟩
  · rw [k, List.mem_singleton] at a; rw [a, ψ] at e
    obtain ⟨j, -, ⟨s, g⟩ | g⟩ := r.psi hP b <;> rw [g] at e <;> cases (hH.eq.1 e).1
  · obtain ⟨j, hj, e⟩ := Eff.mem_A.1 hb
    rw [A, List.mem_singleton] at ha; rw [ha, ← r.desc hj] at e; cases (hH.eq.1 e).1
  · have := r.1.1; rw [← (Eff.tx_inj hH).1 e, n] at this; cases this
theorem share {P' : Params} (hP : P.Ok) (hP' : P'.Ok) (hH : Inj H) {X Y : WForm} (x : Mint H X ∨ LiftedAnchors.Ring P H 0 X) (y : Mint H Y ∨ LiftedAnchors.Ring P' H 0 Y)
    (s : SamePsi H X Y ∨ (∃ a ∈ X.eff.A, a ∈ Y.eff.A) ∨ X.eff.tx H = Y.eff.tx H) :
    (∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id) := by
  rcases x with x | x <;> rcases y with y | y
  · obtain ⟨i, -, A, -, k, ψ, -⟩ := x.facts (P := P); obtain ⟨-, -, A', -, k', ψ', -⟩ := y.facts (P := P)
    refine .inr ⟨i, ?_⟩
    rcases s with s | s | s
    · simpa [SamePsi, k, k', ψ, ψ', hH.eq] using s
    · simpa [A, A', hH.eq] using s
    · rw [(Eff.tx_inj hH).1 s]
  · obtain ⟨a, b, c⟩ := part hP' hH x y
    exact (s.elim a (·.elim (fun ⟨w, p, q⟩ => b w p q) c)).elim
  · obtain ⟨a, b, c⟩ := part hP hH y x
    exact (s.elim (a ·.symm) (·.elim (fun ⟨w, p, q⟩ => b w q p) (c ·.symm))).elim
  · exact (ring_overlap_core hP hP' hH x y s).2
theorem ring_balance (hT : T.Ok) (hH : Inj H) (r Y) : RingBalance T H r Y := fun m R => LiftedAnchors.ring_balance (hT.par r m) hH 0 Y R.w2
theorem ring_overlap (hT : T.Ok) (hH : Inj H) (r r' X Y) : RingOverlap T H r r' X Y := fun m m' R R' =>
  ring_overlap_core (hT.par r m) (hT.par r' m') hH R.w2 R'.w2
theorem Wd.n3 (W : Wd T H ch) (y) (hy : y ∈ forms ch.pub) : N3 y.2 := by
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  exact (W.2.2 x hx).elim (fun m => by simp [N3, Form.shows, (m.facts (P := T.P)).2.2.2.1]) (·.1.2.2.1)
structure Base (T : Table) (H : Hash Nat) (ch : WChain) : Prop where
  n2 : ∀ x ∈ forms ch, ∀ s ∈ x.2.spends, x.2.e ≤ x.1 / T.P.E ∧ x.1 / T.P.E ≤ x.2.e + 1
  n4 : N4 T.P ch.pub
  pairs : ∀ x ∈ forms ch, PairsOk H x.2
  cms : ∀ x ∈ forms ch, x.2.cms = x.2.change.cm H
  v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, (∀ s ∈ x.2.spends, CellsW T H (T.at x.1) ch.pub x.1 x.2) ∧
    V7 T.P H (x.2.v j)
  bal : ∀ x ∈ forms ch, Bal H x.2
  fee : ∀ x ∈ forms ch, x.2.fee ≤ x.2.last.w
theorem Wv.le (hT : T.Ok) (hH : Inj H) (h : Wv T H ch) {x} (hx : x ∈ forms ch) : x.2.e ≤ x.1 / T.P.E := by
  rcases h.2 x hx with ⟨_, _, _, e⟩ | a
  · rw [e]; exact Nat.zero_le _
  obtain ⟨ℓ, l, v⟩ := a.2.2 0 (a.1.c_pos (hT.at _))
  have e : ep T.P ℓ = x.2.e := (List.cons.inj (hH.eq.1 v.1.1).2).1
  exact e ▸ ep_le l
theorem Wv.base (hT : T.Ok) (hH : Inj H) (h : Wv T H ch) : Base T H ch :=
  have no : ∀ {Y : WForm} {s}, s ∈ Y.spends → ¬ Mint H Y := fun a m => by
    rw [(m.facts (P := T.P)).2.2.2.2.2.2.2.2.2.2.1] at a; cases a
  have R : ∀ {x}, x ∈ forms ch → Mint H x.2 ∨ RingOnly.Ring (T.at x.1) H 0 x.2 := fun hx =>
    (h.2 _ hx).imp_right fun a => a.2.2.ring a.1
  { n2 := fun x hx _ a => ⟨h.le hT hH hx, ((h.2 x hx).resolve_left (no a)).2.1⟩
    n4 := h.1
    pairs := fun _ hx => (R hx).elim (fun m => (m.facts (P := T.P)).2.2.2.2.2.2.2.2.2.1) (·.pairs (hT.at _))
    cms := fun _ hx => (R hx).elim (fun m => (m.facts (P := T.P)).2.2.2.2.2.2.1) fun r => (r.last (hT.at _)).2.2.2
    v := fun x hx j hj => ⟨fun _ a => ((h.2 x hx).resolve_left (no a)).2.2, (h.2 x hx).elim
      (fun m => m.facts.2.2.2.2.2.2.2.2.2.2.2 j hj) fun a => (a.2.2 j hj).choose_spec.2.1.2.2.2.2.2⟩
    bal := fun _ hx => (R hx).elim (fun m => (m.facts (P := T.P)).2.2.2.2.2.2.2.1) (·.bal (hT.at _) hH)
    fee := fun _ hx => (R hx).elim (fun m => (m.facts (P := T.P)).2.2.2.2.2.2.2.2.1 ▸ Nat.zero_le _)
      fun r => (r.last (hT.at _)).1.trans (r.last (hT.at _)).2.1 }
theorem Wd.base (hT : T.Ok) (hH : Inj H) (h : Wd T H ch) : Base T H ch := h.wv.base hT hH
theorem Wd.balfee (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) (x) (hx : x ∈ forms ch) :
    Bal H x.2 ∧ x.2.fee ≤ x.2.last.w := ⟨(W.base hT hH).bal x hx, (W.base hT hH).fee x hx⟩
theorem Base.leaf (hH : Inj H) {ch} (B : Base T H ch) {x} (hx : x ∈ forms ch) {t : Tri Nat} :
    ((∃ p ∈ x.2.pairs, p.1 = t.cm H) ∨ t.cm H = x.2.cms) ↔ t ∈ x.2.makes H := by
  rw [B.cms x hx, Tri.cm_inj hH, WForm.makes, List.mem_append, List.mem_singleton]
  refine or_congr_left ⟨?_, fun m => ⟨_, (B.pairs x hx).mem.2 (.inr ⟨t, m, rfl⟩), rfl⟩⟩
  rintro ⟨p, hp, e⟩
  rcases (B.pairs x hx).mem.1 hp with ⟨N, _, rfl⟩ | ⟨t', m, rfl⟩
  · exact absurd e (nf_ne_cm hH)
  · exact (Tri.cm_inj hH).1 e ▸ m
theorem Base.leaf_iff (hH : Inj H) {ch} (B : Base T H ch) {t : Tri Nat} :
    Leaf ch.pub (t.cm H) ↔ t ∈ made H ch := by
  rw [PrunedLedger.leaf_iff, mem_made]
  constructor
  · rintro ⟨y, hy, r⟩; obtain ⟨x, hx, rfl⟩ := of_mem_pub hy; exact ⟨x, hx, (B.leaf hH hx).1 r⟩
  · rintro ⟨x, hx, r⟩; exact ⟨_, mem_pub hx, (B.leaf hH hx).2 r⟩
theorem MeetsPairs.F_ne (hH : Inj H) {ch} (B : MeetsPairs H ch) (f) : 0 ∉ F T.P ch.pub f := fun m => by
  obtain ⟨y, hy, m⟩ := F_shows m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases (PairsOk.shows (B x hx)).1 m with ⟨N', m, e | e⟩ | ⟨t, m, e | e⟩
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · exact hH.ne e.symm
  · obtain ⟨a, e'⟩ := outs_pad m; exact hH.ne (e'.symm.trans e.symm)
theorem climb_index (hT : T.Ok) (hH : Inj H) (t : Tag) {x π ls} (hx : x ≠ 0) (c : Climbs T.P (H t) x π (forest T.P (H t) ls)) :
    index T.P π < ls.length ∧ x ∈ ls.getD (index T.P π) [] := PrunedLedger.paths_sound (P := T.at 0) (hT.at 0) hH t hx c
theorem F_final (hT : T.Ok) {ch : Chain} {ℓ f q} (hf : f < ep T.P ℓ) : q ∈ F T.P (ch.take ℓ) f ↔ q ∈ F T.P ch f :=
  PrunedLedger.F_final (P := T.at 0) (hT.at 0) hf
theorem read_fresh (hT : T.Ok) (hH : Inj H) (ch ℓ q f r) : ReadFresh T H ch ℓ q f r := by
  rintro B hl ⟨i, h1, h2, c⟩
  have len : (ch.pub.take ℓ).length = ℓ := by simp [hl]
  obtain ⟨a, b⟩ := climb_index hT hH .hn (hH.ne) c
  have hf : f < ep T.P ℓ := by simpa [files, len, i] using a
  simp only [i, files, len, List.getD, List.getElem?_map, List.getElem?_range hf, Option.map_some,
    Option.getD_some, file, List.mem_map, hH.eq, true_and, List.cons.injEq, and_true] at b
  obtain ⟨⟨lo, hi⟩, m, rfl, rfl⟩ := b
  rw [← F_final hT hf]
  exact ⟨hf, gap_absent (fun z => B.F_ne hH f ((F_final hT hf).1 z)) m h1 h2⟩
theorem an_open (hH : Inj H) {c ℓ e a b sp} (h : an T H c ℓ = H .an [e, a, b, sp]) : e = ep T.P ℓ ∧
    a = rt T.P H (c.take ℓ) ∧ b = hist T.P H (c.take ℓ) ∧ sp = span T H (ancs T H c ℓ) := by
  simpa [an, hH.eq] using h.symm
theorem Base.spend_source (hT : T.Ok) (hH : Inj H) (B : Base T H ch) {ℓ} {w : Wit} (hl : ℓ ≤ ch.length)
    (e2 : w.rt = rt T.P H (ch.pub.take ℓ)) (v7 : V7 T.P H w) : ∀ s ∈ w.spends,
    index T.P s.2.π < ℓ ∧ ∃ Y, (index T.P s.2.π, Y) ∈ forms ch ∧ s.1.tri H ∈ Y.makes H := by
  have len : (ch.pub.take ℓ).length = ℓ := by simp [hl]
  intro s hs
  · have c := v7.2 s hs
    rw [e2] at c
    obtain ⟨a, b⟩ := climb_index hT hH .nd (hH.ne) c
    rw [List.length_map, len] at a
    refine ⟨a, ?_⟩
    have a' : index T.P s.2.π < ch.length := by omega
    simp only [List.getD, List.getElem?_map, List.getElem?_take, a, if_true, WChain.pub,
      List.getElem?_eq_getElem a', Option.map_some, Option.getD_some, leaves, List.mem_flatMap,
      List.mem_map, List.mem_append, List.mem_singleton] at b
    obtain ⟨_, ⟨Y, hY, rfl⟩, b⟩ := b
    have m : (index T.P s.2.π, Y) ∈ forms ch := mem_forms.2 ⟨_, List.getElem?_eq_getElem a', hY⟩
    exact ⟨Y, m, (B.leaf hH m).1 b⟩
theorem anchor_spends (hT : T.Ok) (hH : Inj H) (r ch ℓ x w sp) : AnchorSpends T H r ch ℓ x w sp := fun W hl a v =>
  have B := W.base hT hH
  let ⟨e1, e2, e3, e4⟩ := an_open hH (a.symm.trans v.1)
  ⟨e1, e4, B.spend_source hT hH hl e2 v.2.2.2.2.2.2, fun v8 s hs f hf hb =>
    let ⟨r, _, o⟩ := v8.1 s hs f hf hb; (read_fresh hT hH ch ℓ _ f r B.pairs hl (e3 ▸ o)).2⟩
theorem leaf_made_form (hT : T.Ok) (hH : Inj H) (ch : WChain) (t) : LeafMade T H ch t :=
  fun h => ((h.base hT hH).leaf_iff hH).1
theorem Base.spend (hT : T.Ok) (hH : Inj H) {ch} (B : Base T H ch) {x} (hx : x ∈ forms ch) {s}
    (hs : s ∈ x.2.spends) : (index T.P s.2.π < x.1 ∧ ∃ Y, (index T.P s.2.π, Y) ∈ forms ch ∧
      s.1.tri H ∈ Y.makes H) ∧ ∀ f < x.2.e, s.2.birth T.P ≤ f → s.1.nf H f ∉ F T.P ch.pub f := by
  have h0 := hs
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨ℓ, n, ⟨a, -, -, -, -, b⟩, c⟩ := (B.v x hx j hj).1 s h0 j hj
  have := B.spend_source hT hH (n.trans (forms_lt hx).le) (an_open hH a).2.1 b s hs
  exact ⟨⟨this.1.trans_le n, this.2⟩, c s hs⟩
theorem Base.sp_spent {ch} (B : Base T H ch) : (sp ch).map (·.2.1) = spent ch := by
  unfold sp spent; rw [List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  rw [List.map_map, ← spends_fst fun j hj => (B.v x hx j hj).2]; rfl
theorem Base.spend_once_core (hT : T.Ok) (hH : Inj H) {ch} (B : Base T H ch) : (sp ch).Pairwise fun a b =>
    a.2.1.mk' H = b.2.1.mk' H → a.1.1 / T.P.E < b.2.2.birth T.P := by
  let g : (Nat × WForm) × Full Nat × Evid → Shown := fun a =>
    ⟨a.1.1 / T.P.E, a.1.2.e, (a.2.1.nf H a.1.2.e, a.2.1.nf H (a.1.2.e + 1))⟩
  have sub : ((sp ch).map g).Sublist (shown T.P ch.pub) := by
    rw [shown, forms_pub, List.flatMap_map, sp, List.map_flatMap]
    refine flat_sub fun x hx => ?_
    have := ((B.pairs x hx).ins_sub).map fun p => (⟨x.1 / T.P.E, x.2.e, p⟩ : Shown)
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
  have fl : (g a).filed = (a.1.1 / T.P.E, b.2.1.nf H (a.1.1 / T.P.E)) := by
    simp only [g, Shown.filed, Full.nf, ← e]
    split
    · rename_i c; rw [c]
    · rw [show a.1.1 / T.P.E = a.1.2.e + 1 by omega]
  have le' : a.1.1 / T.P.E ≤ b.1.2.e + 1 := (Nat.div_le_div_right le).trans (B.n2 _ hb _ hb').2
  rw [fl] at c1 c2
  by_contra hc
  refine (B.spend hT hH hb hb').2 (a.1.1 / T.P.E) ?_ (by omega) (mem_F.2 ⟨_, ma, fl⟩)
  have d1 : a.1.1 / T.P.E ≠ b.1.2.e := fun d => c1 (by rw [d])
  have d2 : a.1.1 / T.P.E ≠ b.1.2.e + 1 := fun d => c2 (by rw [d])
  omega
theorem Base.ins_sp (B : Base T H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) :
    ∃ s ∈ x.2.spends, s.1 = N := by
  rw [← spends_fst fun j hj => (B.v x hx j hj).2] at m; exact List.mem_map.1 m
theorem Base.earlier (hT : T.Ok) (hH : Inj H) (B : Base T H ch) {x} (hx : x ∈ forms ch) {N}
    (m : N ∈ x.2.ins) : ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H := by
  obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
  obtain ⟨⟨a, Y, b, c⟩, _⟩ := B.spend hT hH hx hs
  exact ⟨_, b, a, c⟩
theorem Base.spent_made (hT : T.Ok) (hH : Inj H) (B : Base T H ch) {N} (m : N ∈ spent ch) :
    N.tri H ∈ made H ch := by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  obtain ⟨y, hy, _, c⟩ := B.earlier hT hH hx m
  exact mem_made.2 ⟨y, hy, c⟩
theorem spent_once_step (hT : T.Ok) (hH : Inj H) (B : Base T H ch) {h} (A : OneBirth H ch h) :
    (sp ch).Pairwise fun a b => b.1.1 ≤ h → a.2.1 ≠ b.2.1 := by
  refine ((B.spend_once_core hT hH).and (sp_sorted ch)).imp_of_mem fun {a b} ha hb ⟨l, le⟩ hh e => ?_
  obtain ⟨ha, ha'⟩ := mem_sp.1 ha; obtain ⟨hb, hb'⟩ := mem_sp.1 hb
  obtain ⟨⟨a1, X, a2, a3⟩, _⟩ := B.spend hT hH ha ha'
  obtain ⟨⟨b1, Y, b2, b3⟩, _⟩ := B.spend hT hH hb hb'
  have l := l (by rw [e])
  have : index T.P a.2.2.π = index T.P b.2.2.π := by
    by_contra c
    exact A _ a2 _ b2 (by simp only; omega) (by simp only; omega) c ⟨_, a3, _, b3, by rw [e]⟩
  have : b.2.2.birth T.P ≤ a.1.1 / T.P.E := Nat.div_le_div_right (by omega)
  omega
theorem unshared_step (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) {h} (A : OneBirth H ch h) :
    (forms ch).Pairwise fun x y => y.1 ≤ h → ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) := by
  have B := W.base hT hH
  have b := spent_once_step hT hH B A
  rw [sp, List.pairwise_flatMap] at b
  have n := W.2.1
  rw [N6, forms_pub, List.pairwise_map] at n
  refine (b.2.and n).imp_of_mem fun {x y} hx hy ⟨b, n⟩ hh s => ?_
  rcases share (hT.at _) (hT.at _) hH (W.ring hx) (W.ring hy) s with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
  · obtain ⟨s, hs, rfl⟩ := B.ins_sp hx m
    obtain ⟨s', hs', rfl⟩ := B.ins_sp hy m'
    exact b _ (List.mem_map_of_mem hs) _ (List.mem_map_of_mem hs') hh ((Full.cm_inj hH).1 e)
  · exact n a e
theorem oneBirth (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) (h) : OneBirth H ch h := by
  induction h with
  | zero => intro _ _ _ _ h; omega
  | succ h ih =>
    have c : (forms ch).Pairwise fun x y => x.1 < h + 1 → y.1 < h + 1 → x.1 ≠ y.1 → ¬ SamePsi H x.2 y.2 :=
      (unshared_step hT hH W ih).imp fun c _ b _ s => c (by omega) (.inl s)
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rcases Nat.lt_trichotomy i j with l | rfl | l
    · exact List.pairwise_iff_getElem.1 c i j hi hj l
    · exact fun _ _ n => absurd rfl n
    · exact fun a b n s => List.pairwise_iff_getElem.1 c j i hj hi l b a n.symm s.symm
theorem Wd.far (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) :
    (forms ch).Pairwise fun x y => ¬ (SamePsi H x.2 y.2 ∨ (∃ a ∈ x.2.eff.A, a ∈ y.2.eff.A) ∨
      x.2.eff.tx H = y.2.eff.tx H) :=
  (unshared_step hT hH W (oneBirth hT hH W ch.length)).imp_of_mem fun _ hy c => c (forms_lt hy).le
theorem Wd.spent_nodup (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) : (spent ch).Nodup := by
  have B := W.base hT hH
  rw [← B.sp_spent]
  exact List.pairwise_map.2 ((spent_once_step hT hH B (oneBirth hT hH W ch.length)).imp_of_mem
    fun _ hb c => c (forms_lt (mem_sp.1 hb).1).le)
theorem Wd.psi_nodup (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) : ((made H ch).map (·.ψ)).Nodup := by
  rw [made, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x hx => (W.2.2 x hx).elim (fun m => by simp [(m.facts (P := T.P)).2.2.2.2.1])
    fun r => (r.2.ring r.1.1).makes_nodup (hT.at _) hH ?_, (W.far hT hH).imp fun c a ha b hb e => ?_⟩
  · have n := r.1.2.2.1
    have s := (PairsOk.outs_sub ((W.base hT hH).pairs x hx)).map (·.2)
    rw [List.map_map] at s
    exact (List.nodup_append.1 n).1.sublist (s.trans (snd_sub _))
  · obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, m', rfl⟩ := List.mem_map.1 hb
    exact c (.inl ⟨t, m, u, m', e⟩)
theorem Wd.psi_inj (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) {t u} (a : t ∈ made H ch) (b : u ∈ made H ch)
    (e : t.ψ = u.ψ) : t = u := List.inj_on_of_nodup_map (W.psi_nodup hT hH) a b e
theorem Wd.mk_inj (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) {N N' : Full Nat} (a : N.tri H ∈ made H ch)
    (b : N'.tri H ∈ made H ch) (e : N.mk' H = N'.mk' H) : N = N' :=
  (Full.tri_inj hH).1 (W.psi_inj hT hH a b ((Full.mk_inj hH).1 e).2.2.2)
theorem Wd.apart (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) : Apart H ch.pub := by
  rw [Apart, forms_pub, List.pairwise_map]
  exact (W.far hT hH).imp fun c => ⟨fun e => c (.inr (.inr e)), fun a m m' => c (.inr (.inl ⟨a, m, m'⟩))⟩
theorem Wd.made_perm (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) :
    (made H ch).Perm (unspent H ch ++ (spent ch).map (·.tri H)) := by
  have n := (W.psi_nodup hT hH).of_map
  refine (List.filter_append_perm _ _).symm.trans (List.Perm.append_left _ ?_)
  refine (List.perm_ext_iff_of_nodup (n.filter _) ((W.spent_nodup hT hH).map
    fun _ _ e => (Full.tri_inj hH).1 e)).2 fun t => ?_
  simp only [List.mem_filter, List.mem_map, Full.cm, Tri.cm_inj hH, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_not, and_iff_right_iff_imp]
  rintro ⟨N, m, rfl⟩; exact (W.base hT hH).spent_made hT hH m
theorem Base.not_spent (B : Base T H ch) {N} (c : Credited T.P H ch.pub N) : N ∉ spent ch := fun m => by
  obtain ⟨x, hx, m⟩ := mem_spent.1 m
  exact c.2 _ (mem_shown.2 ⟨_, mem_pub hx, _, (B.pairs x hx).mem.2 (.inl ⟨N, m, rfl⟩), rfl⟩) rfl
theorem Wd.pool (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) : pool ch.pub = val (·.v) (unspent H ch) := by
  rw [pool_eq (W.balfee hT hH), val_perm (W.made_perm hT hH), val_append, val_tri]; omega
theorem Wd.covers (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) (Ns) : Covers T.P H ch.pub Ns := fun c n => by
  have B := W.base hT hH
  rw [W.pool hT hH, ← val_tri (H := H)]
  refine val_subperm (List.Nodup.subperm (n.of_map.map fun _ _ e => (Full.tri_inj hH).1 e) fun t m => ?_)
  obtain ⟨N, m', rfl⟩ := List.mem_map.1 m
  refine (mem_unspent hH).2 ⟨(B.leaf_iff hH).1 (c N m').1, fun s => ?_⟩
  obtain ⟨N', s, e⟩ := List.mem_map.1 s
  exact B.not_spent (c N m') ((Full.tri_inj hH).1 e ▸ s)
theorem Wd.mk_nodup (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) : ((spent ch).map (·.mk' H)).Nodup :=
  have B := W.base hT hH
  (W.spent_nodup hT hH).map_on fun _ a _ b e =>
    W.mk_inj hT hH (B.spent_made hT hH a) (B.spent_made hT hH b) e
theorem balance_form (hT : T.Ok) (hH : Inj H) (ch : WChain) (Ns) : SupplyBalance T H ch Ns := fun W =>
  have B := W.base hT hH
  ⟨B.bal, fun _ hx _ m => B.earlier hT hH hx m,
    ⟨(W.spent_nodup hT hH).map fun _ _ e => (Full.cm_inj hH).1 e, W.mk_nodup hT hH⟩,
    ⟨W.psi_nodup hT hH, (W.psi_nodup hT hH).of_map.map fun _ _ e => (Tri.cm_inj hH).1 e⟩,
    W.apart hT hH, W.pool hT hH, W.covers hT hH Ns⟩
theorem nf_distinct (hT : T.Ok) (hH : Inj H) (ch : WChain) (N N' f f') : NfDistinct T H ch N N' f f' :=
  fun W a b n e => have B := W.base hT hH
  n (by rw [W.mk_inj hT hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) ((Full.nf_inj hH).1 e).1])
theorem Wd.shown_nf (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) {N : Full Nat} (a : N.tri H ∈ made H ch)
    {x} (hx : x ∈ forms ch) {f} (m : N.nf H f ∈ x.2.shows) : N ∈ x.2.ins := by
  have B := W.base hT hH
  obtain ⟨N', m, e⟩ := (B.pairs x hx).nf hH m
  rwa [W.mk_inj hT hH a (B.spent_made hT hH (mem_spent.2 ⟨x, hx, m⟩)) e]
theorem nf_spend_only (hT : T.Ok) (hH : Inj H) (ch : WChain) (N f) : NfSpendOnly T H ch N f := by
  intro W l x hx i p hp e
  have B := W.base hT hH
  obtain ⟨j, hj, a, ha, g, rfl⟩ := (B.pairs x hx).get hp
  cases a with
  | spend N' θ =>
    have : N'.mk' H = N.mk' H := e.elim (fun e => ((Full.nf_inj hH).1 e).1) fun e => ((Full.nf_inj hH).1 e).1
    rw [← W.mk_inj hT hH (B.spent_made hT hH (mem_spent.2 ⟨x, hx, mem_Yins.2 ⟨j, hj,
      Cell.mem_ins.2 ⟨θ, ha⟩⟩⟩)) ((B.leaf_iff hH).1 l) this]
    exact ⟨θ, g⟩
  | out => simp [Act.pair, Act.tri, Tri.cm, Full.nf, hH.eq] at e
theorem Wd.credited_iff (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) {N : Full Nat} :
    Credited T.P H ch.pub N ↔ N.tri H ∈ made H ch ∧ N ∉ spent ch := by
  have B := W.base hT hH
  refine ⟨fun c => ⟨(B.leaf_iff hH).1 c.1, B.not_spent c⟩, fun c => ⟨(B.leaf_iff hH).2 c.1, fun a ha e => ?_⟩⟩
  obtain ⟨y, hy, p, hp, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  exact c.2 (mem_spent.2 ⟨x, hx, W.shown_nf hT hH c.1 hx (mem_shows.2 ⟨p, hp, .inl e⟩)⟩)
theorem Base.words (B : Base T H ch) {x} (hx : x ∈ forms ch) {w} (m : w ∈ x.2.shows ++ [x.2.cms]) :
    (∃ N ∈ x.2.ins, ∃ f, w = N.nf H f) ∨ (∃ t ∈ x.2.makes H, w = t.cm H) ∨ ∃ t ∈ x.2.outs H, w = t.ψ := by
  rcases List.mem_append.1 m with m | m
  · rcases (B.pairs x hx).shows.1 m with ⟨N, n, e | e⟩ | ⟨t, n, e | e⟩
    · exact .inl ⟨N, n, _, e⟩
    · exact .inl ⟨N, n, _, e⟩
    · exact .inr (.inl ⟨t, outs_makes n, e⟩)
    · exact .inr (.inr ⟨t, n, e⟩)
  · exact .inr (.inl ⟨_, by simp [WForm.makes], (List.mem_singleton.1 m).trans (B.cms x hx)⟩)
theorem covers_apart (hT : T.Ok) (hH : Inj H) (ch : WChain) (Ns) : CoversApart T H ch Ns := fun W => by
  refine ⟨W.covers hT hH Ns, ?_, W.apart hT hH⟩
  have B := W.base hT hH
  have k := W.mk_nodup hT hH
  rw [spent, List.map_flatMap, List.Nodup, List.pairwise_flatMap] at k
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨W.n3, ?_⟩
  rw [forms_pub, List.pairwise_map]
  refine (k.2.and (W.far hT hH)).imp_of_mem fun {x y} hx hy ⟨k, c⟩ a ha b hb e => ?_
  rcases B.words hx ha with ⟨N, n, f, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, n, rfl⟩ <;>
    rcases B.words hy hb with ⟨N', n', f', rfl⟩ | ⟨t', n', rfl⟩ | ⟨t', n', rfl⟩
  · exact k _ (List.mem_map_of_mem n) _ (List.mem_map_of_mem n') ((Full.nf_inj hH).1 e).1
  · exact nf_ne_cm hH e
  · exact nf_ne_out hH n' e
  · exact nf_ne_cm hH e.symm
  · exact c (.inl ⟨t, n, t', n', by rw [(Tri.cm_inj hH).1 e]⟩)
  · exact cm_ne_out hH n' e
  · exact nf_ne_out hH n e.symm
  · exact cm_ne_out hH n e.symm
  · exact c (.inl ⟨t, outs_makes n, t', outs_makes n', e⟩)
theorem tags_distinct (hT : T.Ok) (hH : Inj H) (ch : WChain) (N N' f f') : TagsDistinct T H ch N N' f f' := fun W => by
  have B := W.base hT hH
  refine ⟨?_, fun a b n => ⟨fun e => n ?_, nf_distinct hT hH ch N N' f f' W a b n⟩⟩
  · let L := (forms ch).flatMap fun x => (List.range x.2.eff.c).flatMap fun j =>
      (x.2.v j).acts.map fun a => (x, j, a)
    let s : Act Nat → Option (Full Nat) := fun | .spend N _ => some N | _ => none
    have a : shown T.P ch.pub = L.map fun t =>
        ⟨t.1.1 / T.P.E, t.1.2.e, t.2.2.pair H (t.1.2.v t.2.1).ρ t.1.2.e⟩ := by
      rw [shown, forms_pub, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x hx => ?_
      have := B.pairs x hx
      simp only [PairsOk] at this
      simp only [this, List.map_flatMap, List.map_map, Function.comp_def]
    have b : spent ch = L.filterMap fun t => s t.2.2 := by
      simp only [spent, L, WForm.ins, Cell.ins, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]
      congr; funext x; congr; funext j; congr; funext a; cases a <;> rfl
    have k := W.mk_nodup hT hH
    rw [b, List.Nodup, List.pairwise_map, List.pairwise_filterMap] at k
    rw [a, List.pairwise_map]
    refine k.imp fun {t u} k ⟨c, d⟩ => ?_
    obtain ⟨A, θ, e1, c⟩ := pair_nf hH c
    obtain ⟨A', θ', e2, d⟩ := pair_nf hH d
    exact k A (by rw [e1]) A' (by rw [e2]) (c.trans d.symm)
  · exact congrArg (Tri.cm H) (W.psi_inj hT hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) e)
theorem Wd.held_value_sum (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) (fo : Nat × WForm → Bool)
    (held : Tri Nat → Bool) (h : ∀ x ∈ forms ch, ∀ N ∈ x.2.ins, held (N.tri H) = !fo x) :
    (((forms ch).filter fo).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter fo).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!fo ·)).flatMap (·.2.makes H)).filter (!held ·)) := by
  have a := bal_sum (l := (forms ch).filter fo) fun x hx => W.balfee hT hH x (List.mem_filter.1 hx).1
  have b := val_split (·.v) held (((forms ch).filter fo).flatMap (·.2.makes H))
  have p := List.filter_append_perm fo (forms ch)
  have c := val_perm (v := Tri.v) (((p.flatMap_right fun x : Nat × WForm => x.2.makes H).trans
    (W.made_perm hT hH)).filter (!held ·))
  have d := val_perm (v := Tri.v) (((p.flatMap_right fun x : Nat × WForm => x.2.ins).map
    (Full.tri H)).filter (!held ·))
  rw [List.flatMap_append, List.map_append, List.filter_append, List.filter_eq_self.2,
    (List.filter_eq_nil_iff (p := (!held ·))).2, List.append_nil, val_tri] at d
  · rw [List.flatMap_append, List.filter_append, List.filter_append, val_append, val_append] at c
    unfold spent at c; linarith
  all_goals
    intro t m
    obtain ⟨N, m', rfl⟩ := List.mem_map.1 m
    obtain ⟨x, hx, n⟩ := List.mem_flatMap.1 m'
    obtain ⟨hx, k⟩ := List.mem_filter.1 hx
    rw [h x hx N n]; simpa using k
theorem spend_once (hT : T.Ok) (hH : Inj H) (ch : WChain) : SpendOnce T H ch := fun h => by
  have := (h.base hT hH).spend_once_core hT hH
  rw [show ((forms ch).flatMap fun x => x.2.spends.map fun s => (x.1, s)) =
    (sp ch).map fun a => (a.1.1, a.2) by simp [sp, List.map_flatMap, Function.comp_def]]
  exact List.pairwise_map.2 this
theorem AtAnchor.ring {ℓ Y} (A : AtAnchor T H r ch ℓ Y) : LiftedAnchors.Ring (T.par r) H 0 Y := A.2.2.2.ring A.2.2.1
theorem AtAnchor.made (hT : T.Ok) (hH : Inj H) (W : Wd T H ch) {ℓ Y} (A : AtAnchor T H r ch ℓ Y) {N}
    (m : N ∈ Y.ins) : N.tri H ∈ PrunedLedger.made H ch := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨ℓ', l, v, -⟩ := A.2.2.2 j hj
  rw [← List.map_fst_zip v.2.2.2.2.2.2.1.ge] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, X, a, b⟩ := (W.base hT hH).spend_source hT hH (l.trans A.2.1) (an_open hH v.1).2.1 v.2.2.2.2.2.2 s hs
  exact mem_made.2 ⟨_, a, b⟩
theorem meet_shared_input (hT : T.Ok) (hH : Inj H) (r) (ch : WChain) (ℓ Y) : MeetSharedInput T H r ch ℓ Y := by
  intro W A x hx m
  have s : SamePsi H x.2 Y → (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id) := fun s => by
    rcases share (hT.at _) (hT.par _ A.1) hH (W.ring hx) (.inr A.ring) (.inl s) with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
    · exact .inl ⟨N', m', (Full.cm_inj hH).1 e ▸ m⟩
    · exact .inr ⟨e ▸ a, e⟩
  rcases m with m | m
  · rcases meets_cases hH ((W.base hT hH).pairs x hx) (A.ring.pairs (hT.par _ A.1)) m with ⟨N, n, f, m⟩ | m
    · exact .inl ⟨N, n, W.shown_nf hT hH (A.made hT hH W n) hx m⟩
    · exact s m
  · exact s m

theorem fresh_form (hT : T.Ok) (hH : Inj H) (r) (ch : WChain) (ℓ Y) : FreshForm T H r ch ℓ Y := by
  intro W A c u y hy m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases meet_shared_input hT hH r ch ℓ Y W A x hx (.inl m) with ⟨N, a, b⟩ | ⟨a, b⟩
  · exact (W.base hT hH).not_spent (c N a) (mem_spent.2 ⟨x, hx, b⟩)
  · exact u.elim a fun u => u _ hy b
theorem covers_weak (hT : T.Ok) (hH : Inj H) (ch : WChain) (Ns) : CoversWeak T H ch Ns := by
  intro h c n
  have B := h.base hT hH
  let mp := (forms ch).flatMap fun x => (x.2.makes H).map fun t => (x.1, t)
  have mm : ∀ x ∈ forms ch, ∀ t ∈ x.2.makes H, (x.1, t) ∈ mp := fun x hx t m =>
    List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem m⟩
  have e : mp.map (·.2) = made H ch := by simp [mp, made, List.map_flatMap, Function.comp_def]
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (r := fun (N : Full Nat) (i : Nat) => N ∈ Ns → (i, N.tri H) ∈ mp)
    fun N => by
      by_cases m : N ∈ Ns
      · obtain ⟨x, hx, k⟩ := mem_made.1 ((B.leaf_iff hH).1 (c N m).1); exact ⟨_, fun _ => mm x hx _ k⟩
      · exact ⟨0, fun k => absurd k m⟩
  have s : (((sp ch).map fun a => (index T.P a.2.2.π, a.2.1.tri H)) ++
      Ns.map fun N => (g N, N.tri H)).Subperm mp := by
    refine List.Nodup.subperm (List.nodup_append.2 ⟨List.pairwise_map.2 ((B.spend_once_core hT hH).imp_of_mem
      fun {a b} ha _ l e => ?_), n.of_map.map fun _ _ e => (Full.tri_inj hH).1 (congrArg Prod.snd e),
      fun u hu w hw e => ?_⟩) fun u hu => ?_
    · simp only [Prod.mk.injEq, Full.tri_inj hH] at e
      have l := l (by rw [e.2])
      have := (B.spend hT hH (mem_sp.1 ha).1 (mem_sp.1 ha).2).1.1
      have : b.2.2.birth T.P ≤ a.1.1 / T.P.E := Nat.div_le_div_right (by omega)
      omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨N, m, rfl⟩ := List.mem_map.1 hw
      refine B.not_spent (c N m) ?_
      rw [← B.sp_spent]
      exact List.mem_map.2 ⟨a, ha, (Full.tri_inj hH).1 (congrArg Prod.snd e)⟩
    · rcases List.mem_append.1 hu with k | k
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 k
        obtain ⟨Y, y, t⟩ := (B.spend hT hH (mem_sp.1 ha).1 (mem_sp.1 ha).2).1.2
        exact mm _ y _ t
      · obtain ⟨N, m, rfl⟩ := List.mem_map.1 k; exact hg N m
  have v := val_subperm (v := (·.2.v)) s
  rw [pool_eq fun x hx => ⟨B.bal x hx, B.fee x hx⟩,
    ← e, ← B.sp_spent, val_map, val_map]
  rw [val_append, val_map, val_map] at v
  exact Int.le_sub_left_of_add_le v
end PrunedLedger.M
