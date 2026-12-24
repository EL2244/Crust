import Ledger.LiftedAnchorClaims
import Ledger.RingOnlyProofs
import Ledger.ApprovalCounts
import Ledger.WordPrefixes
/-! The ring, chain and authority proofs for lifted anchors -/
namespace PrunedLedger.LiftedAnchors
variable (P : Params) (H : Hash Nat)
/-- N1 and V2 to V6; True holds the places of the clauses of V that these proofs do not use -/
abbrev Ring (an : Nat) (Y : WForm) : Prop := N1 P Y.toForm ∧ ∀ j < Y.eff.c,
  True ∧ V2 H (Y.inst P an j) (Y.v j) ∧ V3 P H (Y.inst P an j) (Y.v j) ∧ V4 H (Y.inst P an j) (Y.v j) ∧
  V5 P H (Y.inst P an j) (Y.v j) ∧ V6 H (Y.inst P an j) (Y.v j) ∧ True
def RingBalance (an : Nat) (Y : WForm) : Prop := Ring P H an Y → Bal H Y ∧ ∀ j < Y.eff.c, ∃ i < Y.eff.c,
  (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H
def SharedGround (an an' : Nat) (X Y : WForm) : Prop := Ring P H an X → Ring P H an' Y →
  (SamePsi H X Y ∨ (∃ a ∈ X.eff.A, a ∈ Y.eff.A) ∨ X.eff.tx H = Y.eff.tx H) →
  (∃ g ∈ X.grounds H, g ∈ Y.grounds H) ∧
  ((∃ N ∈ X.ins, ∃ N' ∈ Y.ins, N.cm H = N'.cm H) ∨ (X.eff.id ≠ 0 ∧ X.eff.id = Y.eff.id))
variable {P H} {S : Scheme Nat} {ch : WChain}
theorem Ring.ringOnly {an Y} (r : Ring P H an Y) : RingOnly.Ring P H an Y :=
  ⟨r.1, fun j hj => let ⟨_, a, b, _, c, d, _⟩ := r.2 j hj; ⟨trivial, a, b, trivial, c, d⟩⟩
theorem Lifted.ring {h Y} (l : Lifted P H ch h Y) (n : N1 P Y.toForm) : Ring P H 0 Y :=
  ⟨n, fun j hj => let ⟨_, _, _, a, b, c, d, e, _⟩ := l j hj; ⟨trivial, a, b, c, d, e, trivial⟩⟩
theorem Ring.desc {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) : (Y.op P H j).desc H = Y.eff.a j := by
  have := (h.2 j hj).2.2.1.2
  simp only [Form.inst] at this
  rw [← this, WForm.op]; congr 2
  · split <;> simp
  · split <;> simp_all
theorem Ring.prev (hH : Inj H) {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    (Y.v j).prev = Y.op P H ((j + Y.eff.c - 1) % Y.eff.c) := by
  rw [← Opening.desc_inj hH, h.desc (Nat.mod_lt _ (by omega))]; exact (h.2 j hj).2.1.2.2
theorem Ring.prev_succ (hH : Inj H) {an Y j} (h : Ring P H an Y) (hj : j + 1 < Y.eff.c) :
    (Y.v (j + 1)).prev = Y.op P H j := by
  rw [h.prev hH hj, show j + 1 + Y.eff.c - 1 = j + Y.eff.c by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
theorem Ring.prev_zero (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y) :
    (Y.v 0).prev = Y.op P H (Y.eff.c - 1) := by
  have := h.1.c_pos hP
  rw [h.prev hH this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
theorem Ring.cellPairs {an Y j} (h : Ring P H an Y) (hj : j < Y.eff.c) :
    chunk P Y.pairs j = (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := (h.2 j hj).2.2.2.2.2.1
theorem Ring.pairs (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.pairs =
    (List.range Y.eff.c).flatMap fun j => (Y.v j).acts.map (·.pair H (Y.v j).ρ Y.e) := by
  rw [← chunks_eq (h.1.le_cC hP)]
  exact List.flatMap_congr fun j hj => h.cellPairs (List.mem_range.1 hj)
theorem Ring.last (hP : P.Ok) {an Y} (h : Ring P H an Y) : Y.fee ≤ Y.last.cap ∧ Y.last.cap ≤ Y.last.w ∧
    Y.last.w ≤ P.M ∧ Y.cms = Y.change.cm H := by
  have hc := h.1.c_pos hP
  have := (h.2 (Y.eff.c - 1) (by omega)).2.2.2.2.1.2.2 (Y.fee, Y.cms)
    (by simp [Form.inst]; omega)
  exact this
theorem Ring.psi (hP : P.Ok) {an Y t} (h : Ring P H an Y) (ht : t ∈ Y.makes H) :
    ∃ j < Y.eff.c, (∃ s, t.ψ = H .pad [(Y.v j).ρ, s]) ∨ t.ψ = (Y.op P H j).desc H := by
  have hc := h.1.c_pos hP
  simp only [WForm.makes, WForm.outs, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_singleton, Cell.mem_outs] at ht
  rcases ht with ⟨j, hj, _, _, s, _, e⟩ | rfl
  · exact ⟨j, hj, .inl ⟨s, e⟩⟩
  · exact ⟨Y.eff.c - 1, by omega, .inr (h.desc (by omega)).symm⟩
theorem Ring.bal (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y) : Bal H Y := h.ringOnly.bal hP hH
theorem ring_balance (hP : P.Ok) (hH : Inj H) (an : Nat) (Y : WForm) : RingBalance P H an Y := by
  intro h; refine ⟨h.bal hP hH, ?_⟩
  have hc := h.1.c_pos hP
  let good := fun j => ∃ i < Y.eff.c,
    (Y.v i).clear ∧ (Y.v j).ρ = H .rho [(Y.v i).τ, (Y.v i).g] ∧ (Y.v i).g ∈ Y.grounds H
  have v4 := fun j hj => (h.2 j hj).2.2.2.1
  have clr : ∀ j < Y.eff.c, (Y.v j).clear → good j := by
    intro j hj hcl
    obtain ⟨a, b⟩ := (v4 j hj).2.2.2 hcl
    refine ⟨j, hj, hcl, a, ?_⟩
    simp only [WForm.grounds, WForm.ins, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
    rcases b with ⟨N, hN, e⟩ | ⟨b, e⟩
    · exact .inl ⟨N, ⟨j, hj, hN⟩, e.symm⟩
    · right; simp only [Form.inst] at b e; simp [b, e]
  have new0 : (Y.v 0).new := (v4 0 hc).1 (by simp [Form.inst])
  have up : ∀ j < Y.eff.c, (Y.v j).owed = false → good j := by
    intro j hj
    induction j with
    | zero => intro ho; apply clr 0 hj; simpa [Cell.owed, new0] using ho
    | succ j ih =>
      intro ho
      by_cases hcl : (Y.v (j+1)).clear = true
      · exact clr _ hj hcl
      simp [Cell.owed, hcl] at ho
      have e := (v4 _ hj).2.2.1 (by simp [ho.1])
      have p := h.prev_succ hH hj
      rw [p] at ho e
      have := ih (by omega) (by have := ho.2; simp only [WForm.op, Cell.opening] at this; simpa using this)
      simp only [good]; rw [e]; exact this
  have down : ∀ k j, j + k + 1 = Y.eff.c → good j := by
    intro k
    induction k with
    | zero =>
      intro j hj; apply up j (by omega)
      have := (v4 0 hc).2.1 new0
      rw [h.prev_zero hP hH, show Y.eff.c - 1 = j by omega] at this
      simp only [WForm.op, Cell.opening] at this; simpa using this
    | succ k ih =>
      intro j hj
      by_cases ho : (Y.v j).owed = false
      · exact up j (by omega) ho
      have hj' : j + 1 < Y.eff.c := by omega
      have p := h.prev_succ hH hj'
      have e := (v4 _ hj').2.2.1 (by
        intro hn; have := (v4 _ hj').2.1 hn
        rw [p] at this; simp only [WForm.op, Cell.opening] at this; simp_all)
      have := ih (j + 1) (by omega)
      simp only [good] at this ⊢; rw [e, p] at this; exact this
  intro j hj; exact down (Y.eff.c - j - 1) j (by omega)
theorem shared_ground (hP : P.Ok) (hH : Inj H) (an an' : Nat) (X Y : WForm) : SharedGround P H an an' X Y := by
  intro hX hY hs
  have d : ∀ i j, (X.op P H i).desc H = (Y.op P H j).desc H → (X.v i).ρ = (Y.v j).ρ :=
    fun i j e => congrArg Opening.ρ ((Opening.desc_inj hH).1 e)
  have : ∃ i < X.eff.c, ∃ j < Y.eff.c, (X.v i).ρ = (Y.v j).ρ := by
    rcases hs with ⟨t, ht, t', ht', e⟩ | ⟨a, ha, ha'⟩ | e
    · obtain ⟨i, hi, a⟩ := hX.psi hP ht
      obtain ⟨j, hj, b⟩ := hY.psi hP ht'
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
      exact ⟨0, hX.1.c_pos hP, 0, hY.1.c_pos hP,
        d _ _ (by rw [hX.desc (hX.1.c_pos hP), hY.desc (hY.1.c_pos hP), e])⟩
  obtain ⟨i, hi, j, hj, e⟩ := this
  obtain ⟨i', _, _, a, ga⟩ := (ring_balance hP hH an X hX).2 i hi
  obtain ⟨j', _, _, b, gb⟩ := (ring_balance hP hH an' Y hY).2 j hj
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
structure Base (P : Params) (H : Hash Nat) (ch : WChain) : Prop where
  n2 : ∀ x ∈ forms ch, x.2.e ≤ x.1 / P.E ∧ x.1 / P.E ≤ x.2.e + 1
  n4 : N4 P ch.pub
  pairs : ∀ x ∈ forms ch, PairsOk H x.2
  cms : ∀ x ∈ forms ch, x.2.cms = x.2.change.cm H
  v : ∀ x ∈ forms ch, ∀ j < x.2.eff.c, (∃ ℓ ≤ x.1, V1 H (x.2.inst P (anchor P H (ch.pub.take ℓ)) j) (x.2.v j)) ∧
    V7 P H (x.2.v j) ∧ V8 P H (x.2.inst P 0 j) (x.2.v j)
  bal : ∀ x ∈ forms ch, Bal H x.2
theorem WitV.ring (h : WitV P H ch) {x} (hx : x ∈ forms ch) : Ring P H 0 x.2 :=
  (h.2 x hx).ring (h.1.2.2.1 _ (mem_pub hx)).1
/-- V1 gives e = ep ℓ_j ≤ y -/
theorem WitV.le (hP : P.Ok) (hH : Inj H) (h : WitV P H ch) {x} (hx : x ∈ forms ch) : x.2.e ≤ x.1 / P.E := by
  obtain ⟨ℓ, l, v⟩ := h.2 x hx 0 ((h.ring hx).1.c_pos hP)
  have e : ep P (ch.pub.take ℓ).length = x.2.e := (List.cons.inj (hH.eq.1 v.1).2).1
  exact e ▸ ep_le (by rw [List.length_take]; omega)
theorem WitV.base (hP : P.Ok) (hH : Inj H) (h : WitV P H ch) : Base P H ch where
  n2 _ hx := ⟨h.le hP hH hx, (h.1.2.2.1 _ (mem_pub hx)).2.1⟩
  n4 := h.1.2.2.2
  pairs _ hx := (h.ring hx).pairs hP
  cms _ hx := ((h.ring hx).last hP).2.2.2
  v x hx j hj := let ⟨ℓ, l, v⟩ := h.2 x hx j hj; ⟨⟨ℓ, l, v.1⟩, v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2⟩
  bal _ hx := (h.ring hx).bal hP hH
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
theorem birth_epoch_spends (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ x w) : BirthEpochSpends P H ch ℓ x w :=
  fun h hl ha v => (h.base hP hH).birth_epoch_spends_base hP hH hl ha v.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2
theorem birth_leaf_made (hP : P.Ok) (hH : Inj H) (ch : WChain) (t) : BirthLeafMade P H ch t :=
  fun h => ((h.base hP hH).leaf_iff hH).1
theorem Base.spend (hP : P.Ok) (hH : Inj H) {ch} (B : Base P H ch) {x} (hx : x ∈ forms ch) {s}
    (hs : s ∈ x.2.spends) : (index P s.2.π < x.1 ∧ ∃ Y, (index P s.2.π, Y) ∈ forms ch ∧
      s.1.tri H ∈ Y.makes H) ∧ ∀ f < x.2.e, s.2.birth P ≤ f → s.1.nf H f ∉ F P ch.pub f := by
  simp only [WForm.spends, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨j, hj, hs⟩ := hs
  obtain ⟨⟨ℓ, n, a⟩, b, c⟩ := B.v x hx j hj
  have := (B.birth_epoch_spends_base hP hH (n.trans (forms_lt hx).le) rfl a b c).2 s hs
  exact ⟨⟨this.1.1.trans_le n, this.1.2⟩, this.2⟩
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
  obtain ⟨n4, n2⟩ := B.n2 _ ha
  have fl : (g a).filed = (a.1.1 / P.E, b.2.1.nf H (a.1.1 / P.E)) := by
    simp only [g, Shown.filed, Full.nf, ← e]
    split
    · rename_i c; rw [c]
    · rw [show a.1.1 / P.E = a.1.2.e + 1 by omega]
  have le' : a.1.1 / P.E ≤ b.1.2.e + 1 := (Nat.div_le_div_right le).trans (B.n2 _ hb).2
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
theorem Base.ins_sp (B : Base P H ch) {x} (hx : x ∈ forms ch) {N} (m : N ∈ x.2.ins) :
    ∃ s ∈ x.2.spends, s.1 = N := by
  rw [← spends_fst fun j hj => (B.v x hx j hj).2.1] at m; exact List.mem_map.1 m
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
  rcases (shared_ground hP hH _ _ _ _ (W.1.ring hx) (W.1.ring hy) s).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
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
theorem Ring.change_psi (hP : P.Ok) {an Y} (h : Ring P H an Y) : ∃ a, Y.change.ψ = H .cell a :=
  ⟨_, (h.desc (j := Y.eff.c - 1) (by have := h.1.c_pos hP; omega)).symm⟩
theorem Ring.makes_nodup (hP : P.Ok) (hH : Inj H) {an Y} (h : Ring P H an Y)
    (n : ((Y.outs H).map (·.ψ)).Nodup) : ((Y.makes H).map (·.ψ)).Nodup := by
  rw [WForm.makes, List.map_append, List.nodup_append]
  refine ⟨n, by simp, fun a ha b hb e => ?_⟩
  obtain ⟨t, m, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, e1⟩ := outs_pad m
  obtain ⟨y, e2⟩ := h.change_psi hP
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  rw [hb, e1, e2, hH.eq] at e; simp at e
theorem Wd.psi_nodup (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) : ((made H ch).map (·.ψ)).Nodup := by
  rw [made, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun x hx => (W.1.ring hx).makes_nodup hP hH ?_, (W.far hP hH).imp fun c a ha b hb e => ?_⟩
  · have n := (W.1.1.2.2.1 _ (mem_pub hx)).2.2
    have s := (PairsOk.outs_sub ((W.1.ring hx).pairs hP)).map (·.2)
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
    Bal H x.2 ∧ x.2.fee ≤ x.2.last.w :=
  ⟨(W.ring hx).bal hP hH, ((W.ring hx).last hP).1.trans ((W.ring hx).last hP).2.1⟩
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
theorem Wd.credited_iff (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) {N : Full Nat} :
    Credited P H ch.pub N ↔ N.tri H ∈ made H ch ∧ N ∉ spent ch := by
  have B := W.1.base hP hH
  refine ⟨fun c => ⟨(B.leaf_iff hH).1 c.1, B.not_spent c⟩, fun c => ⟨(B.leaf_iff hH).2 c.1, fun a ha e => ?_⟩⟩
  obtain ⟨y, hy, p, hp, rfl⟩ := mem_shown.1 ha
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  exact c.2 (mem_spent.2 ⟨x, hx, W.shown_nf hP hH c.1 hx (mem_shows.2 ⟨p, hp, .inl e⟩)⟩)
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
    (m : N ∈ Y.ins) : N.tri H ∈ made H ch := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨ℓ', l, v⟩ := A.2.2 j hj
  rw [← List.map_fst_zip v.2.2.2.2.2.2.1.1.ge] at m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨⟨_, X, a, b⟩, _⟩ := (birth_epoch_spends hP hH ch ℓ' _ _ W (l.trans A.1) rfl v).2 s hs
  exact mem_made.2 ⟨_, a, b⟩
theorem no_preemption (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ Y) : NoPreemption P H ch ℓ Y := by
  intro W A x hx m
  have s : SamePsi H x.2 Y → (∃ N ∈ Y.ins, N ∈ x.2.ins) ∨ (Y.eff.id ≠ 0 ∧ x.2.eff.id = Y.eff.id) := fun s => by
    rcases (shared_ground hP hH _ _ _ _ (W.1.ring hx) (A.2.2.ring A.2.1) (.inl s)).2 with ⟨N, m, N', m', e⟩ | ⟨a, e⟩
    · exact .inl ⟨N', m', (Full.cm_inj hH).1 e ▸ m⟩
    · exact .inr ⟨e ▸ a, e⟩
  rcases m with m | m
  · rcases meets_cases hH ((W.1.ring hx).pairs hP) ((A.2.2.ring A.2.1).pairs hP) m with ⟨N, n, f, m⟩ | m
    · exact .inl ⟨N, n, W.shown_nf hP hH (A.made hP hH W.1 n) hx m⟩
    · exact s m
  · exact s m
theorem public_fresh_unmet (hP : P.Ok) (hH : Inj H) (ch : WChain) (ℓ Y) : PublicFreshUnmet P H ch ℓ Y := by
  intro W A c u y hy m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  rcases no_preemption hP hH ch ℓ Y W A x hx (.inl m) with ⟨N, a, b⟩ | ⟨a, b⟩
  · exact (W.1.base hP hH).not_spent (c N a) (mem_spent.2 ⟨x, hx, b⟩)
  · exact u.elim a fun u => u _ hy b
theorem Base.words (B : Base P H ch) {x} (hx : x ∈ forms ch) {w} (m : w ∈ x.2.shows ++ [x.2.cms]) :
    (∃ N ∈ x.2.ins, ∃ f, w = N.nf H f) ∨ (∃ t ∈ x.2.makes H, w = t.cm H) ∨ ∃ t ∈ x.2.outs H, w = t.ψ := by
  rcases List.mem_append.1 m with m | m
  · rcases (B.pairs x hx).shows.1 m with ⟨N, n, e | e⟩ | ⟨t, n, e | e⟩
    · exact .inl ⟨N, n, _, e⟩
    · exact .inl ⟨N, n, _, e⟩
    · exact .inr (.inl ⟨t, outs_makes n, e⟩)
    · exact .inr (.inr ⟨t, n, e⟩)
  · exact .inr (.inl ⟨_, by simp [WForm.makes], (List.mem_singleton.1 m).trans (B.cms x hx)⟩)
theorem public_covers_apart (hP : P.Ok) (hH : Inj H) (ch : WChain) (Ns) : PublicCoversApart P H ch Ns := fun W => by
  refine ⟨W.covers hP hH Ns, ?_, W.apart hP hH⟩
  have B := W.1.base hP hH
  have k := W.mk_nodup hP hH
  rw [spent, List.map_flatMap, List.Nodup, List.pairwise_flatMap] at k
  rw [List.Nodup, List.pairwise_flatMap]
  refine ⟨fun y hy => (W.1.1.2.2.1 y hy).2.2, ?_⟩
  rw [forms_pub, List.pairwise_map]
  refine (k.2.and (W.far hP hH)).imp_of_mem fun {x y} hx hy ⟨k, c⟩ a ha b hb e => ?_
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
-- Distinctness of nonces and nullifiers (see PublicNfUnlinked); this is not a privacy result.
theorem public_nf_unlinked (hP : P.Ok) (hH : Inj H) (ch : WChain) (N N' f f') : PublicNfUnlinked P H ch N N' f f' := fun W => by
  have B := W.1.base hP hH
  refine ⟨?_, fun a b n => ⟨fun e => n ?_, distinct_nullifiers hP hH ch N N' f f' W a b n⟩⟩
  · let L := (forms ch).flatMap fun x => (List.range x.2.eff.c).flatMap fun j =>
      (x.2.v j).acts.map fun a => (x, j, a)
    let s : Act Nat → Option (Full Nat) := fun | .spend N _ => some N | _ => none
    have a : shown P ch.pub = L.map fun t =>
        ⟨t.1.1 / P.E, t.1.2.e, t.2.2.pair H (t.1.2.v t.2.1).ρ t.1.2.e⟩ := by
      rw [shown, forms_pub, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x hx => ?_
      have := B.pairs x hx
      simp only [PairsOk] at this
      simp only [this, List.map_flatMap, List.map_map, Function.comp_def]
    have b : spent ch = L.filterMap fun t => s t.2.2 := by
      simp only [spent, L, WForm.ins, Cell.ins, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]
      congr; funext x; congr; funext j; congr; funext a; cases a <;> rfl
    have k := W.mk_nodup hP hH
    rw [b, List.Nodup, List.pairwise_map, List.pairwise_filterMap] at k
    rw [a, List.pairwise_map]
    refine k.imp fun {t u} k ⟨c, d⟩ => ?_
    obtain ⟨A, θ, e1, c⟩ := pair_nf hH c
    obtain ⟨A', θ', e2, d⟩ := pair_nf hH d
    exact k A (by rw [e1]) A' (by rw [e2]) (c.trans d.symm)
  · exact congrArg (Tri.cm H) (W.psi_inj hP hH ((B.leaf_iff hH).1 a) ((B.leaf_iff hH).1 b) e)
theorem Wd.foreign_theft_sum (hP : P.Ok) (hH : Inj H) (W : Wd P H ch) (fo : Nat × WForm → Bool)
    (held : Tri Nat → Bool) (h : ∀ x ∈ forms ch, ∀ N ∈ x.2.ins, held (N.tri H) = !fo x) :
    (((forms ch).filter fo).map fun x => x.2.eff.vb + (x.2.fee : Int)).sum
    + val (·.v) ((((forms ch).filter fo).flatMap (·.2.makes H)).filter held)
    + val (·.v) ((unspent H ch).filter (!held ·))
    = val (·.v) ((((forms ch).filter (!fo ·)).flatMap (·.2.makes H)).filter (!held ·)) := by
  have a := bal_sum (l := (forms ch).filter fo) fun x hx => W.1.balfee hP hH x (List.mem_filter.1 hx).1
  have b := val_split (·.v) held (((forms ch).filter fo).flatMap (·.2.makes H))
  have p := List.filter_append_perm fo (forms ch)
  have c := val_perm (v := Tri.v) (((p.flatMap_right fun x : Nat × WForm => x.2.makes H).trans
    (W.made_perm hP hH)).filter (!held ·))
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
theorem listed (hP : P.Ok) (hH : Inj H) {an Y runs avk β} {N N' : Full Nat} (r : Ring P H an Y)
    (s : Y.WitS P H S) (ok : ∀ R ∈ runs, R.Ok P H) (nf : NoForgery H S runs avk Y) (o : N.Of H avk β)
    (m : N' ∈ Y.ins) (e : N'.pk H = N.pk H) :
    ∃ R ∈ runs, R.avk = avk ∧ Truth H R Y ∧ Obeys P H R Y ∧ R.Lists (N'.note H) := by
  obtain ⟨j, hj, m⟩ := mem_Yins.1 m
  obtain ⟨R, hR, a, e, l1, l2⟩ := RingOnly.approval_needs_owner hP hH an Y runs avk β N 0 0 j r.ringOnly s ok nf hj (.inl ⟨o, N', m, .inl e⟩)
  obtain ⟨t, b⟩ := RingOnly.approval_truth_obeys hP hH an Y R r.ringOnly ⟨ok R hR, by rw [e]⟩
  obtain ⟨c, hc⟩ := zip_mem (l := R.cells) l1 (by have := (ok R hR).1.2.2.1; omega)
  have : N'.note H ∈ (c.acts.filter (·.spend)).map (·.N) := by
    rw [(t.2 _ hc).2.1]; exact List.mem_map.2 ⟨_, m, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 this
  rw [List.mem_filter] at hx
  exact ⟨R, hR, a, t, b, x, List.mem_flatMap.2 ⟨c, zip_fst hc, hx.1⟩, hx.2, e⟩
theorem approved (hP : P.Ok) (hH : Inj H) {ch runs os} (h : Honest P H S ch runs os) {o} (ho : o ∈ os)
    {x} (hx : x ∈ forms ch) (m : o.1 ∈ x.2.ins) : Approved P H ch runs o x.2 :=
  ⟨listed hP hH (h.1.1.ring hx) (h.2.1 x hx) h.2.2.1 ((h.2.2.2 o ho).2 x hx) (h.2.2.2 o ho).1 m rfl,
    count_one (f := fun y : Nat × WForm => y.2.eff.tx H)
      ((h.1.far hP hH).imp fun c e => c (.inr (.inr e))) hx⟩
theorem owner_decides (hP : P.Ok) (hH : Inj H) (ch runs os ℓ Y) : OwnerDecides P H S ch runs os ℓ Y := by
  intro h
  refine ⟨fun o ho l => ?_, fun A hin x hx m => ?_⟩
  · by_cases s : o.1 ∈ spent ch
    · obtain ⟨x, hx, m⟩ := mem_spent.1 s; exact .inr ⟨x, hx, approved hP hH h ho hx m⟩
    · exact .inl ((h.1.credited_iff hP hH).2 ⟨birth_leaf_made hP hH ch _ h.1.1 l, s⟩)
  · refine (no_preemption hP hH ch ℓ Y h.1 A x hx (.inl m)).imp_left ?_
    rintro ⟨N, a, b⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 (hin N a)
    exact ⟨o, ho, a, approved hP hH h ho hx b⟩
theorem public_show_owner (hP : P.Ok) (hH : Inj H) (ch runs o f) : PublicShowOwner P H S ch runs o f := by
  intro h y hy m
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have B := h.1.1.base hP hH
  obtain ⟨N', m', e⟩ := (B.pairs x hx).nf hH m
  obtain ⟨e1, e2, e3, e4⟩ := (Full.mk_inj hH).1 e
  have pk : N'.pk H = o.1.pk H := (Full.pk_inj hH).2 ⟨e2.symm, e1.symm⟩
  obtain ⟨a, b⟩ := h.2.2.2 o (by simp)
  obtain ⟨R, hR, a, t, _, l⟩ := listed hP hH (h.1.1.ring hx) (h.2.1 x hx) h.2.2.1 (b x hx) a m' pk
  refine ⟨R, hR, a, t.1, N'.v, by simpa only [Full.note, pk, e3, e4] using l, fun lf => ?_⟩
  rw [h.1.mk_inj hP hH (birth_leaf_made hP hH ch _ h.1.1 lf) (B.spent_made hP hH (mem_spent.2 ⟨x, hx, m'⟩)) e]
theorem foreign_theft_bound (hP : P.Ok) (hH : Inj H) (ch : WChain) (runs os) : ForeignTheftBound P H S ch runs os := by
  unfold ForeignTheftBound
  intro fo held ⟨W, ws, ok, ow⟩ _ hin
  refine ⟨W.foreign_theft_sum hP hH fo held fun x hx N n => ?_, fun x hx nf => ?_⟩
  · by_cases c : fo x = true
    · rw [c]; simp only [held, Bool.not_true, decide_eq_false_iff_not, List.mem_map, Full.tri_inj hH]
      rintro ⟨o, ho, rfl⟩
      obtain ⟨j, hj, n⟩ := mem_Yins.1 n
      obtain ⟨R, hR, _, e, _⟩ := RingOnly.approval_needs_owner hP hH _ x.2 runs o.2.1 o.2.2 o.1 0 0 j (W.1.ring hx).ringOnly (ws x hx) ok
        ((ow o ho).2 x hx) hj (.inl ⟨(ow o ho).1, _, n, .inl rfl⟩)
      simp only [fo, decide_eq_true_eq] at c
      exact c R hR (by rw [e])
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 (hin x hx c N n)
      simp only [c, held, Bool.not_false, decide_eq_true_eq]
      exact List.mem_map.2 ⟨o, ho, by rw [← e]⟩
  · simp only [fo, decide_eq_true_eq, not_forall, not_not] at nf
    obtain ⟨R, hR, e⟩ := nf
    exact ⟨R, hR, RingOnly.approval_truth_obeys hP hH _ x.2 R (W.1.ring hx).ringOnly ⟨ok R hR, e⟩⟩
theorem public_run_match (hP : P.Ok) (hH : Inj H) (ch R R') : PublicRunMatch P H ch R R' := by
  intro W ok ok' y hy e
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  have r := (W.ring hx).ringOnly
  obtain ⟨t, o⟩ := RingOnly.approval_truth_obeys hP hH _ _ R r ⟨ok, e⟩
  refine ⟨t.1, fun c hc => ?_, fun e' => ?_⟩
  · obtain ⟨o1, o2, o3⟩ := o.1 _ (zip_fst hc)
    obtain ⟨t1, -, -, t4⟩ := t.2 c hc
    refine ⟨fun a ha hs => ?_, fun f hf => ?_, o2, (Nat.div_lt_iff_lt_mul (by have := hP.L; omega)).1
      (Nat.lt_succ_of_le ((W.1.2.2.1 _ hy).2.1.trans (Nat.succ_le_succ o2))), t4, by
      rw [r.cellPairs (On.alikeW hH r ⟨ok, e⟩ hc).1]; simpa using congrArg List.length t1⟩
    · rw [r.cellPairs (On.alikeW hH r ⟨ok, e⟩ hc).1]
      have g := congrArg (·[a.2]?) t1
      simp only [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 ha, Option.map_some] at g ⊢
      obtain ⟨b, hb, g⟩ := Option.map_eq_some_iff.1 g.symm
      simp only [Prod.mk.injEq] at g
      rw [hb, show a.1.N.ψ = (a.1.N.tri H).ψ from rfl, ← g.2]
      cases b with
      | spend => exact absurd g.1.symm hs
      | out => rfl
    · have : c.2 = x.2.eff.c - 1 := by
        have := t4.1 (by rw [Option.mem_def] at hf; simp [hf]); omega
      obtain ⟨a, b, d, _⟩ := o1 f hf
      exact ⟨by rw [this, ← a]; exact b, d⟩
  · exact (RingOnly.approval_runs_disjoint hP hH _ _ R R' r ⟨ok, e⟩ ⟨ok', e'⟩).1.imp_right (.imp_right fun h => ⟨h.1, h.2.1⟩)
end PrunedLedger.LiftedAnchors
