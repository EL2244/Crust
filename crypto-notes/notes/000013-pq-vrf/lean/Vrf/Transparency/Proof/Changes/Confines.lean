import Vrf.Transparency.Proof.Changes.Carry
/-! # A server with both keys passes the changed carry check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored.Changed
open Classical Common Vrf.Nizk Vrf.Core Alternating Relation
variable {X Key S F Sh Ch C Sd A : Type} [Field F] [AddCommGroup Sh] {c : Cipher Key F Sh} {H : Hash X S F C Sd} {ρ : Rule F C A}
  {g g' : Gen S F Sh C A} {k k' : Key}
theorem getD_zipIdx {α M : Type} [Zero M] (f : α → M) (l : List α) (u v : List M) : ∀ a ∈ l.zipIdx u.length, (u ++ l.map f ++ v).getD a.2 0 = f a.1 := by
  induction l generalizing u with
  | nil => simp
  | cons b l ih =>
    refine List.forall_mem_cons.2 ⟨by simp, fun a m => ?_⟩
    simpa using ih (u ++ [f b]) a (by simpa using m)
/-- With links that match and entries that are sealed, honest shares pass. -/
theorem honest_shares (h2 : ∀ s : Sh, s + s = 0) (G : Ch → Link F → Sh) (γ : Ch × Sd) (se : ∀ a ∈ (ρ.left g g').entries, Sealed c H k g.pk a)
    (se' : ∀ a ∈ g'.carried, Sealed c H k' g'.pk a) (pe : (given c H ρ (ρ.left g g') k).Perm (taken c H (ρ.left g g') g' k k')) :
    ∃ share, ∑ i ∈ Finset.range ((ρ.left g g').entries.length + g'.carried.length), share i = 0 ∧
      (∀ a ∈ (ρ.left g g').entries.zipIdx, carryOk c (.ofSum G) γ.1 k k' (carryRow H ρ g { g' with share } γ.2 true a.2 a.1)) ∧
      ∀ a ∈ g'.carried.zipIdx (ρ.left g g').entries.length,
        carryOk c (.ofSum G) γ.1 k' k' (carryRow H ρ g { g' with share } γ.2 false a.2 a.1) := by
  let N := (ρ.left g g').entries.length + g'.carried.length
  let m : ℕ → Sh := fun i => c.short (c.E k' (H.pad γ.2 i))
  let f (a : F × Entry F C) := ((gives c H ρ k (g.pk, a) :: if a.2.kind = .update then [takes c H k a.1 (g.pk, a)] else []).map (G γ.1)).sum
  let f' (a : F × Entry F C) := ([takes c H k' (g'.closing a.1) (g'.pk, a)].map (G γ.1)).sum
  let b (i : ℕ) := ((ρ.left g g').entries.map f ++ g'.carried.map f').getD i 0
  have b1 : ∀ a ∈ (ρ.left g g').entries.zipIdx, b a.2 = f a.1 := getD_zipIdx f _ [] _
  have b2 : ∀ a ∈ g'.carried.zipIdx (ρ.left g g').entries.length, b a.2 = f' a.1 := by
    simpa [b] using getD_zipIdx f' g'.carried ((ρ.left g g').entries.map f) []
  refine ⟨fun i => b i + (m i + m ((i + 1) % N)), ?_, fun a ha => ⟨se _ (List.fst_mem_of_mem_zipIdx ha), ?_⟩,
    fun a ha => ⟨se' _ (List.fst_mem_of_mem_zipIdx ha), ?_⟩⟩
  · have e0 := sum_zipIdx b (ρ.left g g').entries 0
    rw [zero_add] at e0
    simp only [Finset.sum_add_distrib]
    rw [sum_cycle m, h2, add_zero, sum_zipIdx, e0, sum_zipIdx_eq b1, sum_zipIdx_eq b2]
    have : ((rows c H ρ k k' (closing g g')).flatten.map (G γ.1)).sum = 0 := by
      rw [(rows_perm.map _).sum_eq, List.map_append, List.sum_append, (pe.map _).sum_eq, h2]
    simpa [rows, closing, List.map_flatten, List.sum_flatten, Function.comp_def, f, f', Rule.left] using this
  · have := b1 a ha
    simp only [Test.ofSum, carryRow, links, Hash.carryRow, if_true, Bool.not_true, Bool.false_or, decide_eq_true_eq, map_add]
    exact (add_assoc ..).trans ((congrArg _ (h2 _)).trans ((add_zero _).trans this))
  · have := b2 a ha
    simp only [Test.ofSum, carryRow, links, Hash.carryRow, if_true, Bool.not_false, Bool.true_or, Bool.false_eq_true, if_false, map_add]
    exact (add_assoc ..).trans ((congrArg _ (h2 _)).trans ((add_zero _).trans this))

variable (c H ρ g k) in
def Next (a m : F × Entry F C) : Prop := m ∈ g.entries ∧ Succeeds c H ρ k g.pk a m
variable (c H ρ g k) in
def Reach (a : F × Entry F C) : Prop := ∃ b ∈ g.anchors, ReflTransGen (Next c H ρ g k) b a
theorem Next.ptr {a m} (h : Next c H ρ g k a m) : (gives c H ρ k (g.pk, a)).1 = m.1 := congrArg (·.1) h.2.2.2
theorem Reach.cases {a} (h : Reach c H ρ g k a) : a ∈ g.anchors ∨ ∃ b, Reach c H ρ g k b ∧ Next c H ρ g k b a := by
  obtain ⟨b, hb, r⟩ := h
  rcases r.cases_tail with rfl | ⟨d, r, n⟩
  exacts [.inl hb, .inr ⟨d, ⟨b, hb, r⟩, n⟩]
theorem Reach.mem {a} (h : Reach c H ρ g k a) : a ∈ g.entries := h.cases.elim (fun h => (mem_anchors.1 h).1) fun ⟨_, _, n⟩ => n.1
theorem next_name {a b} (h : ReflTransGen (Next c H ρ g k) a b) : uOf c H k g.pk a = uOf c H k g.pk b := by
  induction h with
  | refl => rfl
  | tail _ n ih => exact ih.trans (by simpa only [gives_eq, takes_eq] using congrArg (·.2.1) n.2.2.2)
variable (c H k') in
/-- The new anchor that takes the link `z`. -/
def build (p : Pk S F) (z : Link F) (com : C) (e : ℕ) : F × Entry F C :=
  let y := lab c H k' p z.2.1; let r := c.r k' (H.points p y 0)
  (y, ⟨c.E r (H.points p y 1), z.2.1 + c.E r (H.points p y 2), z.2.2 + c.E r (H.points p y 3), .carried, com, e⟩)
theorem build_takes [CharP F 2] (p : Pk S F) (z : Link F) (com : C) (e : ℕ) : takes c H k' z.1 (p, build c H k' p z com e) = z := by
  simp [takes_eq, uOf, dOf, rk, build, add_assoc, CharTwo.add_self_eq_zero]
theorem confines_proof : Confines := by
  intro X Key S F Sh Ch C Sd A _ _ c G H ρ g p' k k' start ⟨_, h2⟩ hm ho o o' ev nd an np
  let gv (a : F × Entry F C) := gives c H ρ k (g.pk, a)
  have pinj {a b} (ha : a ∈ g.entries) (hb : b ∈ g.entries) (e : (gv a).1 = (gv b).1) : a = b := List.inj_on_of_nodup_map np ha hb e
  obtain ⟨rest, hr⟩ := ho ((g.entries.filter fun a => ¬ Reach c H ρ g k a).map (·.1))
  let L := ρ.kept g.entries rest
  have hL {a} : a ∈ L ↔ Reach c H ρ g k a := by
    simp only [L, Rule.kept, List.mem_filter, hr, decide_eq_true_eq, List.mem_map]
    refine ⟨fun ⟨m, q⟩ => q.elim (fun q => ⟨a, mem_anchors.2 ⟨m, q⟩, .refl⟩) fun q => by_contra fun n => q ⟨a, ⟨m, n⟩, rfl⟩,
      fun r => ⟨r.mem, .inr fun ⟨b, ⟨m, n⟩, e⟩ => n (same_label nd m r.mem e ▸ r)⟩⟩
  have sub : L.Sublist g.entries := List.filter_sublist
  let E := L.filter fun a => ¬ ∃ m, Next c H ρ g k a m
  have hE {a} : a ∈ E ↔ Reach c H ρ g k a ∧ ¬ ∃ m, Next c H ρ g k a m := by simp only [E, List.mem_filter, hL, decide_eq_true_eq]
  have einj {a b} (ha : a ∈ E) (hb : b ∈ E) (e : lab c H k' p' (gv a).2.1 = lab c H k' p' (gv b).2.1) : a = b := by
    obtain ⟨⟨a', ha', ra⟩, na⟩ := hE.1 ha
    obtain ⟨⟨b', hb', rb⟩, nb⟩ := hE.1 hb
    have e : uOf c H k g.pk a = uOf c H k g.pk b := by simpa [lab, gv, gives_eq] using e
    obtain rfl : a' = b' := same_label nd (mem_anchors.1 ha').1 (mem_anchors.1 hb').1 ((an _ ha').2.symm.trans
      ((congrArg (lab c H k g.pk) ((next_name ra).trans (e.trans (next_name rb).symm))).trans (an _ hb').2))
    rcases ReflTransGen.total_of_right_unique (fun _ _ _ m m' => same_label nd m.1 m'.1 (m.ptr.symm.trans m'.ptr)) ra rb with r | r <;>
      rcases r.cases_head with rfl | ⟨d, n, -⟩
    exacts [rfl, absurd ⟨d, n⟩ na, rfl, absurd ⟨d, n⟩ nb]
  choose com hc using hm
  let bd (a : F × Entry F C) := build c H k' p' (gv a) (com ((gv a).1 ∈ g.entries.map (·.1))) start
  let g' : Gen S F Sh C A := ⟨p', start, E.map bd, fun y => if h : ∃ a ∈ E, (bd a).1 = y then (gv h.choose).1 else 0, fun _ => 0, rest⟩
  have ca : g'.carried = E.map bd := List.filter_eq_self.2 (List.forall_mem_map.2 fun _ _ => rfl)
  have cl {a} (ha : a ∈ E) : g'.closing (bd a).1 = (gv a).1 := by
    have h : ∃ b ∈ E, (bd b).1 = (bd a).1 := ⟨a, ha, rfl⟩
    simp only [g', dif_pos h]; rw [einj h.choose_spec.1 ha h.choose_spec.2]
  have ndE : E.Nodup := ((List.Nodup.of_map _ nd).sublist sub).filter _
  have tk : (g'.carried.map fun a => takes c H k' (g'.closing a.1) (g'.pk, a)) = E.map gv := by
    rw [ca, List.map_map]; exact List.map_congr_left fun a ha => by simp only [Function.comp, cl ha]; exact build_takes ..
  have pe : (given c H ρ (ρ.left g g') k).Perm (taken c H (ρ.left g g') g' k k') := by
    rw [taken, tk]
    refine ((List.filter_append_perm (fun a => decide (∃ m, Next c H ρ g k a m)) L).symm.map gv).trans ?_
    rw [List.map_append]
    refine .append ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun z => ?_) (.of_eq (congrArg _ (List.filter_congr fun _ _ => decide_not.symm)))
    · exact .of_map Prod.fst (by rw [List.map_map]; exact np.sublist ((List.filter_sublist.trans sub).map _))
    · exact .of_map Prod.fst (by rw [List.map_map]; exact nd.sublist ((List.filter_sublist.trans sub).map _))
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨fun ⟨a, ⟨ha, m, n⟩, e⟩ => ⟨m, ⟨hL.2 (let ⟨b, hb, r⟩ := hL.1 ha; ⟨b, hb, r.tail n⟩), n.2.1⟩, n.2.2.2.symm.trans e⟩,
        fun ⟨m, ⟨hm, u⟩, e⟩ => ?_⟩
      obtain q | ⟨a, r, n⟩ := (hL.1 hm).cases
      exacts [absurd u (mem_anchors.1 q).2, ⟨a, ⟨hL.2 r, m, n⟩, n.2.2.2.trans e⟩]
  have mk {a} : ρ.Marked (bd a).2 ↔ (gv a).1 ∈ g.entries.map (·.1) := by simp [Rule.Marked, bd, build, hc, -List.mem_map]
  refine ⟨g', rfl, rfl, fun γ => ?_, fun b hb q => ?_⟩
  · obtain ⟨share, s0, s1, s2⟩ := honest_shares (g := g) (g' := g') h2 G γ (fun a ha => (hL.1 ha).cases.elim (fun q => (an _ q).1)
      fun ⟨_, _, n⟩ => n.2.2.1) (ca ▸ List.forall_mem_map.2 fun _ _ => rfl) pe
    refine ⟨share, [⟨(.anchors (H.pub p') (g'.anchors.map (H.anchorRow p')), k', k'), ⟨o', rfl, List.forall_mem_map.2 fun b hb => ?_⟩, nofun⟩,
      ⟨(.carry _ _ γ.1 (List.map _ _), k, k'), ⟨o, o', nofun⟩, fun _ _ _ _ e => by cases e; exact List.forall_mem_map.2 s1⟩,
      ⟨(.carry _ _ γ.1 (List.map _ _), k', k'), ⟨o', o', nofun⟩, fun _ _ _ _ e => by cases e; exact List.forall_mem_map.2 s2⟩],
      ⟨ev, ?_, List.forall_mem_map.2 fun _ _ => ⟨le_rfl, Nat.lt_succ_self _⟩, ca ▸ List.forall_mem_map.2 fun _ _ => rfl,
        fun _ m => ⟨_, .head _, List.mem_map_of_mem m⟩⟩, ?_, ?_, fun b hb m hm u e => ?_, fun b hb => ?_, s0,
      fun _ m => ⟨_, .tail _ (.head _), List.mem_map_of_mem m⟩, fun _ m => ⟨_, .tail _ (.tail _ (.head _)), List.mem_map_of_mem m⟩⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 (mem_anchors.1 hb).1
      exact ⟨rfl, congrArg (lab c H k' p') (congrArg (·.2.1) (build_takes p' (gv a) _ start))⟩
    · rw [List.map_map]; exact ndE.map_on fun a ha b hb => einj ha hb
    · have := pe.length_eq
      have := List.length_eq_length_filter_add (l := ρ.kept g.entries g'.rest) (fun a => decide (a.2.kind = .update))
      rw [← left_anchors (ρ := ρ) (g' := g')]
      simp only [given, taken, List.length_append, List.length_map, Gen.anchors, Rule.left, ne_eq, decide_not] at *
      show g'.carried.length = _
      omega
    · have : (g'.carried.map fun a => g'.closing a.1) = E.map fun a => (gv a).1 := by
        have := congrArg (List.map Prod.fst) tk
        rwa [List.map_map, List.map_map] at this
      exact this ▸ np.sublist ((List.filter_sublist.trans sub).map _)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (ca ▸ hb)
      obtain q | ⟨d, r, n⟩ := (hL.1 hm).cases
      · exact (mem_anchors.1 q).2 u
      · exact (hE.1 ha).2 ⟨m, pinj r.mem (hE.1 ha).1.mem (n.ptr.trans (e.symm.trans (cl ha))) ▸ n⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (ca ▸ hb)
      exact mk.trans (iff_of_eq (congrArg (· ∈ _) (cl ha).symm))
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (ca ▸ hb)
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (mk.1 q)
    exact ⟨a, hL.2 (hE.1 ha).1, m, hm, e ▸ (build_takes ..).symm, fun s => (hE.1 ha).2 ⟨m, hm, s⟩⟩
end Vrf.Transparency.Anchored.Changed
