import PrunedLedger.Shares
import Ledger.RingOnlyProofs
import Ledger.MadeNotes
/-! Shares: a bound on what runs that read one word pay -/
namespace PrunedLedger.M
variable {P : Params} {H H' : Hash Nat} {an : Nat} {Y : WForm} {s s' : Share} {ss : List Share}
theorem sum_swap {α β} (f : α → β → Nat) (l : List β) : ∀ m : List α,
    (m.map fun a => (l.map (f a)).sum).sum = (l.map fun b => (m.map (f · b)).sum).sum
  | [] => by simp
  | a :: m => by simp [sum_swap f l m, List.sum_map_add]
theorem sum_one {α} (p : α → Prop) [DecidablePred p] (c : Nat) : ∀ {l : List α}, l.Pairwise (fun a b => ¬ (p a ∧ p b)) →
    (l.map fun a => if p a then c else 0).sum ≤ c
  | [], _ => by simp
  | a :: l, h => by
    rw [List.pairwise_cons] at h; have := sum_one p c h.2
    by_cases q : p a
    · rw [List.map_cons, List.map_congr_left (g := fun _ => 0) fun b m => if_neg fun r => h.1 b m ⟨q, r⟩]; simp [q]
    · simpa [q]
theorem sum_filt {α} (p : α → Prop) [DecidablePred p] (f : α → Nat) (l : List α) :
    ((l.filter (p ·)).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with | nil => rfl | cons a l ih => by_cases q : p a <;> simp [q, ih]
theorem shares {α} {l : List α} {lo g : α → Nat} {p : α → Prop} [DecidablePred p] {f e v}
    (d : l.Pairwise fun a b => lo a ≠ lo b ∧ ¬ (p a ∧ p b)) (t : tot f e ≤ v)
    (h : ∀ a ∈ l, g a ≤ if p a then v - tot f e else atLo f e (lo a)) : (l.map g).sum ≤ v := by
  have a := sum_one p (v - tot f e) (d.imp And.right)
  have b : (l.map fun a => atLo f e (lo a)).sum ≤ tot f e := by
    simp only [atLo, tot, sum_filt]; rw [sum_swap]
    exact List.sum_le_sum fun x _ => sum_one _ _ (d.imp fun h q => h.1 (q.1.symm.trans q.2))
  have c : (l.map g).sum ≤ (l.map fun a => (if p a then v - tot f e else 0) + atLo f e (lo a)).sum :=
    List.sum_le_sum fun a m => (h a m).trans (by split <;> omega)
  rw [List.sum_map_add] at c; omega
theorem args_inj : ∀ {a b : Ents}, (a.flatMap fun e => [e.1, e.2.1, e.2.2]) = (b.flatMap fun e => [e.1, e.2.1, e.2.2]) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [args_inj h.2.2.2, Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)]
theorem opens_eq (hH : Inj H) {w a b} (h : s.opens H w = some a) (g : s'.opens H w = some b) : a = b := by
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨y, g1, rfl⟩ := Option.map_eq_some_iff.1 g
  have h := List.find?_some h1; have g := List.find?_some g1
  exact args_inj (List.cons.inj (hH.eq.1 ((of_decide_eq_true h).trans (of_decide_eq_true g).symm)).2).2
/-- runs u that read one word w, at most one as holder p, pay at most v -/
theorem word_le (hH : Inj H) {g : Share → Nat} {p u : Share → Prop} [DecidablePred p] {f w v}
    (d : ss.Pairwise fun a b => (a.R.lo ≠ b.R.lo ∧ ¬ (p a ∧ p b)) ∧
      (p a → u a → (a.opens H w).isSome) ∧ (p b → u b → (b.opens H w).isSome))
    (h : ∀ s ∈ ss, (¬ u s → g s = 0) ∧ (u s → tot f (s.list H w) ≤ v ∧
      g s ≤ if p s then v - tot f (s.list H w) else atLo f (s.list H w) s.R.lo)) : (ss.map g).sum ≤ v := by
  by_cases c : ∃ s ∈ ss, u s ∧ ∃ e, s.opens H w = some e
  · obtain ⟨s, m, us, e, o⟩ := c
    refine shares (f := f) (e := e) (d.imp And.left) (by simpa [Share.list, o] using ((h s m).2 us).1) fun a ma => ?_
    by_cases ua : u a
    swap; · simp [(h a ma).1 ua]
    have := ((h a ma).2 ua).2
    cases q : a.opens H w with
    | some e' => simpa [Share.list, q, opens_eq hH q o] using this
    | none =>
      have np : ¬ p a := fun pa => by
        by_cases e : a = s; · simp [e, o] at q
        have := List.Pairwise.forall_of_forall_of_flip (R := fun a b => a ≠ b → p a → u a → (a.opens H w).isSome)
          (fun _ _ n => absurd rfl n) (d.imp fun h _ => h.2.1) (d.imp fun h _ => h.2.2) ma m e
        simpa [q] using this pa ua
      simp [Share.list, q, np, atLo, tot] at this; omega
  · refine shares (f := f) (e := []) (d.imp And.left) (Nat.zero_le _) fun a ma => ?_
    by_cases ua : u a
    swap; · simp [(h a ma).1 ua]
    have := ((h a ma).2 ua).2
    rwa [Share.list, Option.eq_none_iff_forall_ne_some.2 fun e o => c ⟨a, ma, ua, e, o⟩] at this
theorem mem_places {o} : o ∈ places Y ↔ o.1.1 < Y.eff.c ∧ (Y.v o.1.1).acts[o.1.2]? = some o.2 ∧ o.2.isSpend = false := by
  simp only [places, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨j, a, x, b, e⟩ => e ▸ ⟨a, b.1, by simpa using b.2⟩, fun ⟨a, b, c⟩ => ⟨_, a, (o.2, o.1.2), ⟨b, by simp [c]⟩, rfl⟩⟩
theorem grid_nodup {α β} {l : List α} {i : α → Nat} (h : (l.map i).Nodup) (f : α → List β) (p : β × Nat → Bool) :
    (l.flatMap fun a => ((f a).zipIdx.filter p).map fun x => (i a, x.2)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => .of_map Prod.snd ?_, (List.pairwise_map.1 h).imp fun n x a b => ?_⟩
  · rw [List.map_map]; exact (List.filter_sublist.map _).nodup (by simp [Function.comp_def, List.nodup_range'])
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; obtain ⟨_, -, e⟩ := List.mem_map.1 b; exact n (Prod.mk.inj e).1.symm
section
variable (hP : P.Ok) (hH : Inj H) (r : RingOnly.Ring P H an Y)
include hH r
theorem under {j} {x : Opening Nat} {bs} (hj : j < Y.eff.c) (e : x.desc H = Y.eff.a j) (b : x.B = H .acts bs) :
    bs = (Y.v j).bArgs P H (j + 1 = Y.eff.c) := by
  rw [← r.desc hj, Opening.desc_inj hH] at e; subst e; exact (hH.eq.1 b).2.symm
omit r in
theorem at_out {c : Cell Nat} {l} {p : Nat} {θ} {N : Note Nat} (h : (c.bArgs P H l)[p]? = some (alpha H false θ ((N.tri H).cm H))) :
    ∃ a, c.acts[p]? = some a ∧ a.isSpend = false ∧ a.θ = θ ∧ a.v = N.v := by
  simp only [Cell.bArgs, bArgs, List.append_assoc] at h
  rw [List.getElem?_append] at h; split at h
  · rw [List.getElem?_map] at h
    obtain ⟨a, q, e⟩ := Option.map_eq_some_iff.1 h
    rw [alpha_inj hH, Tri.cm_inj hH] at e
    exact ⟨a, q, e.1, e.2.1, by have := congrArg Tri.v e.2.2; cases a <;> exact this⟩
  · have := List.mem_of_getElem? h
    cases l <;> simp [alpha, hH.eq, hH.ne] at this
variable (ok : s.Ok P H) (e : s.R.eff = Y.eff)
include ok e
theorem cell {x} (hx : x ∈ s.R.cells.zipIdx s.R.lo) : s.In x.2 ∧ x.2 < Y.eff.c ∧
    x.1.bArgs P H = (Y.v x.2).bArgs P H (x.2 + 1 = Y.eff.c) ∧ Alike H s.R x.1 (Y.v x.2).toCell (x.2 + 1 = Y.eff.c) := by
  have lt : x.2 < Y.eff.c := by have := On.range ok.1 hx; have := ok.1.2.1; rw [e] at this; omega
  have := (ok.1.2.2.2 x hx).2.2
  refine ⟨On.range ok.1 hx, lt, under hH r lt (e ▸ this) rfl, alike (P := P) (vb := if x.2 = 0 then Y.eff.vb else 0) hH ?_⟩
  rw [e, ← r.desc lt, Opening.desc_inj hH] at this; exact this
theorem line {l} (m : l ∈ s.lines) : (∃ a, (l.1, a) ∈ places Y ∧ a.θ = l.2.2 ∧ a.v = l.2.1.v) ∧ (s.In l.1.1 → l ∈ s.own) := by
  rcases List.mem_append.1 m with m | m
  · refine ⟨?_, fun _ => m⟩
    simp only [Share.own, List.mem_flatMap, List.mem_map, List.mem_filter] at m
    obtain ⟨c, hc, a, ⟨ha, sp⟩, rfl⟩ := m
    obtain ⟨-, lt, b, -⟩ := cell hH r ok e hc
    have ha := List.mem_zipIdx_iff_getElem?.1 ha
    obtain ⟨x, h⟩ := at_out hH (θ := a.1.θ) (N := a.1.N) (p := a.2) (by
      rw [← b, DCell.bArgs, bArgs, List.append_assoc,
        List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 ha).1), List.getElem?_map, ha]
      simp at sp; simp [sp])
    exact ⟨x, mem_places.2 ⟨lt, h.1, h.2.1⟩, h.2.2⟩
  · obtain ⟨l, m1, rfl⟩ := List.mem_map.1 m
    obtain ⟨⟨a, b, c, d⟩, f⟩ := ok.2.1 l m1
    rw [e] at a c; rw [under hH r a c d] at f
    obtain ⟨x, h⟩ := at_out hH f
    exact ⟨⟨x, mem_places.2 ⟨a, h.1, h.2.1⟩, h.2.2⟩, fun q => absurd q b⟩
theorem lines_nodup : (s.lines.map (·.1)).Nodup := by
  rw [Share.lines, List.map_append, List.map_map]
  refine List.nodup_append.2 ⟨?_, ok.2.2.1, fun a m b m' q => ?_⟩
  · simp only [Share.own, List.map_flatMap, List.map_map]
    exact grid_nodup (by simp [List.nodup_range']) _ _
  · simp only [Share.own, List.mem_flatMap, List.mem_map] at m m'
    obtain ⟨_, ⟨c, hc, _, -, rfl⟩, rfl⟩ := m; obtain ⟨l, m, rfl⟩ := m'
    exact (ok.2.1 l m).1.2.1 ((Prod.mk.inj q).1 ▸ On.range ok.1 hc)
include hP in
theorem fee_ok : (s.R.lastFee.isSome ↔ s.In (Y.eff.c - 1)) ∧ ∀ f ∈ s.fee, f.κ H = Y.last.κs ∧ f.w = Y.last.w := by
  obtain ⟨c, hc, q⟩ := Run.last_mem ok.1
  obtain ⟨i, lt, -, a⟩ := cell hH r ok e hc
  have c0 := r.1.c_pos hP
  have sm := a.some
  simp only [decide_eq_true_eq, ← q, Share.In] at sm i lt ⊢
  refine ⟨sm.trans (by omega), fun f hf => ?_⟩
  rcases Option.or_eq_some_iff.1 hf with hf | ⟨-, hf⟩
  · have := a.fee f (q ▸ hf)
    rw [WForm.last, ← sm.1 (by simp [hf])]; exact ⟨this.1.symm, this.2.1.symm⟩
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨⟨a, b, c, d⟩, f⟩ := ok.2.2.2.1 g hg
    rw [e] at a c; rw [under hH r a c d] at f
    simp [Cell.bArgs, bArgs, show Y.eff.c - 1 + 1 = Y.eff.c by omega, hH.eq] at f
    exact ⟨f.1.symm, f.2.1.symm⟩
theorem ins_val : ((s.R.acts.filter (·.spend)).map (·.N.v)).sum =
    ((List.range Y.eff.c).map fun j => if s.In j then ((Y.v j).ins.map (·.v)).sum else 0).sum := by
  have d := ok.1
  rw [← sum_filt, filter_range d.1.le (e ▸ d.2.1), show s.R.hi - s.R.lo = s.R.cells.length by have := d.2.2.1; omega]
  simp only [Run.acts, List.filter_flatMap, List.map_flatMap]
  rw [flat_zip (k := s.R.lo) (g := fun j => (Y.v j).ins.map (·.v)) fun x hx => by
    have := congrArg (List.map Note.v) (ins_eq hH _ (cell hH r ok e hx).2.2.2.acts).1
    simpa [Function.comp_def, Full.note, Cell.ins] using this]
  simp [List.flatMap_def, List.sum_flatten, Function.comp_def]
theorem meet (ok' : s'.Ok P H) (e' : s'.R.eff = Y.eff) {j} (a : s.In j) (b : s'.In j) :
    (s.R.lo, s.R.hi) = (s'.R.lo, s'.R.hi) := by
  obtain ⟨x, hx⟩ := zip_mem (l := s.R.cells) a.1 (ok.1.2.2.1 ▸ a.2)
  obtain ⟨x', hx'⟩ := zip_mem (l := s'.R.cells) b.1 (ok'.1.2.2.1 ▸ b.2)
  have g := (cell hH r ok e hx).2.2.2.γ.symm.trans (cell hH r ok' e' hx').2.2.2.γ
  simp [hH.eq] at g; simp [g]
end
theorem shares_pay (hP : P.Ok) (hH : Inj H) (an Y ss) : SharesPay P H an Y ss := by
  unfold SharesPay; intro paid deposit_case r h nd
  have e := fun s m => (Eff.tx_inj hH).1 (h s m).2
  have d : ss.Pairwise fun a b => (a ∈ ss ∧ b ∈ ss) ∧ a.R.lo ≠ b.R.lo ∧ (∀ j, ¬ (a.In j ∧ b.In j)) ∧
      ¬ (a.R.lo = 0 ∧ a.R.hi = a.R.eff.c) ∧ ¬ (b.R.lo = 0 ∧ b.R.hi = b.R.eff.c) := by
    refine (List.pairwise_map.1 nd).imp_of_mem fun {a b} ma mb n => ?_
    have k : ∀ j, ¬ (a.In j ∧ b.In j) := fun j q => n (meet hH r (h a ma).1 (e a ma) (h b mb).1 (e b mb) q.1 q.2)
    have a1 := (h a ma).1.1.1; have a2 := (h a ma).1.1.2.1; have b1 := (h b mb).1.1.1; have b2 := (h b mb).1.1.2.1
    have k1 := k a.R.lo; have k2 := k b.R.lo
    rw [e a ma] at a2 ⊢; rw [e b mb] at b2 ⊢
    simp only [Share.In] at k1 k2
    exact ⟨⟨ma, mb⟩, by omega, k, by omega, by omega⟩
  have ln := fun s m l => line hH r (h s m).1 (e s m) (l := l)
  have fe := fun s m => fee_ok hP hH r (h s m).1 (e s m)
  have c1 : ∀ o ∈ places Y, (ss.map (·.payAt H o.1)).sum ≤ o.2.v := by
    intro o mo
    have t : ∀ s ∈ ss, ∀ l ∈ s.lines, l.1 = o.1 → l.2.2 = o.2.θ ∧ l.2.1.v = o.2.v := fun s m l ml q => by
      obtain ⟨a, b, c⟩ := (ln s m l ml).1
      cases Option.some.inj ((q ▸ (mem_places.1 b).2.1).symm.trans (mem_places.1 mo).2.1)
      exact ⟨c.1.symm, c.2.symm⟩
    have op : ∀ s ∈ ss, ¬ (s.R.lo = 0 ∧ s.R.hi = s.R.eff.c) → s.In o.1.1 → (∃ l ∈ s.lines, l.1 = o.1) →
        (s.opens H o.2.θ).isSome := fun s m n i ⟨l, ml, q⟩ =>
      (t s m l ml q).1 ▸ ((h s m).1.2.2.2.2.1.resolve_left n).1 l ((ln s m l ml).2 (q ▸ i))
    refine word_le (f := (·.1)) hH (d.imp fun q => ⟨⟨q.2.1, q.2.2.1 _⟩, op _ q.1.1 q.2.2.2.1, op _ q.1.2 q.2.2.2.2⟩)
      fun s m => ⟨fun n => ?_, fun ⟨l, ml, q⟩ => ⟨?_, ?_⟩⟩
    · rw [Share.payAt, List.filter_eq_nil_iff.2 fun l ml q => n ⟨l, ml, of_decide_eq_true q⟩]; rfl
    · rw [← (t s m l ml q).1, ← (t s m l ml q).2]; exact (h s m).1.2.2.2.2.2.1 l ml
    · rw [Share.payAt, sum_filt]
      refine le_trans (List.sum_le_sum fun l ml => ?_) (sum_one (·.1 = o.1) _
        ((List.pairwise_map.1 (lines_nodup hH r (h s m).1 (e s m))).imp fun n q => n (q.1.trans q.2.symm)))
      split
      · rw [Share.pay, (t s m l ml ‹_›).1, (t s m l ml ‹_›).2, ‹l.1 = o.1›]
      · rfl
  have c2 : (ss.map (·.part H)).sum ≤ Y.eff.vb.natAbs := by
    obtain ⟨w, hw⟩ : ∃ w, ∀ s ∈ ss, ∀ f ∈ s.fee, f.rcm = w := by
      by_cases c : ∃ s ∈ ss, ∃ f, f ∈ s.fee
      · obtain ⟨s, m, f, q⟩ := c
        exact ⟨f.rcm, fun s' m' f' q' => (List.cons.inj (hH.eq.1 (((fe s' m').2 f' q').1.trans ((fe s m).2 f q).1.symm)).2).1⟩
      · exact ⟨0, fun s m f q => absurd ⟨s, m, f, q⟩ c⟩
    have op : ∀ s ∈ ss, ¬ (s.R.lo = 0 ∧ s.R.hi = s.R.eff.c) → s.R.lastFee.isSome → s.fee.isSome → (s.opens H w).isSome :=
      fun s m n i _ => by
        obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 i
        exact hw s m f (by simp [Share.fee, q]) ▸ ((h s m).1.2.2.2.2.1.resolve_left n).2 f q
    refine word_le (f := (·.2)) hH (d.imp fun q => ⟨⟨q.2.1, fun k => q.2.2.1 _ ⟨(fe _ q.1.1).1.1 k.1, (fe _ q.1.2).1.1 k.2⟩⟩,
      op _ q.1.1 q.2.2.2.1, op _ q.1.2 q.2.2.2.2⟩) fun s m => ⟨fun n => ?_, fun q => ?_⟩
    · have n := Option.not_isSome_iff_eq_none.1 n
      have := (Option.or_eq_none_iff.1 n).1
      simp [Share.part, Share.feeList, n, this, atLo, tot]
    · obtain ⟨f, q⟩ := Option.isSome_iff_exists.1 q
      have : s.feeList H = s.list H w := by simp [Share.feeList, q, hw s m f q]
      rw [← this, ← e s m]; exact ⟨(h s m).1.2.2.2.2.2.2.1.2, le_rfl⟩
  have pd : paid = Y.eff.vb.sign * ((ss.map (·.part H)).sum : Nat) := by
    simp only [paid]; clear_value paid; clear * - e
    induction ss with
    | nil => simp
    | cons s ss ih => simp only [List.map_cons, List.sum_cons, ih fun s m => e s (.tail _ m)]; simp [Share.payVb, e s (.head _), Int.mul_add]
  have sg : (Y.eff.vb < 0 ∧ Y.eff.vb.sign = -1) ∨ (Y.eff.vb = 0 ∧ Y.eff.vb.sign = 0) ∨ (0 < Y.eff.vb ∧ Y.eff.vb.sign = 1) :=
    (lt_trichotomy Y.eff.vb 0).imp (fun q => ⟨q, Int.sign_eq_neg_one_of_neg q⟩)
      (.imp (fun q => ⟨q, by rw [q]; rfl⟩) fun q => ⟨q, Int.sign_eq_one_of_pos q⟩)
  have c3 : min 0 Y.eff.vb ≤ paid ∧ paid ≤ max 0 Y.eff.vb := by
    rcases sg with q | q | q <;> rw [q.2] at pd <;> omega
  refine ⟨c1, c3, ?_, fun ⟨s, m, q⟩ => ?_⟩
  swap
  · have := le_sum' (List.mem_map_of_mem (f := (·.part H)) m)
    rw [Share.payVb, e s m] at q
    simp only [deposit_case]
    rcases sg with g | g | g <;> rw [g.2] at pd q <;> split <;> omega
  let out := fun j => ∀ s ∈ ss, ¬ s.In j
  let dis := fun o : (Nat × Nat) × Act Nat => ∀ s ∈ ss, o.1 ∉ s.lines.map (·.1)
  have fl : ∀ l : List Nat, ((l.flatMap fun j => (Y.v j).ins).map (·.v)).sum = (l.map fun j => ((Y.v j).ins.map (·.v)).sum).sum :=
    fun l => by simp [List.flatMap_def, List.sum_flatten, Function.comp_def]
  have i1 : (Y.ins.map (·.v)).sum ≤ (ss.map fun s => ((s.R.acts.filter (·.spend)).map (·.N.v)).sum).sum +
      ((((List.range Y.eff.c).filter (out ·)).flatMap fun j => (Y.v j).ins).map (·.v)).sum := by
    rw [List.map_congr_left fun s m => ins_val hH r (h s m).1 (e s m), sum_swap, WForm.ins, fl, fl, sum_filt,
      ← List.sum_map_add]
    refine List.sum_le_sum fun j _ => ?_
    split; · omega
    rename_i n; simp only [out, not_forall, not_not] at n
    obtain ⟨s, m, n⟩ := n
    exact le_sum' (List.mem_map.2 ⟨s, m, if_pos n⟩)
  have i2 : (ss.map fun s => (s.lines.map (s.pay H)).sum).sum + (((places Y).filter (dis ·)).map (·.2.v)).sum ≤
      ((places Y).map (·.2.v)).sum := by
    have : (ss.map fun s => (s.lines.map (s.pay H)).sum).sum ≤ (ss.map fun s => ((places Y).map (s.payAt H ·.1)).sum).sum :=
      List.sum_le_sum fun s m => by
        simp only [Share.payAt, sum_filt]; rw [sum_swap]
        exact List.sum_le_sum fun l ml => let ⟨a, b, _⟩ := (ln s m l ml).1; le_sum' (List.mem_map.2 ⟨_, b, if_pos rfl⟩)
    refine (Nat.add_le_add_right this _).trans ?_
    rw [sum_swap, sum_filt, ← List.sum_map_add]
    refine List.sum_le_sum fun o mo => ?_
    split
    swap; · exact c1 o mo
    rw [List.map_congr_left (g := fun _ => 0) fun s m => by
      rw [Share.payAt, List.filter_eq_nil_iff.2 fun l ml q => ‹dis o› s m (List.mem_map.2 ⟨l, ml, of_decide_eq_true q⟩)]; rfl]
    simp
  have i3 : ((places Y).map (·.2.v)).sum = ((Y.outs H).map (·.v)).sum := by
    simp only [places, WForm.outs, Cell.outs, List.map_flatMap, List.map_map]
    congr 2; funext j
    have := List.filter_map (f := Prod.fst) (p := fun a : Act Nat => !a.isSpend) (l := (Y.v j).acts.zipIdx)
    rw [List.zipIdx_map_fst] at this
    rw [this, List.map_map]; exact List.map_congr_left fun a _ => by obtain ⟨a, _⟩ := a; cases a <;> rfl
  have i4 : (ss.map fun s => (s.R.lastFee.map (·.w)).getD 0).sum + (if ∃ s ∈ ss, s.R.lastFee.isSome then 0 else Y.last.w) ≤
      Y.last.w := by
    rw [List.map_congr_left (g := fun s => if s.R.lastFee.isSome then Y.last.w else 0) fun s m => by
      cases q : s.R.lastFee with
      | none => rfl
      | some f => exact ((fe s m).2 f (by simp [Share.fee, q])).2]
    split
    · exact sum_one _ _ (d.imp fun q k => q.2.2.1 _ ⟨(fe _ q.1.1).1.1 k.1, (fe _ q.1.2).1.1 k.2⟩)
    · rename_i n; rw [List.map_congr_left (g := fun _ => 0) fun s m => if_neg fun q => n ⟨s, m, q⟩]; simp
  have i5 : (((ss.map fun s => ((s.R.acts.filter (·.spend)).map (·.N.v)).sum).sum : Nat) : Int) =
      ((ss.map fun s => (s.lines.map (s.pay H)).sum).sum : Nat) + ((ss.map fun s => (s.R.lastFee.map (·.w)).getD 0).sum : Nat) + paid := by
    have := fun s m => (h s m).1.2.2.2.2.2.2.2
    simp only [paid]; clear_value paid; clear * - this
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      have a := this s (.head _); have b := ih fun s m => this s (.tail _ m)
      simp only [val, List.map_cons, List.sum_cons] at a b ⊢; omega
  have b := r.bal hP hH
  simp only [Bal, val, deposit_case, out, dis] at *
  generalize (if ∃ s ∈ ss, s.R.lastFee.isSome then 0 else Y.last.w) = u at *
  split <;> omega
theorem loc_shares_pay (g : Agree H H' (Y.callsV P H ++ ss.flatMap (·.calls P H))) (c : SharesPay P H' an Y ss) : SharesPay P H an Y ss := by
  simp only [Share.calls, ag_append, ag_flat, ag_map, ag_cons, List.cons_append, Option.mem_toList] at g
  have o : ∀ s ∈ ss, s.opens H' = s.opens H := fun s m => funext fun w => by
    have := (g.2 s m).1.1.2
    simp only [Share.opens]; congr 1
    generalize s.op = l at this
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.find?_cons, show H' .shr _ = H .shr _ from this a (.head _), ih fun b m => this b (.tail _ m)]
  have li : ∀ s ∈ ss, s.list H' = s.list H := fun s m => funext fun w => by rw [Share.list, o s m, Share.list]
  have pa : ∀ s ∈ ss, s.pay H' = s.pay H := fun s m => funext fun w => by rw [Share.pay, li s m, Share.pay]
  have fl : ∀ s ∈ ss, s.feeList H' = s.feeList H := fun s m => by rw [Share.feeList, li s m, Share.feeList]
  have pv : ∀ s ∈ ss, s.payVb H' = s.payVb H := fun s m => by rw [Share.payVb, Share.part, fl s m]; rfl
  intro r h nd
  have := c ((RingOnly.ring_loc g.1 _).2 r) (fun s m => ?_) nd
  · rw [List.map_congr_left pv] at this
    refine ⟨fun x m => ?_, this.2.1, this.2.2.1, fun ⟨s, m, q⟩ => this.2.2.2 ⟨s, m, (pv s m).trans q⟩⟩
    rw [← List.map_congr_left (f := (·.payAt H' x.1)) fun s m => by rw [Share.payAt, pa s m, Share.payAt]]
    exact this.1 x m
  obtain ⟨⟨⟨ru, -⟩, fo⟩, ff⟩ := g.2 s m
  have ru := Run.loc ru
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, t⟩ := h s m
  refine ⟨⟨⟨a1.1, a1.2.1, a1.2.2.1, fun x hx => ?_⟩, fun l ml => ?_, a3, fun f mf => ?_, ?_⟩,
    by rw [ru.tx, (WForm.locV g.1).tx, t]⟩
  · rw [(ru.op _ (zip_fst hx)).1, (ru.op _ (zip_fst hx)).2.2]; exact a1.2.2.2 x hx
  · obtain ⟨b1, b2, b3, b4⟩ := fo l ml
    have n := Note.loc b4
    rw [Share.Under, (Opening.loc b3).2, b1, n.1, n.2, show alpha H' false _ _ = alpha H false _ _ from b2]; exact a2 l ml
  · obtain ⟨b1, b2, b3, b4⟩ := ff f mf
    rw [Share.Under, (Opening.loc b4).2, b1, show FeeNote.κ H' _ = FeeNote.κ H _ from b2, b3]; exact a4 f mf
  · rw [o s m, li s m, pa s m, fl s m, pv s m]; exact a5
end PrunedLedger.M
