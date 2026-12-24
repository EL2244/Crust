import Ledger.CreditedCoverage
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
/-! The finder, transfer to an injective H', and locality of trees, notes and statements -/
namespace PrunedLedger
variable {P : Params} {H H' : Hash Nat} {S : Scheme Nat}

theorem finder_none {D} : finder H D = none ↔ Clean H D := by
  simp only [finder, List.find?_eq_none, List.mem_flatMap, List.mem_map, Clean, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun c hc c' hc' e => ?_, fun c hc e => h (c, c) ⟨c, hc, c, hc, rfl⟩ (.inr e)⟩
    by_contra n; exact h (c, c') ⟨c, hc, c', hc', rfl⟩ (.inl ⟨n, e⟩)
  · rintro ⟨h1, h2⟩ _ ⟨c, hc, c', hc', rfl⟩ (⟨n, e⟩ | e)
    · exact n (h1 c hc c' hc' e)
    · exact h2 c hc e
theorem finder_some {D b} (h : finder H D = some b) : Break H b ∧ b.1 ∈ D ∧ b.2 ∈ D := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_flatMap, List.mem_map] at this
  obtain ⟨c, hc, c', hc', rfl⟩ := this
  exact ⟨by simpa using List.find?_some h, hc, hc'⟩
theorem upTo_iff {D} {C : Prop} : UpTo H D C ↔ (Clean H D → C) := by
  rw [← finder_none, UpTo]
  cases h : finder H D with
  | none => simp
  | some b => simp [(finder_some h).1]
theorem Clean.mono {D D'} (h : Clean H D') (s : D ⊆ D') : Clean H D :=
  ⟨fun c hc c' hc' => h.1 c (s hc) c' (s hc'), fun c hc => h.2 c (s hc)⟩
theorem UpTo.mono {D D'} {C : Prop} (h : UpTo H D C) (s : D ⊆ D') : UpTo H D' C :=
  upTo_iff.2 fun c => upTo_iff.1 h (c.mono s)

instance : Countable Tag := ⟨Tag.ctorIdx, fun a b h => by
  rw [← Tag.ofNat_ctorIdx a, h, Tag.ofNat_ctorIdx]⟩
theorem le_sum' : ∀ {l : List Nat} {x}, x ∈ l → x ≤ l.sum
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum' h; simp; omega
theorem transfer {D} (h : Clean H D) : ∃ H', Inj H' ∧ Agree H H' D := by
  obtain ⟨enc, he⟩ := Countable.exists_injective_nat Call
  let m := (D.map (·.val H)).sum
  have hm : ∀ c ∈ D, H c.1 c.2 ≤ m := fun c hc =>
    le_sum' (List.mem_map.2 ⟨c, hc, rfl⟩)
  refine ⟨fun t a => if (t, a) ∈ D then H t a else m + 1 + enc (t, a), ⟨?_, ?_⟩, fun c hc => by simp [hc]⟩
  · intro t t' a a'
    refine ⟨fun e => ?_, fun e => by rw [e.1, e.2]⟩
    rw [← Prod.mk.injEq]
    by_cases h1 : (t, a) ∈ D <;> by_cases h2 : (t', a') ∈ D <;> simp only [h1, h2, if_true, if_false] at e
    · exact h.1 _ h1 _ h2 e
    · have := hm _ h1; simp only at this; omega
    · have := hm _ h2; simp only at this; omega
    · exact he (by omega)
  · intro t a; split
    · exact h.2 _ ‹_›
    · omega
theorem lift {D} {C : Hash Nat → Prop} (inj : ∀ H', Inj H' → C H')
    (loc : ∀ H', Agree H H' D → Inj H' → C H' → C H) (h : Clean H D) : C H :=
  let ⟨H', a, b⟩ := transfer h; loc H' b a (inj H' a)

@[simp] theorem ag_nil : Agree H H' [] := by simp [Agree]
@[simp] theorem ag_cons {t a D} : Agree H H' ((t, a) :: D) ↔ H' t a = H t a ∧ Agree H H' D := by simp [Agree]
@[simp] theorem ag_append {D D'} : Agree H H' (D ++ D') ↔ Agree H H' D ∧ Agree H H' D' := by
  simp [Agree, or_imp, forall_and]
@[simp] theorem ag_flat {α} {l : List α} {f} : Agree H H' (l.flatMap f) ↔ ∀ x ∈ l, Agree H H' (f x) := by
  simp only [Agree, List.mem_flatMap]
  exact ⟨fun h x hx c hc => h c ⟨x, hx, hc⟩, fun h c ⟨x, hx, hc⟩ => h x hx c hc⟩
@[simp] theorem ag_map {α} {l : List α} {t} {f : α → List Nat} :
    Agree H H' (l.map fun x => (t, f x)) ↔ ∀ x ∈ l, H' t (f x) = H t (f x) := by
  simp only [Agree, List.mem_map]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

theorem tree_loc {t} : ∀ {d l}, Agree H H' (treeCalls H t d l) → tree (H' t) d l = tree (H t) d l
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | d + 1, x :: l, h => by
    simp only [treeCalls, ag_cons, ag_append] at h
    simp only [tree, tree_loc h.2.1, tree_loc h.2.2, h.1]
theorem tree_halves {t d l} (h : Agree H H' (treeCalls H t (d + 1) l)) :
    Agree H H' (treeCalls H t d (l.take (2 ^ d))) ∧ Agree H H' (treeCalls H t d (l.drop (2 ^ d))) := by
  cases l with
  | nil => cases d <;> simp [treeCalls]
  | cons x l => simp only [treeCalls, ag_cons, ag_append] at h; exact h.2
theorem sibs_loc {t} : ∀ {d l} i, Agree H H' (treeCalls H t d l) → sibs (H' t) d l i = sibs (H t) d l i
  | 0, _, _, _ => rfl
  | d + 1, l, i, h => by
    have := tree_halves h
    simp only [sibs, sibs_loc _ this.1, sibs_loc _ this.2, tree_loc this.1, tree_loc this.2]
theorem roots_loc {t ls} (h : Agree H H' (forestCalls P H t ls)) :
    ls.map (tree (H' t) P.d) = ls.map (tree (H t) P.d) := by
  simp only [forestCalls, ag_append, ag_flat] at h
  exact List.map_congr_left fun l hl => tree_loc (h.1 l hl)
theorem forest_loc {t ls} (h : Agree H H' (forestCalls P H t ls)) : forest P (H' t) ls = forest P (H t) ls := by
  rw [forest, roots_loc h]; exact tree_loc (ag_append.1 h).2
theorem pathTo_loc {t ls} (i x) (h : Agree H H' (forestCalls P H t ls)) :
    pathTo P (H' t) ls i x = pathTo P (H t) ls i x := by
  rw [pathTo, roots_loc h, sibs_loc _ (ag_append.1 h).2, sibs_loc, pathTo]
  by_cases hi : i < ls.length
  · exact ag_flat.1 (ag_append.1 h).1 _ (by simp [List.getD, hi])
  · have : ls.getD i [] = [] := by simp [List.getD, Nat.le_of_not_lt hi]
    rw [this]; cases P.d <;> simp [treeCalls]
theorem climb_loc {t} : ∀ {π x}, Agree H H' (climbCalls H t x π) → climb (H' t) x π = climb (H t) x π
  | [], _, _ => rfl
  | s :: π, x, h => by
    simp only [climbCalls, ag_cons] at h
    have := climb_loc h.2
    simp only [climb, List.foldl_cons, h.1] at this ⊢; exact this

structure AnL (P : Params) (H H' : Hash Nat) (ch : Chain) : Prop where
  files : files P H' ch (ep P ch.length) = files P H ch (ep P ch.length)
  rt : rt P H' ch = rt P H ch
  hist : hist P H' ch = hist P H ch
  an : anchor P H' ch = anchor P H ch
  p1 : ∀ i x, pathTo P (H' .nd) (ch.map leaves) i x = pathTo P (H .nd) (ch.map leaves) i x
  rd : ∀ q, ∀ f < ep P ch.length, readOf P H' ch q f = readOf P H ch q f
theorem anchor_loc {ch} (h : Agree H H' (anchorCalls P H ch)) : AnL P H H' ch := by
  simp only [anchorCalls, List.cons_append, ag_cons, ag_append, ag_flat, ag_map, List.mem_range] at h
  obtain ⟨a, ⟨b, c⟩, d⟩ := h
  have f : files P H' ch (ep P ch.length) = files P H ch (ep P ch.length) :=
    List.map_congr_left fun f hf => List.map_congr_left (d f (List.mem_range.1 hf))
  have r : rt P H' ch = rt P H ch := forest_loc b
  have s : hist P H' ch = hist P H ch := by rw [hist, f]; exact forest_loc c
  refine ⟨f, r, s, by rw [anchor, r, s, a, anchor], fun i x => pathTo_loc i x b, fun q e he => ?_⟩
  unfold readOf; split; · rfl
  cases hg : (gaps (F P ch e)).find? _ with
  | none => rfl
  | some g => simp only [Option.map_some, f, d e he g (List.mem_of_find?_eq_some hg), pathTo_loc _ _ c]

theorem Tri.loc {t : Tri Nat} (h : Agree H H' t.calls) : t.cm H' = t.cm H := (ag_cons.1 h).1
theorem Note.loc {N : Note Nat} (h : Agree H H' (N.calls H)) :
    N.tri H' = N.tri H ∧ (N.tri H).cm H' = (N.tri H).cm H :=
  ⟨by simp [Note.tri, (ag_cons.1 h).1], Tri.loc (ag_cons.1 h).2⟩
structure FullL (H H' : Hash Nat) (N : Full Nat) (fs : List Nat) : Prop where
  pk : N.pk H' = N.pk H
  note : N.note H' = N.note H
  tri : N.tri H' = N.tri H
  tcm : (N.tri H).cm H' = (N.tri H).cm H
  cm : N.cm H' = N.cm H
  mk' : N.mk' H' = N.mk' H
  nf : ∀ f ∈ fs, N.nf H' f = N.nf H f
theorem Full.loc {N : Full Nat} {fs} (h : Agree H H' (N.calls H fs)) : FullL H H' N fs := by
  simp only [Full.calls, List.cons_append, ag_cons, ag_append, ag_map] at h
  obtain ⟨a, b, c, d, e⟩ := h
  have p : N.pk H' = N.pk H := by rw [Full.pk, a, b, Full.pk]
  have n : N.note H' = N.note H := by rw [Full.note, p, Full.note]
  have t : N.tri H' = N.tri H := by rw [Full.tri, n, (Note.loc d).1, Full.tri]
  exact ⟨p, n, t, (Note.loc d).2, by rw [Full.cm, t]; exact (Note.loc d).2, c,
    fun f hf => by rw [Full.nf, show N.mk' H' = N.mk' H from c]; exact e f hf⟩
theorem Opening.loc {x : Opening Nat} (h : Agree H H' (x.calls H)) :
    x.rest H' = x.rest H ∧ x.desc H' = x.desc H := by
  simp only [Opening.calls, ag_cons] at h
  have : x.rest H' = x.rest H := h.1
  exact ⟨this, by rw [Opening.desc, this]; exact h.2.1⟩
theorem Act.loc {a : Act Nat} {ρ e} (h : Agree H H' (a.calls H ρ [e, e + 1])) :
    a.tri H' ρ = a.tri H ρ ∧ (a.tri H ρ).cm H' = (a.tri H ρ).cm H ∧
    alpha H' a.isSpend a.θ ((a.tri H ρ).cm H) = alpha H a.isSpend a.θ ((a.tri H ρ).cm H) ∧
    a.pair H' ρ e = a.pair H ρ e := by
  cases a with
  | spend N θ =>
    have h := ag_cons.1 h; have l := Full.loc h.2
    exact ⟨l.tri, l.tcm, h.1, by simp [Act.pair, l.nf]⟩
  | out ak v θ κ s =>
    simp only [Act.calls, ag_cons] at h
    have c := Tri.loc h.2.2
    exact ⟨by simp [Act.tri, h.1], c, h.2.1, by simp [Act.pair, Act.tri, h.1, c]⟩
theorem rk_loc {γ avk β} (h : Agree H H' (rkCalls H γ avk β)) :
    (∀ b ∈ β, H' .ak [avk, b] = H .ak [avk, b]) ∧ H' .rk (rkArgs H' γ avk β) = H .rk (rkArgs H γ avk β) := by
  simp only [rkCalls, ag_cons, ag_map] at h
  exact ⟨h.2, by rw [← h.1, rkArgs, List.map_congr_left h.2, rkArgs]⟩
theorem mem_ins' {c : Cell Nat} {N} (h : N ∈ c.ins) : ∃ θ, .spend N θ ∈ c.acts := by
  simp only [Cell.ins, List.mem_filterMap] at h
  obtain ⟨a, ha, e⟩ := h; cases a <;> simp at e; exact ⟨_, e ▸ ha⟩

structure WitL (P : Params) (H H' : Hash Nat) (x : Inst) (w : Wit) : Prop where
  act : ∀ a ∈ w.acts, a.tri H' w.ρ = a.tri H w.ρ ∧ (a.tri H w.ρ).cm H' = (a.tri H w.ρ).cm H ∧
    a.pair H' w.ρ x.e = a.pair H w.ρ x.e
  ins : ∀ N ∈ w.ins, FullL H H' N [x.e, x.e + 1]
  outs : w.outs H' = w.outs H
  ocm : ∀ t ∈ w.outs H, t.cm H' = t.cm H
  rho : w.clear → H' .rho [w.τ, w.g] = H .rho [w.τ, w.g]
  chg : ∀ l ∈ x.last, Tri.cm H' ⟨w.κs, x.A, w.w - l.1⟩ = Tri.cm H ⟨w.κs, x.A, w.w - l.1⟩
  nf : ∀ s ∈ w.spends, ∀ r ∈ s.2.reads, s.1.nf H' (index P r.π) = s.1.nf H (index P r.π)
  vw : Vw P H' x w ↔ Vw P H x w
  v4 : H' .pub [x.id] = H .pub [x.id] → (V4 H' x w ↔ V4 H x w)
theorem WitL.v {x w} (l : WitL P H H' x w) (h : H' .pub [x.id] = H .pub [x.id]) : V P H' x w ↔ V P H x w :=
  ⟨fun ⟨a, b, c, d, e⟩ => let ⟨a, b, c, e⟩ := l.vw.1 ⟨a, b, c, e⟩; ⟨a, b, c, (l.v4 h).1 d, e⟩,
   fun ⟨a, b, c, d, e⟩ => let ⟨a, b, c, e⟩ := l.vw.2 ⟨a, b, c, e⟩; ⟨a, b, c, (l.v4 h).2 d, e⟩⟩
theorem Wit.loc {x : Inst} {w : Wit} (h : Agree H H' (w.calls P H x)) : WitL P H H' x w := by
  simp only [Wit.calls, List.cons_append, ag_cons, ag_append, ag_flat, List.nil_append] at h
  obtain ⟨an, rk, ac, ⟨⟨⟨⟨pr, op⟩, rh⟩, la⟩, as⟩, sp⟩ := h
  have ins : ∀ N ∈ w.ins, FullL H H' N [x.e, x.e + 1] := fun N hN =>
    let ⟨θ, h⟩ := mem_ins' hN; Full.loc (ag_cons.1 (as _ h)).2
  have rho : w.clear → H' .rho [w.τ, w.g] = H .rho [w.τ, w.g] := fun c => by simpa [c] using rh
  have la' : ∀ l ∈ x.last, H' .fee [w.κs, w.w, w.cap] = H .fee [w.κs, w.w, w.cap] ∧
      Tri.cm H' ⟨w.κs, x.A, w.w - l.1⟩ = Tri.cm H ⟨w.κs, x.A, w.w - l.1⟩ := fun l hl => by
    rw [Option.mem_def.1 hl] at la; exact ⟨(ag_cons.1 la).1, Tri.loc (ag_cons.1 la).2⟩
  have sp' : ∀ s ∈ w.spends, climb (H' .nd) (s.1.cm H') s.2.π = climb (H .nd) (s.1.cm H) s.2.π ∧
      ∀ r ∈ s.2.reads, s.1.nf H' (index P r.π) = s.1.nf H (index P r.π) ∧
        climb (H' .hn) (H' .gap [r.lo, r.hi]) r.π = climb (H .hn) (H .gap [r.lo, r.hi]) r.π := fun s hs => by
    have i := ins s.1 (List.of_mem_zip hs).1
    have := sp s hs
    simp only [Evid.calls, ag_append, ag_flat, ag_cons] at this
    refine ⟨by rw [i.cm]; exact climb_loc this.1, fun r hr => ⟨?_, ?_⟩⟩
    · rw [Full.nf, i.mk']; exact (this.2 r hr).1
    · rw [(this.2 r hr).2.1]; exact climb_loc (this.2 r hr).2.2
  have ba : w.bArgs P H' x.last.isSome = w.bArgs P H x.last.isSome := by
    unfold Cell.bArgs; congr 1
    · exact List.map_congr_left fun a ha => by
        have := Act.loc (as a ha); rw [this.1, this.2.1, this.2.2.1]
    · cases hl : x.last with
      | none => rfl
      | some l => exact (la' l hl).1
  have op' : w.opening P H' (x.first.getD 0) x.last.isSome = w.opening P H (x.first.getD 0) x.last.isSome := by
    unfold Cell.opening Cell.rk; rw [ba, ac, rk]
  refine ⟨fun a ha => let l := Act.loc (as a ha); ⟨l.1, l.2.1, l.2.2.2⟩, ins,
    List.map_congr_left fun a ha => (Act.loc (as a (List.mem_filter.1 ha).1)).1, ?_, rho,
    fun l hl => (la' l hl).2, fun s hs r hr => ((sp' s hs).2 r hr).1, ?_, fun pb => ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact (Act.loc (as a (List.mem_filter.1 ha).1)).2.1
  rotate_left
  · refine and_congr_right' (and_congr_right' (and_congr_right' (imp_congr_right fun c => ?_)))
    rw [rho c, pb]
    exact and_congr_right' (or_congr_left (exists_congr fun N => and_congr_right fun hN => by rw [(ins N hN).cm]))
  unfold Vw
  refine and_congr (by rw [V1, an]) (and_congr (by rw [V2, (Opening.loc pr).2]) (and_congr
    (by rw [V3, op', (Opening.loc op).2]) (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))
  · exact and_congr_right' (and_congr_right' (forall₂_congr fun l hl => by rw [(la' l hl).2]))
  · rw [V6, List.map_congr_left fun a ha => (Act.loc (as a ha)).2.2.2]
  · exact and_congr_right' (forall₂_congr fun s hs => by rw [Climbs, (sp' s hs).1])
  · refine and_congr_left' (forall₂_congr fun s hs => forall₃_congr fun f _ _ => exists_congr fun r =>
      and_congr_right fun hr => and_congr_right fun e => ?_)
    rw [← e, ((sp' s hs).2 r hr).1, Climbs, ((sp' s hs).2 r hr).2]
theorem SWit.loc {s : SWit Nat} {tx} (h : Agree H H' (s.calls H tx)) :
    msg H' tx s.lo s.hi = msg H tx s.lo s.hi ∧ ∀ A j, Sj P H' S A j tx s ↔ Sj P H S A j tx s := by
  simp only [SWit.calls, ag_append, ag_cons] at h
  have m : msg H' tx s.lo s.hi = msg H tx s.lo s.hi := h.2.2.1
  exact ⟨m, fun A j => by rw [Sj, m, (rk_loc h.1).2, h.2.1]⟩
end PrunedLedger
