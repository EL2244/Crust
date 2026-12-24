import PrunedLedger.MemoScan
import Ledger.WeakerPremiseClaims
import PrunedLedger.SupplyLocality
/-! Memos, for any H, from the truth of the display -/
namespace PrunedLedger.M
variable {P : Params} {H : Hash Nat} {Q : Kem} {a b : Acct} {r : Row} {R : Run Nat} {ps : List Pay} {Y : WForm} {an : Nat}
@[simp] theorem xx (a b : Nat) : a ^^^ b ^^^ b = a := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem place (hP : P.Ok) (g : RingOnly.Ring P H an Y) (t : Truth H R Y) (d : R.D1 P H) (lo : R.lo = 0) (hi : R.hi = Y.eff.c)
    {o} (m : o ∈ outsOf R) : Y.pairs[o.2]? = some (cmOf H o.1, o.1.ψ) := by
  obtain ⟨⟨c, i⟩, m1, rfl⟩ := List.mem_map.1 m
  clear m; obtain ⟨m, s⟩ := List.mem_filter.1 m1
  have e : R.acts.map (fun a => (a.spend, a.N.tri H)) = Y.racts.map fun x => (x.1.isSpend, x.1.tri H x.2) := by
    simp only [Run.acts, WForm.racts, List.map_flatMap, List.map_map]
    rw [flat_zip (k := R.lo) (g := fun j => (Y.v j).acts.map fun a => (a.isSpend, a.tri H (Y.v j).ρ)) fun x hx => (t.2 x hx).1, lo, show R.cells.length = Y.eff.c by have := d.2.2.1; omega,
      List.range_eq_range']; rfl
  have e := congrArg (·[i]?) e
  rw [g.pairs' hP]
  simp only [List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 m, Option.map_some] at e ⊢
  obtain ⟨⟨x, ρ⟩, hb, e⟩ := Option.map_eq_some_iff.1 e.symm
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rw [hb, cmOf, show c.N.ψ = (c.N.tri H).ψ from rfl, ← e2]
  cases x with
  | spend => rw [← e1] at s; cases s
  | out => rfl
theorem finish_entry {y : Pay} {par N pl} {Y : Form} (e : y.note H par N.ψ = N) (p : Y.pairs[pl]? = some (cmOf H N, N.ψ))
    (k : y.pk = b.pk H y.k) : finish H b par Y (y.entry H Q a par (cmOf H N) pl) y.k (y.hr H)
      (G H 14 [(y.enc H Q a par (cmOf H N) pl).2, G H 6 [y.ke], G H 13 [(y.enc H Q a par (cmOf H N) pl).1]])
      (cmOf H N, N.ψ) = some (y.k, N) := by
  simp only [Pay.note, Pay.fp] at e
  simp [finish, Pay.entry, p, e, ← k]
theorem first_note {x N y} (h : y ∈ first H x ps N) : y.note H (parOf x) N.ψ = N := by
  simpa using List.find?_some h
section
variable (hP : P.Ok) (g : RingOnly.Ring P H an Y) (t : Truth H R Y) (ob : Obeys P H R Y) (d : R.D1 P H) (lo : R.lo = 0)
  (hi : R.hi = Y.eff.c) (d5 : D5 H Q a r R ps) {vs : List Nat} (v : parOf R.eff ∈ vs)
include hP g t ob d lo hi d5 v
theorem own_listed : ((change H a Y.toForm).tri H = Y.change ∧ ∃ k, (k, change H a Y.toForm) ∈ scan H Q a Y.toForm vs) ∧
    ∀ o ∈ outsOf R, Void o.1 ∨ (displayed H a R.eff ps o.1).isSome ∨ ∃ k, (k, o.1) ∈ scan H Q a Y.toForm vs := by
  obtain ⟨-, -, ⟨f, hf, f1, f2, f3⟩, h, -⟩ := d5
  rw [t.1] at v f1 f2 f3 h
  simp only [scan, if_pos v, t.1]
  constructor
  · obtain ⟨c, hc, hf⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨e1, e2, -⟩ := (ob.1 c (List.mem_of_getLast? hc)).1 f hf
    have : (change H a Y.toForm).tri H = Y.change := by rw [e1, FeeNote.κ, f1, f2, f3]; rfl
    exact ⟨this, _, List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2
      ⟨.head _, by simp [cmOf, this, e2]⟩, rfl⟩)⟩
  intro o m
  have p := place hP g t d lo hi m
  by_cases c : o.1 = rest H a Y.eff o.1.ψ
  · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨(_, o.1), List.mem_filter.2
      ⟨.tail _ (List.mem_map.2 ⟨_, List.mem_of_getElem? p, by rw [← c]⟩), by simp⟩, rfl⟩)⟩)
  by_cases c' : Void o.1; · exact .inl c'
  obtain ⟨y, hy, e, -, -, i, k⟩ := ((h o m).resolve_left c).resolve_left c'
  cases w : y.own
  · exact .inr (.inl (by rw [displayed, if_neg (not_or.2 ⟨c, c'⟩), hy]; simp [w]))
  refine .inr (.inr ⟨y.k, List.mem_append_left _ (List.mem_flatMap.2 ⟨_, e, List.mem_append_right _ ?_⟩)⟩)
  rw [Option.mem_toList, ← finish_entry (Q := Q) (a := a) (first_note hy) p (k w)]
  simp [scanOut, Pay.entry, p, i, w]
omit ob in
theorem paid_listed {o y k par} (m : o ∈ outsOf R) (s : displayed H a R.eff ps o.1 = some y)
    (c : Clean H (y.fpCalls H (parOf R.eff) ++ (b.str H Q par k).fpCalls H par))
    (e : y.fp H (parOf R.eff) = (b.str H Q par k).fp H par)
    (ok : let c := y.enc H Q a par (cmOf H o.1) o.2; y.ke = (b.pair H Q par (b.pick H par k)).1 → Q.dec (b.pair H Q par (b.pick H par k)).2 c.1 = some c.2) :
    (k, o.1) ∈ scan H Q b Y.toForm vs := by
  have e1 := c.1 _ (by simp [Pay.fpCalls]) _ (by simp [Pay.fpCalls]) (show Call.val H (.memo, _) = Call.val H (.memo, _) from e)
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e1
  obtain ⟨rfl, rfl, e3, e4⟩ := e1
  have e5 := c.1 _ (by simp [Pay.fpCalls]) _ (by simp [Pay.fpCalls]) (show Call.val H (.memo, _) = Call.val H (.memo, _) from e4)
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at e5
  unfold displayed at s; split at s; · cases s
  obtain ⟨hy, w⟩ := Option.filter_eq_some_iff.1 s
  obtain ⟨y', hy', en, -, -, i, -⟩ := ((d5.2.2.2.1 o m).resolve_left (by tauto)).resolve_left (by tauto)
  cases hy.symm.trans hy'
  have p := place hP g t d lo hi m
  simp only [scan, ← t.1, if_pos v]
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨_, en, List.mem_append_left _ (List.mem_filterMap.2
    ⟨b.pick H (parOf R.eff) y.k, List.mem_range.2 (Nat.mod_lt _ (by decide)), ?_⟩)⟩)
  rw [← finish_entry (Q := Q) (a := a) (first_note hy) p e3]
  have e6 : G H 6 [(b.pair H Q (parOf R.eff) (b.pick H (parOf R.eff) y.k)).1] = G H 6 [y.ke] := e5.1.symm
  have ok := ok (by simpa using c.1 _ (by simp [Pay.fpCalls]) _ (by simp [Pay.fpCalls, Acct.str]) (show Call.val H (.memo, _) = Call.val H (.memo, _) from e6.symm))
  simp [scanIn, Pay.entry, p, i, ok, e6, ← e4, show y.own = false by simpa using w]
end
theorem finish_some {par} {Y : Form} {e k hr μ p x} (h : finish H a par Y e k hr μ p = some x) :
    x.2.pk = a.pk H x.1 ∧ cmOf H x.2 = p.1 := by
  simp only [finish, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨h, rfl⟩ := h; exact ⟨h.1, h.2.2.2⟩
/-- whatever Scan lists has the pk of its index and is a leaf of the form -/
theorem scan_leaf {Y : Form} {vs x} (m : x ∈ scan H Q a Y vs) :
    x.2.pk = a.pk H x.1 ∧ cmOf H x.2 ∈ Y.pairs.map (·.1) ++ [Y.cms] := by
  have f : ∀ {i : Nat} {p}, Y.pairs[i]? = some p → p.1 ∈ Y.pairs.map (·.1) ++ [Y.cms] := fun h =>
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? h))
  simp only [scan] at m; split at m
  swap; · cases m
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, scanIn, scanOut, Option.mem_toList,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at m
  rcases m with ⟨e, -, ⟨i, -, s, -, -, p, h, g⟩ | ⟨-, p, h, g⟩⟩ | m
  · exact ⟨(finish_some g).1, (finish_some g).2 ▸ f h⟩
  · exact ⟨(finish_some g).1, (finish_some g).2 ▸ f h⟩
  obtain ⟨p, m1, rfl⟩ := List.mem_map.1 m
  clear m; obtain ⟨m, e⟩ := List.mem_filter.1 m1
  rw [of_decide_eq_true e]
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨rfl, by simp⟩
  · obtain ⟨q, m2, rfl⟩ := List.mem_map.1 m; exact ⟨rfl, List.mem_append_left _ (List.mem_map.2 ⟨q, m2, rfl⟩)⟩
theorem listed_accept {T : Table} (hT : T.Ok) {ch : WChain} {vs x k N}
    (c : Clean H (calls T H ch ++ ((a.keys H).full H k N).calls H (epochs T.P ch))) (W : Wd T H ch) (hx : x ∈ forms ch)
    (m : (k, N) ∈ scan H Q a x.2.toForm vs) : Accept T.P H (a.keys H) ch.pub k N ↔ (a.keys H).full H k N ∉ spent ch := by
  obtain ⟨p, l⟩ := scan_leaf m
  have p : N.pk = ((a.keys H).full H k N).pk H := p
  have e : ((a.keys H).full H k N).cm H = cmOf H N := by simp only [Full.cm, Full.tri, Full.note, ← p]; rfl
  obtain ⟨H', i, g⟩ := transfer c
  have f := chain_loc (ag_append.1 g).1; have n := Full.loc (ag_append.1 g).2
  have lf : Leaf ch.pub (((a.keys H).full H k N).cm H') := by
    rw [n.cm, e]; obtain ⟨b, hb, hY⟩ := mem_forms.1 (mem_pub hx)
    exact ⟨b, List.mem_of_getElem? hb, List.mem_flatMap.2 ⟨_, hY, l⟩⟩
  rw [Accept, ← cred_loc hT i (f.wd W).wv n (by rw [epochs_pub]), (f.wd W).credited_iff hT i]
  exact ⟨fun h => h.2.2, fun h => ⟨p, leaf_made_form hT i ch _ (f.wd W) lf, h⟩⟩
theorem balRing (hP : P.Ok) : Clean H (Y.callsV P H) → RingOnly.Ring P H an Y → Bal H Y :=
  lift (C := fun H => RingOnly.Ring P H an Y → Bal H Y) (fun _ i r => r.bal hP i) fun _ g _ c r =>
    (WForm.locV g).bal.1 (c ((RingOnly.ring_loc g _).2 r))
theorem outs_val (R : Run Nat) : val (·.1.v) (outsOf R) = val (·.v) ((R.acts.filter (!·.spend)).map (·.N.tri H)) := by
  have := List.filter_map (f := Prod.fst) (p := fun a : DAct Nat => !a.spend) (l := R.acts.zipIdx)
  rw [List.zipIdx_map_fst] at this
  rw [this]; simp [val, outsOf, Function.comp_def, Note.tri]
end PrunedLedger.M
