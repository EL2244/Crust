import FlatLedger.RealWidthSpend
/-! Dbl and Dev fire, with no collision among the listed calls, once one test is dropped. Real widths, the toy hash of toyS. -/
open Classical TapeTheorems
set_option maxRecDepth 4000
namespace FlatLedger.SpendWidths
open Par Gate Gate.OneCallLayout

/-- The spend of toyS mined twice. -/
noncomputable def V2 : View P := { V with items := [(⟨0, f true⟩, q true), (⟨33280, f false⟩, q false), (⟨33280, f false⟩, q false)] }
theorem ch2 : V2.ch = [⟨0, f true⟩, ⟨33280, f false⟩, ⟨33280, f false⟩] := rfl
theorem pre2 (b) : pre V2.ch (l b) = pre V.ch (l b) := by cases b <;> simp [ch2, chE, Par.pre, l]
/-- Without the validator's test of names, every other hypothesis of on_witnesses holds, no listed calls collide, and Dbl holds. -/
theorem replay_dbl :
    (V2.ch.Pairwise (·.t ≤ ·.t) ∧ (∀ x ∈ V2.ch, x.t < V2.len) ∧ (∀ x ∈ V2.ch, x.Ok) ∧ ∀ t, load V2.ch t ≤ P.room) ∧
    Tr V2.ch ∧ (∀ x ∈ V2.items, Tie x.1.f x.2) ∧ (∀ z ∈ V2.lg, z.2.Ok) ∧ V2.Rng (fm Z) ∧
    V2.WitsR [w true, w false, w false] ∧ NC P (V2.all [w true, w false, w false]) ∧ ¬ V2.ShortCol ∧ Dbl V2.ch V2.named := by
  obtain ⟨cl, rg, ws, nc, s1, -⟩ := toyS
  have m : ∀ x ∈ V2.ch, x ∈ V.ch := fun x h => by rw [ch2] at h; rw [chE]; simp at h ⊢; tauto
  have mi : ∀ x ∈ V2.items, x ∈ V.items := fun x h => by simp [V2, V] at h ⊢; tauto
  have st : ∀ b, stmt V2.ch (f b) = stmt V.ch (f b) := fun b => by simp only [stmt, fl, pre2]
  obtain ⟨a, ws⟩ := List.forall₂_cons.mp ws
  obtain ⟨b, -⟩ := List.forall₂_cons.mp ws
  refine ⟨⟨by simp [ch2], fun x h => cl.valid.below x (m x h), fun x h => cl.valid.each x (m x h), fun t => ?_⟩,
    ⟨List.nodup_singleton _, fun x h => cl.tr.funded x (m x h)⟩, fun x h => cl.tie x (mi x h), cl.approved,
    ⟨fun x h => rg.forms x (m x h), rg.log, rg.named⟩,
    .cons (by rw [st]; exact a) (.cons (by rw [st]; exact b) (.cons (by rw [st]; exact b) .nil)), ?_, ?_, ?_⟩
  · refine le_trans ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) (by simp [ch2, fn])
  · have s : V2.all [w true, w false, w false] ⊆ V.all [w true, w false] := fun c hc => by
      have v : ∀ b, vcalls V2.ch (l b) = vcalls V.ch (l b) := fun b => by simp only [vcalls, pre2]
      simp only [View.all, View.wide, List.mem_append, List.mem_flatMap] at hc ⊢
      rcases hc with (((⟨x, hx, hc⟩ | h) | h) | h) | ⟨x, hx, hc⟩
      · refine .inl (.inl (.inl (.inl ⟨x, m x hx, ?_⟩)))
        rcases List.mem_pair.mp (m x hx) with rfl | rfl
        exacts [(v true) ▸ hc, (v false) ▸ hc]
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · refine .inr ⟨x, ?_, hc⟩
        rw [ch2] at hx; rw [chE]; simp at hx ⊢; tauto
    exact fun x hx y hy => nc x (s hx) y (s hy)
  · have s : V2.short ⊆ V.short := fun c hc => by
      simp only [View.short, List.mem_append, List.mem_flatMap] at hc ⊢
      rcases hc with (⟨x, hx, hc⟩ | h) | h
      exacts [.inl (.inl ⟨x, mi x hx, hc⟩), .inl (.inr h), .inr h]
    exact fun h => h fun x hx y hy => not_not.mp s1 x (s hx) y (s hy)
  · exact .inr (.inl ⟨⟨1, by simp [ch2]⟩, ⟨2, by simp [ch2]⟩, by simp, rfl⟩)

/-- The spend of toyS at anchor 40001, past the approved last anchor 40000. -/
noncomputable def fL : P.Form := { f false with l := 40001 }
noncomputable def V3 : View P := { V with len := 40002, items := [(⟨0, f true⟩, q true), (⟨40001, fL⟩, q false)] }
theorem ch3 : V3.ch = [⟨0, f true⟩, ⟨40001, fL⟩] := rfl
theorem ixL : P.ix 40001 = P.ix (l false) := by decide
theorem pbL : P.pb 40001 = P.pb (l false) := by decide
/-- The relation without its clause l ≤ lmax: it holds at some anchor of the same index and bit p. -/
def RelAnyAnchor (x : P.Stmt) (q : P.Ports) (w : P.Wit) : Prop :=
  ∃ l', P.ix l' = P.ix x.f.l ∧ P.pb l' = P.pb x.f.l ∧ Rel { x with f := { x.f with l := l' } } q w
/-- Without the clause l ≤ lmax, the view is clean, no listed calls collide, and Dev holds. -/
theorem late_dev : V3.Clean ∧ V3.Rng (fm Z) ∧
    List.Forall₂ (fun x w => RelAnyAnchor (stmt V3.ch x.1.f) x.2 w ∧ w.Rng x.1.f) V3.items [w true, w false] ∧
    NC P (V3.all [w true, w false]) ∧ ¬ V3.ShortCol ∧ Dev V3.A V3.lg V3.ch V3.named := by
  obtain ⟨cl, rg, ws, nc, s1, -⟩ := toyS
  obtain ⟨a, ws⟩ := List.forall₂_cons.mp ws
  obtain ⟨b, -⟩ := List.forall₂_cons.mp ws
  have p0 : pre V3.ch (l true) = pre V.ch (l true) := by simp [ch3, chE, Par.pre, l]
  have p1 : pre V3.ch 40001 = pre V.ch (l false) := by simp [ch3, chE, Par.pre, l]
  have okL : Mined.Ok (P := P) ⟨40001, fL⟩ :=
    ⟨le_rfl, by show 40001 < 40001 + 4096; omega, Nat.one_pos, (mok false).fee1, (mok false).vbal, (mok false).shape,
      fun _ => (mok false).one (pbl false), by show P.era 40001 + 1 < 2 ^ 10; decide,
      ⟨512, rfl, by show P.ix 40001 ≤ 512; decide⟩, (mok false).ok⟩
  have va : Valid V3.len V3.ch := by
    refine ⟨by simp [ch3], by rw [ch3]; simp [V3], fun x h => ?_, ?_, fun t => ?_⟩
    · rcases List.mem_pair.mp h with rfl | rfl
      exacts [mok true, okL]
    · simp [ch3, fL, slots, Mined.slots, fn, List.range_succ, Passes, Mined.slot, filed, fl, ixl, pbl, era, ne01, ixL, pbL]
    · refine le_trans ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _) (by simp [ch3, fL, fn])
  have wide : V3.wide = V.wide := by
    simp only [View.wide, ch3, chE, List.flatMap_cons, List.flatMap_nil, vcalls]
    rw [← ch3, ← chE, show fL.l = 40001 from rfl, fl, fl, p0, p1, ixL]; rfl
  have calls : (w false).calls fL = (w false).calls (f false) := by
    simp only [Wit.calls]
    congr 1
  refine ⟨⟨va, ⟨List.nodup_singleton _, fun x h v => ?_⟩, fun x h => ?_, cl.approved⟩,
    ⟨fun x h => form_fmt Z (va.each x h), rg.log, rg.named⟩,
    .cons ⟨⟨l true, rfl, rfl, ?_⟩, a.2⟩ (.cons ⟨⟨l false, ixL.symm, pbL.symm, ?_⟩, ?_⟩ .nil), ?_, ?_, ?_⟩
  · rcases List.mem_pair.mp h with rfl | rfl
    exacts [List.cons_ne_nil _ _, absurd v (by decide)]
  · rcases List.mem_pair.mp h with rfl | rfl
    exacts [tie true, ⟨(tie false).n0, fun hp => (Bool.false_ne_true ((pbl false).symm.trans (pbL.symm.trans hp))).elim, (tie false).a⟩]
  · have := a.1
    simp only [stmt, fl, p0] at this ⊢
    exact this
  · have := b.1
    simp only [stmt, fl, show fL.l = 40001 from rfl, p1, ixL] at this ⊢
    exact this
  · intro i hi
    have := b.2 i hi
    rw [show fL.l = 40001 from rfl, ixL]; exact this
  · have : V3.all [w true, w false] = V.all [w true, w false] := by
      simp only [View.all, wide, ch3, chE, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, calls]
    rw [this]; exact nc
  · exact s1
  · exact ⟨⟨40001, fL⟩, by simp [ch3], (0, r false), by simp [V3, V], rfl, .inr (.inr (.inl (by show 40000 < 40001; omega)))⟩
end FlatLedger.SpendWidths
