import PrunedLedger.HostKeySafeAccounts
import PrunedLedger.HostRunLemmas
import PrunedLedger.LinkedHonestLocality
namespace PrunedLedger.M
variable {T : Table} {H H' : Hash Nat} {S : Scheme Nat} {G : Tokens} {ch : WChain} {ev : Nat × WForm → LinkedOwners.Ev}
  {runs seen : List Press} {lost : Row → Nat × Nat → Prop} {os : List OwnNamed}
theorem Press.Seen.n (k : T.Ok) {R : Press} (o : R.Seen T H) : R.eff.n ≠ 0 := by
  rw [o.2.2.2.1.2.2.1]; exact Nat.mul_ne_zero (k.parOf o.1).C.ne' (by have := o.2.2.2.2.2.2; omega)
theorem Wd.runClean (k : T.Ok) (W : Wd T H ch) {R : Press} {D} (c : Clean H D) (s : calls T H ch ++ R.calls T H ⊆ D)
    {x} (hx : x ∈ forms ch) (o : R.Seen T H) (e : R.eff.tx H = x.2.eff.tx H) :
    Truth H R.toRun x.2 ∧ Obeys T.P H R.toRun x.2 := by
  have a := fun y q => s (List.mem_append_left _ (form_sub hx (a := y) q))
  have b : R.toRun.calls (T.parOf R.eff) H ⊆ D := fun _ q => s (List.mem_append_right _ (List.mem_append_right _ q))
  have ef := eff_eq c b a e
  obtain ⟨r, q, -⟩ := W.form k hx (ef ▸ o.n k)
  rw [ef] at b
  exact upTo_iff.1 (LedgerResults.approval_run_weak (k.parOf r.1) H 0 _ _) (c.mono (List.append_subset.2 ⟨q ▸ a, b⟩)) r.2 ⟨ef ▸ o.run, e⟩
theorem tx_match_seen (k : T.Ok) {R : Press} (cl : Clean H (calls T H ch ++ R.calls T H)) : TxMatchSeen T H ch R := by
  intro W ok y hy e
  obtain ⟨x, hx, rfl⟩ := of_mem_pub hy
  obtain ⟨t, o⟩ := W.runClean k cl (fun _ a => a) hx ok e
  obtain ⟨r, q, p⟩ := W.form k hx (t.1 ▸ ok.n k)
  have r := q ▸ r.2
  refine ⟨t.1, t.1 ▸ (k.n7 p.2.2.2.1).2.symm, t.1 ▸ p.2.2.2.2.resolve_left, fun c hc => ?_⟩
  obtain ⟨o1, o2, -⟩ := o.1 _ (zip_fst hc)
  obtain ⟨t1, -, -, t4⟩ := t.2 c hc
  have lt : c.2 < x.2.eff.c := t.1 ▸ ok.2.2.2.1.2.1 ▸ (On.range ok.2.2.1 hc).2
  refine ⟨fun a ha hs => ?_, fun f hf => ?_, o2, ?_, t4, by
    rw [r.cellPairs lt]; simpa using congrArg List.length t1⟩
  · rw [r.cellPairs lt]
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
  · exact (Nat.div_lt_iff_lt_mul (k.E ▸ Nat.two_pow_pos _)).1 (by have := p.2.1; simp only at *; omega)
theorem owners_no_double_seen (k : T.Ok) {R R' : Press} (cl : Clean H (calls T H ch ++ R.calls T H ++ R'.calls T H ++
    R.nameCalls H ++ R'.nameCalls H)) : OwnersNoDoubleSeen T H ch R R' := by
  rintro W o o' ne ⟨w, a, a'⟩ ⟨⟨x, hx, e⟩, y, hy, e'⟩
  obtain ⟨x, hx', rfl⟩ := of_mem_pub hx; obtain ⟨y, hy', rfl⟩ := of_mem_pub hy
  obtain ⟨t, b⟩ := W.runClean k cl (by intro _ q; clear * - q; simp at q ⊢; tauto) hx' o e.symm
  obtain ⟨t', b'⟩ := W.runClean k cl (by intro _ q; clear * - q; simp at q ⊢; tauto) hy' o' e'.symm
  have i := (b.2 o.2.2.2.1.1 (t.1 ▸ o.2.2.2.1.2.1)).2.1
  have i' := (b'.2 o'.2.2.2.1.1 (t'.1 ▸ o'.2.2.2.1.2.1)).2.1
  obtain ⟨u, m, rfl⟩ := List.mem_map.1 a; obtain ⟨u', m', q⟩ := List.mem_map.1 a'
  obtain rfl : u' = u := (Prod.mk.inj (cl.1 (.nm, u') (List.mem_append_right _ (List.mem_map_of_mem m')) (.nm, u)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))) q)).2
  have nd : ((spent ch).map (·.cm H)).Nodup := by
    obtain ⟨H', j, g⟩ := transfer (cl.mono (D := calls T H ch) (by intro _ q; clear * - q; simp at q ⊢; tauto))
    have f := chain_loc g
    rw [← List.map_congr_left fun N hN => (f.spent N hN).1]
    exact (balance_form k j ch [] (f.wd W)).2.2.1.1
  have sp : ∀ {R : Press} {Y : WForm}, Y.ins.map (·.note H) = (R.acts.filter (·.spend)).map (·.N) → u' ∈ R.nameArgs H →
      (R.eff.id ≠ 0 ∧ u' = [R.eff.id]) ∨ ∃ c ∈ Y.ins.map (·.cm H), u' = [0, c] := by
    intro R Y i m
    refine (List.mem_append.1 m).imp (by split <;> simp [*]) fun m => ?_
    obtain ⟨a, m2, rfl⟩ := List.mem_map.1 m
    obtain ⟨N, n, g⟩ := List.mem_map.1 (i ▸ List.mem_map_of_mem (f := DAct.N) m2)
    exact ⟨_, List.mem_map_of_mem n, by rw [← g]; rfl⟩
  rcases sp i m with ⟨n, rfl⟩ | ⟨c, n, rfl⟩ <;> rcases sp i' m' with ⟨n', g⟩ | ⟨c', n', g⟩ <;> simp at g
  · rw [t.1] at n g; rw [t'.1] at n' g
    exact (pw_two W.2.1 hx hy fun q => ne (by rw [← e, ← e', q])).elim (· n g) (· n' g.symm)
  · rw [spent, List.map_flatMap, List.Nodup, List.pairwise_flatMap] at nd
    exact (pw_two nd.2 hx' hy' fun q => ne (by rw [← e, ← e', q])).elim (· _ n _ n' g) (· _ n' _ n g.symm)

theorem foreign_spend_seen (k : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam)
    (C : Clean H (LinkedOwners.honCalls T H ch ev runs os [] ++ seen.flatMap (·.calls T H))) : ForeignSpendSeen T H S G ch ev runs seen lost os := by
  unfold ForeignSpendSeen
  intro fo held h sn fi hin
  constructor
  · obtain ⟨H', i, g⟩ := transfer (C.mono (List.subset_append_left ..))
    have l := LinkedOwners.hon_loc (S := S) (G := G) (lost := lost) k g
    have mk : ∀ p : Nat × WForm → Bool, ((forms ch).filter p).flatMap (·.2.makes H') = ((forms ch).filter p).flatMap (·.2.makes H) :=
      fun p => List.flatMap_congr fun x hx => (l.c.f x (List.mem_filter.1 hx).1).makes
    rw [← mk, ← mk, ← l.c.unspent k h.1]
    refine (l.hon h).1.held_value_sum k i fo held fun x hx N n => ?_
    simp only [held, ← List.map_congr_left fun o ho => (l.o o ho).1.tri]
    by_cases c : fo x = true
    · rw [c]; simp only [Bool.not_true, decide_eq_false_iff_not, List.mem_map, Full.tri_inj i]
      rintro ⟨o, ho, rfl⟩
      have nz := h.1.ins_n hx n
      obtain ⟨R, hR, _, e, _⟩ := (l.hon h).listed k hl i ho hx n rfl (l.fine o x hx nz (fi o ho x hx n))
      exact of_decide_eq_true c R (List.mem_append_left _ hR) (by rw [e.1])
    · obtain ⟨o, ho, e⟩ := List.mem_map.1 (hin x hx c N n)
      simp only [c, Bool.not_false, decide_eq_true_eq]
      exact List.mem_map.2 ⟨o, ho, by rw [← e]⟩
  · intro x hx nf
    simp only [fo, decide_eq_true_eq, not_forall, not_not] at nf
    obtain ⟨R, hR, e⟩ := nf
    refine ⟨R, hR, h.1.runClean k C (fun y => ?_) hx ((List.mem_append.1 hR).elim
      (fun m => have o := h.2.2.1 R m; ⟨o.1, .inl o.2.1, o.2.2⟩) (sn R)) e⟩
    simp only [LinkedOwners.honCalls, List.mem_append, List.mem_flatMap] at hR ⊢
    exact Or.rec (.inl <| .inl <| .inl <| .inl ·) fun q => hR.imp (.inl <| .inr ⟨R, ·, q⟩) (⟨R, ·, q⟩)
end PrunedLedger.M
