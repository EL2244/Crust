import WalkPrivacy.StrayFormLemma
/-! Copies and remixes. -/
namespace WalkPrivacy.WalkResults
open PrunedLedger WalkPrivacy
variable {U : ℕ} {P : Params} {S : Scheme ℕ} {s : Bool} {E : Env U ℕ} {R : Rec U} {h : Hon U ℕ}

/-- at the epoch and fee of a release, to have the terms of the plan is to copy the release -/
theorem copy_iff (hP : P.Ok) (r : Reach P S s E R h) {y} (m : y ∈ R.rels) {Y : Form} (e : Y.e = y.2.e)
    (f : Y.fee = y.2.fee) : Terms P E h y.1 Y ↔ Y.pairs = y.2.pairs ∧ Y.cms = y.2.cms := by
  obtain ⟨x, a, b, c⟩ := (plans_by_construction hP r).2.2 y m
  have k : ∀ l l' : List (ℕ × ℕ), (l.flatMap fun p => [p.1, p.2]) = (l'.flatMap fun p => [p.1, p.2]) → l = l' := by
    intro l; induction l with
    | nil => rintro (_ | _) <;> simp
    | cons a l ih => rintro (_ | _) <;> simp +contextual [Prod.ext_iff]; exact fun _ _ => ih _
  refine ⟨fun ⟨x', a', _, c'⟩ => ?_, fun g => ⟨x, a, f ▸ b, by rw [e, f, c, Form.shows, Form.shows, g.1, g.2]⟩⟩
  cases (Option.mem_def.1 a).symm.trans (Option.mem_def.1 a')
  rw [e, f, c] at c'
  exact (List.append_inj' c'.symm rfl).imp (k _ _) fun q => (List.cons.inj q).1

/-- A form with witnesses of V2 to V6 and the tx of a released plan spends and makes what the plan does, within
its cap and expiry, up to a break.  No signature is used. -/
theorem remix_bound (hP : P.Ok) (r : Reach P S s E R h) {W : WForm} (n1 : N1 P W.toForm)
    (v : ∀ j < W.eff.c, VCell P E.H (W.inst P 0 j) (W.v j)) {y} (m : y ∈ R.rels) (t : y.2.eff.tx E.H = W.eff.tx E.H) :
    UpTo E.H (calls P E h R s W) (∃ e ∈ h.plans[y.1]?, let X := pf P E e W.e W.fee
      W.eff = X.eff ∧ W.ins = X.ins ∧ W.makes E.H = X.makes E.H ∧ W.fee ≤ e.q.cap ∧ W.e ≤ e.q.eb) := by
  refine upTo_iff.2 fun c => ?_
  have i := r.iv hP
  obtain ⟨e, me, -, -, k, -⟩ := i.rel y m
  have ok := i.ok e (List.mem_of_getElem? me)
  have c0 := Req.c_pos hP ok
  have w : ValidForm P E.H W := ⟨n1, v⟩
  obtain ⟨a1, -, a2, a3, -, a4, a5⟩ := lift (C := (RingOnly.ApprovalTxBinding P · 0 0 (pf P E e 0 0) W)) (fun _ g => RingOnly.approval_tx_binding hP g _ _ _ _)
    (fun _ a _ => RingOnly.loc_approval_tx_binding a) (c.mono (List.append_subset.2 ⟨fun x g => List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_append_left _
        (List.mem_map_of_mem (List.mem_of_getElem? me)), g⟩))),
      fun x g => List.mem_append_left _ (List.mem_append_left _ g)⟩))
    (pf_ring hP ok (Nat.zero_le _) (Nat.zero_le _)).ringOnly w.ringOnly (by rw [k] at t; exact t)
  refine ⟨e, me, a1.symm, a2.symm, ?_, ?_, ?_⟩
  · rw [WForm.makes, WForm.change, ← a3, ← a4.1, ← a4.2.1, ← a1]; rfl
  · have := (w.ringOnly.last hP).1
    rw [← a4.2.2, WForm.last, pf_c, pf_v (by omega)] at this
    simpa [Entry.cell, pcell, show e.q.c P - 1 + 1 = e.q.c P by omega] using this
  · have := (v 0 (n1.c_pos hP)).2.2.2.1.2.1
    rw [← a5 0 (pf_c ▸ c0), pf_v c0] at this; exact this
end WalkPrivacy.WalkResults
