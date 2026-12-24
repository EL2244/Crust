import WholeNode
/-! V's leaf without reads, joined with short reads proved apart or inline. -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (sg : W → W → Bool) (a d m K : Nat) (pe : Rows W → List W)
/-- V without its reads -/
def hout : Hist := { hQuad P false true d m 0 with chk := fun A _ x ps rs => outerQuad A false true x (rs.take m) (ps.zip (rs.drop m)) }
/-- up to K short reads are true on (hr, ports) -/
def Rd (hr : W) (ports rws : Rows W) : Prop := ports.map Row.shape = replicate m (1, 1, 1, 0) ∧ (∀ r ∈ rws, r.shape = (6, 3, d+4+m, 2*d+2)) ∧ rws.length ≤ K ∧ P.ok (inner2 (val o) P true d hr ports rws) = true
def ptC (w : VWit W U Bool) : Safe.Call W := (35, w.hr :: pe (w.hist.take m))
def VOk (x0 anc : W) (x : VPub W U Bool) (w : VWit W U Bool) (h : Option (Rows W)) : Prop := x.anc = anc ∧ (R o P (hout P d m) box (.v x) (.v [] w)).isSome ∧
  match h with | some rws => Rd o P d m K w.hr (w.hist.take m) rws | none => x0 = hc o (ptC m pe w)
def PeInj : Prop := ∀ x y : Rows W, x.map Row.shape = replicate m (1, 1, 1, 0) → y.map Row.shape = replicate m (1, 1, 1, 0) → pe x = pe y → x = y
def idle2 : Row W U Bool := ⟨replicate 6 (zero o), [0, 0, 0], replicate (d+4+m) false, replicate (2*d+2) (false, zero o)⟩
def pad (y : Rows W) : Rows W := y ++ replicate (K - y.length) (idle2 o d m)
variable {o P sg a d m K pe}
theorem idle2_b (j) : (idle2 o d m).b (val o) j = false := by simp only [idle2, Row.b, val, getD_eq_getElem?_getD, getElem?_replicate]; split <;> rfl
theorem pad_runs (hP : P.Ok) {hr} (k) : ∀ (y : Rows W) lv pv c, P.ok (runsBlind (val o) P true d hr lv pv c y) = true → P.ok (runsBlind (val o) P true d hr lv pv c (y ++ replicate k (idle2 o d m))) = true
  | [], lv, pv, c, _ => by
    induction k generalizing lv pv c with
    | zero => rfl
    | succ k ih => exact (runsBlind_cons o true d hP ..).2 ⟨by simp [idle2_b], ih _ _ _ rfl⟩
  | _ :: y, _, _, _, h => (runsBlind_cons o true d hP ..).2 (((runsBlind_cons o true d hP ..).1 h).imp_right (pad_runs hP k y _ _ _))
/-- fewer reads than K: idle reads fill up -/
theorem pad_ok (hP : P.Ok) {hr ps y} (h : P.ok (inner2 (val o) P true d hr ps y) = true) : P.ok (inner2 (val o) P true d hr ps (pad o d m K y)) = true := by
  obtain ⟨⟨u, v⟩, c⟩ := (inner2_iff o true d hP ..).1 h
  refine (inner2_iff o true d hP ..).2 ⟨⟨forall_mem_append.2 ⟨u, fun r q => eq_of_mem_replicate q ▸ by simp [Row.Wid, Row.n, idle2]⟩, pad_runs hP _ _ _ _ _ v⟩, fun z q =>
    ⟨fun t => let ⟨r, i, j⟩ := (c z q).1 t; ⟨r, mem_append_left _ i, j⟩, forall_mem_append.2 ⟨(c z q).2, fun r q t => ?_⟩⟩⟩
  rw [eq_of_mem_replicate q, idle2_b] at t; cases t
theorem hist_shape {Au x ls w} (h : (R o P (hout P d m) Au (.v x) (.v ls w)).isSome) : w.hist.map Row.shape = replicate m (1, 1, 1, 0) ++ replicate P.C (0, 0, m, 0) := by
  simp only [R, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, VWit.shape, beq_iff_eq] at h
  obtain ⟨_, _, _, ⟨⟨_, _, h⟩, _⟩, _⟩ := h; simpa [hout, hQuad] using h
/-- V's leaf and the reads give V of the ledger model with the slot h2 -/
theorem join (hP : P.Ok) {Au Au' x ls w y} (h : (R o P (hout P d m) Au (.v x) (.v ls w)).isSome) (k : Rd o P d m K w.hr (w.hist.take m) y) :
    R o P (h2 P false true d m K) Au' (.v x) (.v ls { w with hist := w.hist ++ pad o d m K y }) = some [] := by
  have sh := hist_shape h; have n : w.hist.length = m + P.C := by simpa using congrArg length sh
  simp only [R, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, VWit.shape, beq_iff_eq] at h ⊢
  obtain ⟨_, b, e, ⟨⟨g, ⟨p1, p2⟩, _⟩, ok⟩, _⟩ := h
  refine ⟨b, e, ⟨⟨g, ⟨p1, p2⟩, ?_⟩, ?_⟩, trivial⟩
  · simp only [map_append, sh, h2, append_assoc]; congr 2
    exact eq_replicate_iff.2 ⟨by have := k.2.2.1; simp [pad]; omega, forall_mem_map.2 (forall_mem_append.2 ⟨k.2.1, fun r q => eq_of_mem_replicate q ▸ by simp [idle2, Row.shape]⟩)⟩
  · rw [V, ok_appQ, Bool.and_eq_true] at ok ⊢
    refine ⟨ok.1, ?_⟩
    show P.ok (chkFair ..) = true
    have z : ∀ ps : Ps W, ps.length = P.C → ps.zip ((w.hist ++ pad o d m K y).drop m) = ps.zip (w.hist.drop m) := fun ps l => by
      rw [drop_append_of_le_length (by omega), ← append_nil ps, zip_append (by simp; omega), append_nil ps]; simp
    rw [chkFair, ok_appQ, Bool.and_eq_true, take_append_of_le_length (by omega), drop_left' n, z _ (by simp [VPub.on, g, p1])]
    exact ⟨ok.2, pad_ok hP k.2.2.2⟩
end LedgerRules.TenWordLedger
