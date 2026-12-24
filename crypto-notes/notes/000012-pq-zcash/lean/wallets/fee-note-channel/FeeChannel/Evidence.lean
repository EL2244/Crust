import FeeChannel.ParserInverse
import LedgerRules.WordEvents
/-! EVIDENCE: a copy rebuilds the opening of a mined body's last word from keys, the body and the notes that it found. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.FeePay
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {D : List (Safe.Call W)} {au vr : W} {q : SReq W}
variable (o P X) in
/-- the coin rule: one range under au, whose last cell x takes zeta and its free blinds from rest -/
structure Coined (au vr : W) (q : SReq W) (x : Cell W) : Prop where
  lo : q.lo = 0 ∧ q.cells.length = q.hd.As.length
  last : q.cells.getLast? = some x
  A : q.hd.A o = (x.link o P au 0 (.ofNat q.cells.length)).cell (val o) P
  z : x.z = X.coin o vr (rest o P au q) 0
  len : x.blinds.length = P.C
  bl : ∀ i < P.C, x.acts[i]?.any (·.sp) = false → x.blinds[i]? = some (X.coin o vr (rest o P au q) (i + 1))
  nv : ∀ a ∈ x.acts, a.vr = none
/-- Build follows it -/
theorem recoin_coined {p : Plan W} {y} (lo : p.q.lo = 0) (e : p.q.cells.getLast? = some y) (l : y.blinds.length = P.C) (nv : ∀ a ∈ y.acts, a.vr = none) (m) :
    ∃ x, Coined o P X au vr ((X.recoin o P au vr true p).withMemo m).q x := by
  let x : Cell W := { y with z := X.coin o vr (rest o P au p.q) 0, blinds := y.blinds.mapIdx fun i b => if y.acts[i]?.any (·.sp) then b else X.coin o vr (rest o P au p.q) (i + 1) }
  have ln := (List.getElem?_eq_some_iff.1 (getLast?_eq_getElem? ▸ e)).1
  have la : ((X.recoin o P au vr true p).withMemo m).q.cells.getLast? = some x := by
    simp only [recoin, relink, Plan.withMemo, getLast?_eq_getElem?, length_mapIdx, getElem?_mapIdx] at e ⊢
    rw [e, Option.map_some, ite_eq_right (by omega)]
  have r : rest o P au ((X.recoin o P au vr true p).withMemo m).q = rest o P au p.q := by
    rw [rest, la]; conv => rhs; rw [rest, e]
    refine congrArg (fun l => o.H DomainTagNumber.L [o.H DomainTagNumber.B (l ++ _ ++ _), _, _]) (map_congr_left fun a u => ?_)
    simp only [Act.a, nv _ (fst_mem_of_mem_zipIdx u)]
  refine ⟨x, ⟨lo, by simp [recoin, relink, Plan.withMemo]⟩, la, A_last ?_, r ▸ rfl, length_mapIdx.trans l, fun i h u => ?_, nv⟩
  · show (map _ (map _ _)).getLast? = _
    rw [getLast?_map, getLast?_map]; exact congrArg (Option.map _ <| Option.map _ ·) la
  · rw [r]; simp only [x, getElem?_mapIdx, getElem?_eq_getElem (l ▸ h), Option.map_some] at u ⊢; rw [u]; rfl
/-- Check puts rest in the record -/
theorem strict_rest (L : Wd o X.toPS) (hp : X.prs = X.parseF o) {ys r} (h : X.chkS o P ys au vr q = some r) :
    ∃ m, X.prs q.hd = some m ∧ (X.mine o vr q.hd m).2.2.2 = rest o P au q := by
  simp only [chkS, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨n, _, c, _, ls, _, _, ⟨⟨⟨⟨⟨_, ft⟩, em⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨X.want o P au vr q n.v c (X.gs o au vr ls), hp ▸ parse_putF L ft em, L.xor ..⟩
theorem evid_some {Au Sg z x m J} {N : Slot o P Hs} {held : List (PK W × Note W)} (c : Cx o P D) (h : BOk Au N Sg D z) (dv : Dev o P D au q (cellKs o P au))
    (hd : q.hd = z.b.toHd) (k : Coined o P X au vr q x) (pm : X.prs q.hd = some m) (er : (X.mine o vr q.hd m).2.2.2 = rest o P au q) (hJ : z.b.x.toNat < J)
    (hs : ∀ y ∈ held, y.1.au = au ∧ y.2.pk = y.1.pk o P ∧ HN.calls N.sc J y ⊆ D) (ha : ∀ n ∈ q.acts true, ∃ k, (k, n) ∈ held) (g) :
    ∃ e, X.evid o P Hs au vr held z.b g = some e ∧ e.cm = X.cm o g ∧ e.x = g.x ∧ owOf (val o) au e.bl ∈ e.os ∧
      z.b.A o = cellOf (val o) (rkOf (val o) P e.al e.os) e.rest := by
  have ex := getLast?_eq_getElem? ▸ k.last
  obtain ⟨lt, ks, _, _, rk⟩ := c.press_cell h dv hd ex
  have os := (c.rk ((dv.cell _ x ex).2.1 (.head _)) ((h.v _ lt).2.2.1 (by simp [callsV])) rk).2
  have mr : q.lo + (q.cells.length - 1) ∈ rng q := mem_rng.2 ⟨_, x, ex, rfl⟩
  rw [k.lo.1, Nat.zero_add, k.lo.2, hd] at lt ks os mr
  generalize hb : ((range P.C).map fun i => ((z.b.pairs[(z.b.As.length - 1) * P.C + i]?.bind fun u =>
    held.find? fun y => u.1 == Hs.Nf (val o) (y.1.mkk o P y.2) z.b.x).map (·.1.bl)).getD (X.coin o vr (rest o P au q) (i + 1))) = blinds
  have eb : blinds.map (owOf (val o) au) = x.blinds.map (owOf (val o) au) := by
    generalize z.b.As.length - 1 = j at *
    refine ext_getElem? fun i => (Nat.lt_or_ge i P.C).elim (fun l => ?_) fun l => by
      rw [getElem?_eq_none (by simpa [← hb] using l), getElem?_eq_none (by simpa [k.len] using l)]
    obtain ⟨p, ep⟩ : ∃ p, (z.vw j).pos[i]? = some p := ⟨_, getElem?_eq_getElem (h.plen lt ▸ l)⟩
    have eg : (z.x o P j).g[i]? = some (match z.b.pairs[j * P.C + i]? with | some g => (true, g) | none => (false, zero o, zero o)) := by
      simp only [WB.x, Body.vpub, getElem?_map, getElem?_range l, Option.map_some]; rfl
    have ez := (getElem?_zip_eq_some (z := (_, _))).2 ⟨eg, ep⟩
    have sp : (∀ u, z.b.pairs[j * P.C + i]? = some u → p.sp = false) → (x.blinds.map (owOf (val o) au))[i]? = some (owOf (val o) au (X.coin o vr (rest o P au q) (i + 1))) := fun t => by
      rw [getElem?_map, k.bl i l (Bool.eq_false_iff.2 fun s => ?_)]; rfl
      obtain ⟨a, ea, s⟩ := (Option.any_eq_true ..).1 s
      have := congrArg (·[i]?) ks
      simp only [cellKs, WB.ks] at this
      rw [getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 ea).1)] at this
      simp only [getElem?_map, getElem?_zipIdx, ea, ez, Option.map_some, actKey, k.nv a (mem_of_getElem? ea), s, ite_true, Option.some.injEq, AP.key] at this
      cases u : z.b.pairs[j * P.C + i]? with
      | none => simp [u] at this
      | some w => simp only [u, t w u, ite_true, Bool.false_eq_true, ite_false] at this; split at this <;> cases this
    rw [← hb, getElem?_map, getElem?_map, getElem?_range l]
    cases u : z.b.pairs[j * P.C + i]? with
    | none => simp only [Option.map_some, u]; exact (sp (by simp [u])).symm
    | some w =>
      rw [u] at ez
      have ma : (⟨w, (z.vw j).rho, p⟩ : AP W) ∈ z.cell o P j := mem_filterMap.2 ⟨_, mem_of_getElem? ez, rfl⟩
      have pa := h.cell lt ma
      simp only [Option.map_some, u, Option.bind_some]
      cases f : held.find? fun y => w.1 == Hs.Nf (val o) (y.1.mkk o P y.2) z.b.x with
      | none =>
        refine (sp fun _ _ => Bool.eq_false_iff.2 fun s => ?_).symm
        obtain ⟨y, my⟩ := ha _ ((c.shown h dv hd).spend mr ma s)
        have := (pa.shows c s).1
        rw [Fam.mk_of c (fun _ t => (hs _ my).2.2 (mem_append_left _ (mem_append_left _ t))) (hs _ my).2.1 s pa.pos (note_cm s).symm] at this
        exact find?_eq_none.1 f _ my (beq_iff_eq.2 (by simpa using this))
      | some y =>
        obtain ⟨a1, a2, a3⟩ := hs _ (mem_of_find?_eq_some f)
        obtain ⟨s, _, n⟩ := Fam.hit (F := .const Au N c.ok) (J := J) c h a2 a3 (WB.mem_aps lt ma)
          (any_eq_true.2 ⟨_, mem_range.2 hJ, Bool.or_eq_true_iff.2 (.inl (by simpa [HN.nf] using find?_some f))⟩)
        have s : p.sp = true := (mem_filter.1 s).2
        have n := ((sp_eq (o := o) c.ok.on s _).1.symm.trans (congrArg Note.pk n)).trans a2
        rw [PK.pk, Safe.u_on c.ok.on] at n
        rw [os, getElem?_map, ep, ← a1]
        exact congrArg some (c.two (pa.pos (by simp [posC, s])) (a3 (by simp [HN.calls, keyC])) n).1.symm
  have eA : z.b.A o = cellOf (val o) (rkOf (val o) P (alOf o P (X.coin o vr (rest o P au q) 0) 0 (.ofNat z.b.As.length)) (blinds.map (owOf (val o) au))) (rest o P au q) := by
    rw [eb, ← k.z, ← hd, k.A, k.lo.2, rest, k.last]; rfl
  refine ⟨_, by simp only [evid, ← hd, pm, er, Option.bind_eq_bind, Option.bind_some]; simp only [hd, hb, ← eA, beq_self_eq_true, guard, ite_true]; rfl, rfl, rfl, ?_, eA⟩
  cases blinds with
  | nil => have := congrArg length hb; have := c.ok.C.1; simp at *; omega
  | cons => exact .head _
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.evid_some
#print axioms LedgerRules.ChainCircuits.FeePay.recoin_coined
