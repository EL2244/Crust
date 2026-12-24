import WalletProgram.SetupTies
import WalletProgram.ReadKidCalls
/-! Closed terms for the setup's open parts; Built holds of confOf on its dials, and of a closed two-row instance. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
/-- abstract signer keys (a tag that nothing else uses; ideal signer), times above the median, the recursive design's ideal relation -/
def xOf (cf : Conf) (b : Branch W) : Xt :=
  ⟨fun s => cf.d.o.H 300 [s], fun s => (hh "ask0" [s], hh "ask1" [s]), fun _ _ _ _ => .empty, fun c h => h.time != 0 && (c.take 11).countP (h.time ≤ ·.time) ≤ 5, cf.tb.rows.headD b, relC cf.d.o⟩
/-- two rows from height u on: parameters, (depth, ports, rows) of history, memo versions -/
def dialQuad (P : Bool → Par) (h : Bool → Nat × Nat × Nat) (u sp : Nat) (T : Tab W) : Dial := let k := (P false).chid 1; let o := opsQuadK 1 k k p12C
  let H c := histQuad o (P c) false true (h c).1 (h c).2.1 (h c).2.2
  { P := P false, H := H false, o, lim := { two := false }, builtLane := FixedLane.start, st := T, up := (u, (P false, H false), P true, H true), sp }
structure Dq (d : Dial) (pk : W) (h : Bool → Nat × Nat × Nat) : Prop where
  (off : d.P.off = fun _ => false) (eo : d.eo = false) (cc : d.ccs = []) (z : d.hi 0 = false) (builtLane : d.builtLane.isSome = true) (ok : ∀ c, (d.sel c).P.Ok) (o : d.o = opsQuadK 1 pk pk p12C)
  one : d.H.hs = hQuad d.P false true (h false).1 (h false).2.1 (h false).2.2 ∧ d.P.dH - d.P.lgE ≤ 24
  two : ∀ u ∈ d.up, 0 < u.1 ∧ u.2.1 = (d.P, d.H) ∧ upP d.P u.2.2.1 = u.2.2.1 ∧ u.2.2.2.hs = hQuad u.2.2.1 false true (h true).1 (h true).2.1 (h true).2.2 ∧ u.2.2.2.hs.start = d.H.hs.start
  vt : ∀ c, (d.sel c).P.vt = .empty
theorem built_conf {d : Dial} {as p b pk h} (D : Dq d pk h) (r : kn as "r" < 2 ^ 32) :
    Built (confOf d as p) (xOf (confOf d as p) b) pk h := by
  obtain ⟨off, eo, cc, z, hasLane, ok, o, one, two, vt⟩ := D; have n : ChainCircuits.NumInj d.o := o ▸ opsQuad_num _ _ _ _
  have m : ∀ x ∈ (confOf d as p).tb.rows, x.r < 2 ^ 32 ∧ x.d = kn as "dq" 4 ∧ AuOk (setup _ (xOf (confOf d as p) b)) x (d.sp != 0) := fun x m => by
    simp only [confOf, tabOf, mem_map] at m; obtain ⟨⟨y, i⟩, m, rfl⟩ := m; obtain ⟨c, -, rfl⟩ := mem_map.1 (fst_mem_of_mem_zipIdx m)
    have : (if kn as "r" == 0 then 3 else kn as "r") < 2 ^ 32 := by split; decide; exact r
    clear m; generalize (!d.eo && _) = q; rw [eo, Dial.cc, cc]; generalize d.sp = s
    cases s; cases q; exact ⟨this, rfl, Or.inl rfl⟩; exact ⟨this, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩; exact ⟨this, rfl, rfl⟩
  have e : ∃ x l, (confOf d as p).tb.rows = x :: l := by simp only [confOf, tabOf]; cases d.up.isSome <;> exact ⟨_, _, rfl⟩
  obtain ⟨x, l, e⟩ := e; have b0 : (xOf (confOf d as p) b).b0 = x := by simp only [xOf, e]; rfl
  have f := fit_conf (as := as) (p := p) (X := xOf (confOf d as p) b) off
  refine ⟨⟨hasLane, n, ok, f, ?_⟩, o, one, two, vt, fun n => ?_⟩
  · have := f 0; rw [z] at this; refine .trans (congrArg _ ?_) this
    have : OnceLinks.row (setup (confOf d as p) (xOf (confOf d as p) b)) 0 = 0 := countP_eq_zero.2 fun a u => by
      obtain ⟨y, v, rfl⟩ := mem_map.1 u; rw [Dial.hi, show d.up = some y from Option.mem_toList.1 v] at z; simpa using z
    rw [OnceLinks.br, this, b0]; show x = getD (confOf d as p).tb.rows 0 _; rw [e]; rfl
  · have : OnceLinks.br (setup (confOf d as p) (xOf (confOf d as p) b)) n ∈ (confOf d as p).tb.rows := by
      rw [OnceLinks.br, getD_eq_getElem?_getD]; cases g : (confOf d as p).tb.rows[OnceLinks.row (setup (confOf d as p) (xOf (confOf d as p) b)) n]?; exact (show (xOf (confOf d as p) b).b0 ∈ _ from b0 ▸ e ▸ .head _); exact mem_of_getElem? g
    exact ⟨(m _ this).1, (m _ this).2.1.trans (b0 ▸ (m x (e ▸ .head _)).2.1.symm), (m _ this).2.2⟩
def PY (c : Bool) : Par := { C := cond c 8 4, lgE := 4, L := 2, lag := 0, dI := 16, dH := 28, maxN := 500, branch := cond c 2 1, own := false }
def histDials (c : Bool) : Nat × Nat × Nat := (3, cond c 8 4, 96)
def dQuad (u sp : Nat) := dialQuad PY histDials (u + 1) sp ⟨[(1, [(vsN 2, true)]), (2, [(vsN 2, true)])], psN 8 2, 8⟩
theorem builtQuad (u sp as p b) (r : kn as "r" < 2 ^ 32) : Built (confOf (dQuad u sp) as p) (xOf (confOf (dQuad u sp) as p) b) ((PY false).chid 1) histDials :=
  built_conf ⟨rfl, rfl, rfl, by simp [dQuad, dialQuad, Dial.hi], rfl, (fun c => by cases c <;> (first | show (PY false).Ok | show (PY true).Ok) <;> exact ⟨fun _ => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩), rfl, ⟨rfl, (by decide : 28 - 4 ≤ 24)⟩,
    (by rintro _ ⟨⟩; exact ⟨Nat.succ_pos _, rfl, rfl, rfl, (by decide : (hQuad (PY true) false true 3 8 96).start = (hQuad (PY false) false true 3 4 96).start)⟩), fun c => by cases c <;> rfl⟩ r
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.builtQuad
