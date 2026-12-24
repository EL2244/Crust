import SharedAccounts.GateNamesCaps
import SharedAccounts.FoundingExample
import LedgerRules.EntryPerCellMemo
/-! The gate run in the kernel: seed 11 pairs, joins, founds, shows and signs by the name 70; seed 21 holds a single account. Deletions 135, 125, 74, 149, 151, 152. The toy base part: a press, or a Show (some dt; dated if dt). -/
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List
set_option maxRecDepth 100000
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Card
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Hd
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Body
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Row
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Link
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Pos
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.VPub
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.SPub
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Fact
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.LWit
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.VWit
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.SWit
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Wit
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Note
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Act
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Cell
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.Cond
deriving instance Lean.ToExpr for LedgerRules.ChainCircuits.SReq
def memoX (v : Nat) : PS Nat := ⟨v, 1, 2, 1, fun s => [o.H 900 [s.1, s.2]], fun _ => true, fun e m => ([m], o.H 901 (m :: e)), fun s c => o.H 901 (c ++ [o.H 900 [s.1, s.2]]), Nat.xor, id, fun _ _ => true⟩
def cd21 : Card Nat × Nat := eval% (enrol1 o P0 KL 2 21 0).getD (⟨true, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0)
def b0 (n : U) : Branch Nat := { par := { P0 with branch := n }, au := .recSig, r := 3, tmax := 3, cc := false, shares := false, memo := [(.inl (memoX 1), true)], pin := n.toNat, d := 2 }
def baseDev (sd : Nat) : BaseDev Nat := ⟨Card Nat × Nat × SReq Nat × Option Bool, Unit, List (Nat × Nat) × Nat, fun a => some (a.1, a.2.1), fun a => some a.2.2.1, fun _ => false, (·.2.2.2 == some true), (·.2),
  fun _ _ _ a => if a.2.2.2.isSome then some ([], o.H 77 [a.1.vr]) else (press o P0 2 sd chkO a.1 a.2.1 none a.2.2.1).map (·.2.2, 0), (·.1), fun _ => []⟩
/-- j2: a second row -/
def E (sd : Nat) (off : Nat := 0) (j2 : Bool := false) : Firm Nat := ⟨baseDev sd, ⟨b0 1 :: if j2 then [b0 2] else [], memoX 2, 8⟩, fun _ => KL, XT, xm, 250, HS,
  List Nat × List Nat, fun _ _ => chkO, fun b h => h.n.toNat ≤ b.par.C * h.As.length, fun l => if l = 0 then 1 else l % 256, (· == off)⟩
structure G where
  s : Sc
  J : Jn Nat
  f : Fp Nat
  q : SReq Nat
def g0 : Option G := do
  let s ← (scene 0 9).bind Sc.sweep; let f := (← txData).1
  pure ⟨s, (← s.js.head?).2, { f with q.hd.till := 9 }, (← s.Lg.head?).1.q⟩
variable (g : G)
def tx (nm : Nat) := [nm, 69]
def G.join := gateRelease o (E 11) 11 { kind := 9, who := some (false, 70), words := [g.s.x.avk o 2 11, 2, 3, 71, 72] } 1 (.join g.J (tx0.set 4 0))
def G.found (cap : Int := 10) := gateRelease o (E 11) 11 { kind := 7, who := some (false, 70), cap, till := 9 } 1 (.found g.f.q g.f.b g.f.nk ([], []))
def G.foundAt (off : Nat) (br : U) := gateRelease o (E 11 off true) 11 { kind := 7, who := some (false, 70), cap := 10, till := 9 } br (.found g.f.q g.f.b g.f.nk ([], []))
def G.shw (off nm : Nat) := gateRelease o (E 11 off) 11 { kind := 2, who := some (false, nm) } 1 (.shw g.s.x g.s.en (tx nm) 1 2 15 g.s.vf g.s.mk0 0 g.s.pt)
def G.sign (off nm : Nat) := gateRelease o (E 11 off) 11 { kind := 0, who := some (false, nm), base := some () } 1 (.base (g.s.x, g.s.en, g.q, none) (tx nm))
/-- DELETIONS. name: under an act that names 99 the card named 70 shows and signs. row: F is signed under the row of another branch. Also: wrong kind, cap. -/
theorem del_gate : g0.any (fun g => (g.shw 0 99).isNone && (g.shw 135 99).isSome && (g.sign 0 99).isNone && (g.sign 135 99).any (·.pool.length == 1) &&
    (g.foundAt 0 2).isNone && (g.foundAt 125 2).any (·.pool.length == 1) && (g.found 9).isNone &&
    (gateRelease o (E 11) 11 { kind := 6 } 1 .all).isNone && (gateRelease o (E 11) 11 { kind := 11 } 1 .all).isSome &&
    (gateRelease o (E 21) 21 { kind := 2, who := some (true, 0) } 1 (.shwCard cd21.1 cd21.2 4 1 9)).isSome) = true := by decide +kernel
def pair (off nm last : Nat) := gateRelease o (E 11 off) 11 { kind := 6, who := some (false, nm) } 1 (.pair lab [nm, 69, 71, last])
def isPart {off} : Rep (E 11 off) → Bool | .pair _ _ _ p _ => p == partOf o (findKey o 11) (nu o lab) | _ => false
/-- a Join on any text, the act holding the word drawn -/
def G.joinT (off : Nat) (t : List Nat) := gateRelease o (E 11 off) 11 { kind := 9, who := some (false, 70), words := ((g.J.withText o 11 XT t).card o P0 KL 2 11).avk o 2 11 :: 2 :: 3 :: XT.terms t } 1 (.join g.J t)
def G.dt (bad : Nat) : Dt Nat := ⟨1, g.s.vf + bad, g.s.mk0, 0, g.s.pt⟩
def G.mint (off : Nat) (t : Option (Dt Nat)) (dt := true) (junk := 0) := gateRelease o (E 11 off) 11 { kind := 0, who := some (false, 70), base := some () } 1 (.base (g.s.x, g.s.en + junk, g.q, some dt) (tx 70) t)
def see (off d : Nat) (h : Hd Nat) := gateRelease o (E d off) d { kind := 12, who := some (false, 70) } 1 (.see h)
/-- a seal by a stranger who holds seed 12's part: its own key stands at place 1 -/
def G.fake : Option (Hd Nat) := (opn o 2 xm (findKey o 12) g.f.q.hd).map fun u => let u := { u with lv := u.lv.set 1 (leafOf o KL 14 lab) }; let A := g.f.q.hd.As.getLastD 0
  { g.f.q.hd with memo := 42 :: sealOf o xm A u g.J.cs ++ sealTx o xm A u tx0 }
/-- INSTANCES and DELETIONS. Pair: under the name 99 the part of the group named 70 leaves (check 135); a single's terms are refused. Join: no lane gives lz = 0; a lane threshold below t, a key twice (check 74).
    Dated Show: no path, a false opening (check 152). Undated Show: no path, the tag (check 151). See: the false seal is taken (check 149). -/
theorem del_name : g0.any (fun g => ((pair 0 70 72).any isPart && (pair 0 99 72).isNone && (pair 135 99 72).any isPart && (pair 0 70 1).isNone) &&
    ((g.joinT 0 (tx 70)).any (·.tags.map (·.1.lz) == [0]) && [tx0.set 2 70, tx0.set 6 82].all fun t => (g.joinT 0 t).isNone && (g.joinT 74 t).isSome) &&
    ((g.mint 0 (some (g.dt 0))).isSome && [none, some (g.dt 1)].all fun t => (g.mint 0 t).isNone && (g.mint 152 t).isSome) &&
    ((g.mint 0 none false).isSome && (g.mint 0 none false 1).isNone && (g.mint 151 none false 1).isSome) &&
    ((see 0 12 g.f.q.hd).isSome && g.fake.any fun h => (see 0 12 h).isNone && (see 149 12 h).isSome)) = true := by decide +kernel
def G.J' := g.J.withText o 11 XT (tx0.set 4 0)
def G.D : List (Call Nat) := (devC NS.sc (g.s.x.avk o 2 11) g.q ++ cardC o 2 11 g.s.x) ++ ((opn o 2 xm (findKey o 11) g.f.q.hd).toList.flatMap (Fp.calls FF 2 KL ⟨0, 11, g.f.q, g.f.b, g.f.nk⟩) ++
  (jnC o P0 2 (g.J'.fill o P0 KL 11) ++ [nmC o 70 69]))
def tb : BT Nat := eval% (g0.map fun g => BT.of kk g.D).getD .nil
def G.ok : Bool := tb.ok kk g.D && (g.join.any (·.tags == [(g.s.x, g.s.en)]) && g.found.any (·.pool.length == 1) && (g.shw 0 70).isSome && (g.sign 0 70).any (·.pool.length == 1)) &&
  (Small g.s.x && (opn o 2 xm (findKey o 11) g.f.q.hd).all (fun u => Small (u.card o KL 2 11)) &&
  g.J'.card o P0 KL 2 11 == g.s.x && g.J.text 11 XT (tx0.set 4 0) == tx0 && g.s.x.tag o 2 11 == g.s.en)
theorem g0_ok : g0.any G.ok = true := by decide +kernel
theorem law (sd) : Law o (E sd).O (E sd).T sd := fun _ _ _ a _ h _ => by
  obtain ⟨k, en, q, _ | _⟩ := a
  · obtain ⟨⟨dp, kp, _⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨.inr ⟨_, _, _, rfl, rfl, b0 1, .head _, b0 1, .head _, chkO, none, dp, kp, h1⟩, nofun⟩
  · cases h; exact ⟨.inl rfl, nofun⟩
theorem rows (sd) : Rows FF 3 2 KL (E sd) fun _ => 0 := fun _ m => by cases mem_singleton.1 m; exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
attribute [local irreducible] mix gateRelease
/-- INSTANCE: gate_sigs on a found press and a base press by name, each with one signature; gate_tags on the join; name_same on the show -/
theorem inst_gate : ∃ g, g0 = some g ∧ Cx o P0 g.D ∧ (∀ l ∈ [g.found.map (·.pool), (g.sign 0 70).map (·.pool)], ∃ ps, l = some ps ∧ ps.length = 1 ∧
    ((∃ p : Pr Nat, p.Any o P0 g.D 2 ps) ∨ ∃ f : Fp Nat, f.Ok FF g.D 2 xm KL ps)) ∧ Iss o P0 g.D 3 2 KL 11 g.s.x ∧ g.s.x.lz = XT.dig o tx0 := by
  obtain ⟨g, e, h⟩ := (Option.any_eq_true _ _).mp g0_ok
  simp only [G.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.any_eq_true, Option.all_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨n, ⟨⟨⟨yj, j, tj⟩, yf, f, lf⟩, ys, s⟩, yo, p, lo⟩, ⟨⟨⟨s1, s3⟩, ec⟩, et⟩, tg⟩ := h
  have c : Cx o P0 g.D := ⟨BT.nc n, kk.num, P0_ok⟩
  obtain ⟨d1, d2⟩ := append_subset.1 (Subset.refl g.D); obtain ⟨d2, d5⟩ := append_subset.1 d2
  obtain ⟨d5, d6⟩ := append_subset.1 d5; obtain ⟨d0, d1⟩ := append_subset.1 d1
  have w : ∀ {sd} {y : Rep (E sd)} {A B : _ → Prop}, y.pool.length = 1 → (y.pool = [] ∨ (∃ p : Pr Nat, A p ∧ p.Any o P0 g.D 2 y.pool) ∨ ∃ f : Fp Nat, B f ∧ f.Ok FF g.D 2 (E sd).m KL y.pool) →
      (∃ p : Pr Nat, p.Any o P0 g.D 2 y.pool) ∨ ∃ f : Fp Nat, f.Ok FF g.D 2 xm KL y.pool := fun l h =>
    (h.resolve_left fun q => by rw [q] at l; cases l).imp (fun ⟨p, _, a⟩ => ⟨p, a⟩) fun ⟨p, _, a⟩ => ⟨p, a⟩
  have jl : Listed FF g.D 2 KL 11 (fun _ => 0) (.join g.J (tx0.set 4 0) : GateAsk (E 11)) := fun _ _ => ⟨(show g.J'.card o P0 KL 2 11 = _ from ec) ▸ d1, (show g.J'.card o P0 KL 2 11 = _ from ec) ▸ s1, d5⟩
  obtain ⟨x, rfl, _⟩ := gate_join (rows 11) P0_ok j
  cases (cons.inj tj).1
  refine ⟨g, e, c, forall_mem_cons.2 ⟨⟨_, f ▸ rfl, lf, w lf (gate_sigs c (law 11) (rows 11) f fun _ _ u q => ⟨fun _ a => d2 (mem_flatMap.2 ⟨u, Option.mem_toList.2 q, a⟩), s3 u q⟩)⟩,
    forall_mem_cons.2 ⟨⟨_, p ▸ rfl, lo, w lo (gate_sigs c (law 11) (rows 11) p fun _ _ _ _ _ a b => by cases a; cases b; exact ⟨d0, d1, s1⟩)⟩, nofun⟩⟩,
    (gate_tags c (law 11) (rows 11) j jl (.head _) fun q => by rw [← ec] at q; cases q).2,
    et ▸ (name_same c rfl (rows 11) j s rfl tg ⟨d1, s1⟩ ⟨d1, s1⟩ (c.nmInj (d6 (.head _)) (d6 (.head _)) fun _ => rfl)).2.1⟩
end LedgerRules.Safe.GateInstances
#print axioms LedgerRules.Safe.GateInstances.del_gate
#print axioms LedgerRules.Safe.GateInstances.inst_gate
#print axioms LedgerRules.Safe.GateInstances.del_name
