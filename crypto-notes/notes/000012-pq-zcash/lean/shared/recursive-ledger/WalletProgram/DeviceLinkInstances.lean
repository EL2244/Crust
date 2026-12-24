import WalletProgram.StandardPrimitives
import WalletProgram.KeyPhaseAnswers
import WalletProgram.BuiltAnswers
/-! Fits on both specified rows: the device issues the card of each account, shows an address for that card under its tag, and signs a payment from a transparent coin. -/
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
variable [Prims] (cf : Conf) (X : Xt) (st : Bool)
/-- request q gets reply y from the device of seed s, and the two fit the ask and the answer r of SingleDevice.device -/
def Fitted (s : W) (q : (linkK cf X st).prog.Req) (co : W) (y : (linkK cf X st).prog.Rep × HushGames.Sigs W) : Prop :=
  ∃ pg r, (linkK cf X st).prog.dev s q co = some (pg, y) ∧ dv (setup cf X) (occK cf X st s q) s (askK cf X st q co) = some (pg.1, r) ∧ Fits (S := setup cf X) (linkK cf X st).prog q (askK cf X st q co).2 y r
/-- the card leaves in the reply; the request to show carries it -/
def Both (s : W) (i : Nat) (co : W) : Prop := let d := cd1 (setup cf X) s i
  Fitted cf X st s (none, .one i) co (.card d, []) ∧ (linkK cf X st).prog.gave (.card d) = [d.en] ∧
  ∃ h, Fitted cf X st s (none, .shw d h) co (.shown, []) ∧ (askK cf X st (none, .shw d h) co).2.card = some (d.c, d.en) ∧ d.c.n < 256 ∧ d.c.place < 256
/-- a press on section z, with a signature in the reply -/
def Signs (s : W) (i : Nat) (z : FixedLane.Sc) (co : W) : Prop := let d := cd1 (setup cf X) s i
  ∃ y, Fitted cf X st s (none, .press .z ⟨d.c, d.en, d.k.zk, none, [], some z, 1, []⟩) co y ∧ y.2 ≠ []
variable {cf X}
theorem fitted_of {pk h} (r : Set cf X pk h) {s q co pg y} (e : (linkK cf X st).prog.dev s q co = some (pg, y)) : Fitted cf X st s q co y := let ⟨a, b⟩ := (specK r.off).dev e; ⟨_, a, e, b⟩
theorem signs_of {pk h} (r : Set cf X pk h) (s co) {i} (l : i < 8) {a p t} {n v} (b : FixedLane.cz.branch 1 = (br0 cf).toNat) (dg : (TransparentLane.Sec.dig FixedLane.cz ⟨n, 41, 0, [a], [p]⟩).isSome)
    (e : n = p.v + v ∧ unL ⟨n, 41, 0, [a], [p]⟩ = t) (f : cf.m * t ≤ v ∧ v ≤ 4 * (cf.m * t)) : Signs cf X st s i ⟨n, 41, 0, [a], [p]⟩ co := by
  have O := r.dok; have l : i < cf.tb.cap := r.cap ▸ l; have tb := at0 O none; obtain ⟨m1, -⟩ := made1 O (s := s) tb l; obtain ⟨rfl, e⟩ := e
  let x := ac1 (setup cf X) s i; let q : SingleDevice.Lq := ⟨1, ⟨p.v + v, 41, 0, [a], [p]⟩, [], some x.tx, [0], (enc co).toList.take 16⟩
  obtain ⟨g, ps, ls, d, ft, -⟩ := dev_live O.ok (okAcct O (s := s) l).1 rfl (occ := occ (cf.for none 0) (sdK cf X s) []) (A := .lane _ _ q) tb m1.1 0 (by
    rintro _ ⟨⟩; exact ⟨⟨nofun, rfl, rfl, rfl, len16 _, by simp [q], Nat.le_refl _, dg, by simp [q], ⟨by simp [q, Lane.vO]; omega, by decide, .inl (Int.le_refl _)⟩, Nat.le_trans (by simp [q]) (Nat.le_add_left ..)⟩, b⟩) _ rfl (.inl ⟨_, rfl, rfl⟩)
  have k : Rq.ask (cf.for none 0) ⟨x.c, x.c.tag cf.d.o X.b0.d (sd (setup cf X) s), x.zk, none, [], some q.x, 1, []⟩ co = some (br0 (cf.for none 0), .lane x.c (x.c.tag cf.d.o X.b0.d (sd (setup cf X) s)) q) := by
    simp only [Rq.ask, b, UInt64.ofNat_toNat, Option.map_some, Option.filter_some]; rw [ite_eq_left (by simpa [q, e, secFee, Lane.vO, Conf.for] using f)]; rfl
  have j : dPress (cf.for none 0) (sdK cf X s) ⟨_, _, _, none, [], some q.x, 1, []⟩ co = some ((g, []), _) := Option.bind_eq_some_iff.2 ⟨(g, .sigs ps ls), Option.bind_eq_some_iff.2 ⟨_, k, Option.filter_eq_some_iff.2 ⟨d, ft⟩⟩, rfl⟩
  refine ⟨_, fitted_of st r (congrArg (Option.map _) j), ?_⟩; clear j ft k
  replace d := Option.bind_eq_some_iff.1 d; obtain ⟨_, -, u⟩ := d; replace u := Option.map_eq_some_iff.1 (by dsimp only at u; exact u); obtain ⟨w, u, y⟩ := u; cases y
  replace u := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 u).1; obtain ⟨_, -, u⟩ := u; replace u := (Option.filter_eq_some_iff.1 u).1
  simp [TransparentLane.devLane, q, Option.bind_eq_some_iff] at u; obtain ⟨-, _, -, _, u, rfl⟩ := u
  simp [sigsK, sgOf, txOf, q, u]
theorem both_of {pk h} (r : Set cf X pk h) (s co) {i} (l : i < 8) : Both cf X st s i co := by
  have O := r.dok; have l : i < cf.tb.cap := r.cap ▸ l
  obtain ⟨y, u, -⟩ := dOne_eq O r.dq (g := none) (s := s) l; have tb := at0 O none; obtain ⟨m1, m2, m3⟩ := made1 O (s := s) tb l
  have v := ((SingleDevice.ans_show (c := FixedLane.cz) (occ := occ (cf.for none 0) (sdK cf X s) []) tb m1 m2 m3).2.2.1 (2 ^ 96) (by decide))
  obtain ⟨g, v⟩ := Option.isSome_iff_exists.1 (show (dShw (cf.for none 0) (sdK cf X s) (cd1 (setup cf X) s i) ⟨2, br0 (cf.for none 0), 2 ^ 96⟩).isSome from Option.isSome_map.trans v)
  exact ⟨fitted_of st r (q := (none, .one i)) (congrArg (Option.map _) u), rfl, ⟨2, br0 (cf.for none 0), 2 ^ 96⟩, fitted_of st r (q := (none, .shw _ _)) (congrArg (Option.map _) v), rfl, show 1 < 256 by decide, show 0 < 256 by decide⟩
end WalletNet.PlanLaws
namespace WalletNet.Standard
open PlanLaws LedgerRules LedgerRules.ChainCircuits
attribute [local instance] prims
theorem fits_rowB (b st s co) : ∀ i < 8, let cf := confOf (dial rowB) rowB 0; Both cf (xOf cf b) st s i co := fun _ => both_of st (set_start okB.1 (ek_ok _)) s co
theorem fits_rowA (b st s co) : ∀ i < 8, let cf := confOf (dial rowA) rowA 0; Both cf (xOf cf b) st s i co := fun _ => both_of st (set_start okA.1 (ek_ok _)) s co
/-- coin 5 pays 1,000,000 to a transparent address, at a fee of 50,000 -/
def sec : FixedLane.Sc := ⟨1050000, 41, 0, [⟨5, 0, ⟨1, 0, 0⟩, [], [⟨[], 1, 0, []⟩]⟩], [⟨0, 1000000, 2, 3⟩]⟩
theorem sec_dig_of {c : TransparentLane.Cf W4 Bytes} {H} (h : c.P.h = TransparentLane.hB H fun _ => true) (n : c.P.num = id) : (sec.dig c).isSome := by
  have : 2 < 2 ^ 256 ∧ 3 < 2 ^ 256 ∧ 5 < 2 ^ 256 ∧ 41 < 2 ^ 256 ∧ 1000000 < 2 ^ 256 ∧ 1050000 < 2 ^ 256 := by decide
  simp [this, h, n, sec, TransparentLane.Sec.dig, Lane.hMu, Lane.muOf, Lane.hAll, Lane.hOut, TransparentLane.hB, W4.toNat_lt, -Nat.reducePow]
theorem sec_dig : (sec.dig FixedLane.cz).isSome := sec_dig_of (H := FixedLane.prim.H) rfl rfl
open TransparentLane in
theorem sec_units : unL sec = 5 := by
  simp [unL, sec, TransparentLane.secC, inC, triC, outC, pathC, Codec.map, Codec.prod, Codec.list, Codec.dep, Codec.rep, Codec.guard, Codec.le, Codec.byte, Codec.length_toLE, Relay.units, Relay.up, -List.reduceReplicate]
theorem dials : ∀ a ∈ [rowB, rowA], let cf := confOf (dial a) a 0; 1 = (br0 cf).toNat ∧ cf.m = 10000 := by decide +kernel
theorem signs_rowB (b st s co) : ∀ i < 8, let cf := confOf (dial rowB) rowB 0; Signs cf (xOf cf b) st s i sec co := fun _ l => have d := dials _ (.head _)
  signs_of st (set_start okB.1 (ek_ok _)) s co l (v := 50000) d.1 sec_dig ⟨rfl, sec_units⟩ (by rw [d.2]; decide)
theorem signs_rowA (b st s co) : ∀ i < 8, let cf := confOf (dial rowA) rowA 0; Signs cf (xOf cf b) st s i sec co := fun _ l => have d := dials _ (.tail _ (.head _))
  signs_of st (set_start okA.1 (ek_ok _)) s co l (v := 50000) d.1 sec_dig ⟨rfl, sec_units⟩ (by rw [d.2]; decide)
end WalletNet.Standard
#print axioms WalletNet.Standard.fits_rowB
#print axioms WalletNet.Standard.fits_rowA
#print axioms WalletNet.Standard.signs_rowB
#print axioms WalletNet.Standard.signs_rowA
