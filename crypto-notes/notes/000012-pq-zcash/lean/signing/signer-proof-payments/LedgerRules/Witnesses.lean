import RecursiveGate.ChainAcceptedRecords
import LedgerRules.SupplyReadsNoRow
/-! What the hypotheses of the ledger theorems come to on the test network, and chains that their conclusions refuse. -/
set_option maxRecDepth 100000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.BackendDecider CompiledCircuits.PaymentCircuits List
/-- the test network -/
def testNet : CompiledCircuits.Cfg := { net := 1, C := 4, lgE := 12, L := 0, lag := 511, dI := 25, room := 65536, dH := 32, maxN := 4095, pid := 0, branch := 1, one := 1, D := 0, pend := 0, own := 0, win := 2, age := 0, dv := 3, two := 0, K := 16384, dQuad := 13, m := 8, ts := 1, r := 16, d := 4, sc := 3 }
/-- It is the network of forgery_pin. -/
theorem testNet_id : testNet.nt = 1 ∧ testNet.chid = BlakeRowVerifier.chid := by decide +kernel
-- The key proof's program holds this network's constants, so the test that rowU makes of it fails on other networks.
#guard [1, 0, 2].map (fun n => let c := { testNet with net := n }; BlakeRowVerifier.eb64.checkB 332 (tagCv c.nt c.chid 201) (tagCv c.nt c.chid 202)) == [true, false, false]
/-- The service proof's verifier holds one too: svOk fails on networks 0 and 2, and on another chain of network 1, whatever the files are. -/
theorem svOk_pin : cE testNet 9 = ChildRows.KA0 ∧ ∀ c ∈ [{ testNet with net := 0 }, { testNet with net := 2 }, { testNet with pid := 1 }], ∀ z sv, svOk c z sv = false := by
  have e : ∀ c z sv, cE c 9 ≠ ChildRows.KA0 → svOk c z sv = false := fun c z sv n => Bool.and_eq_false_iff.2 (.inr (decide_eq_false fun o => n o.2.2.1))
  exact ⟨by decide +kernel, fun c m z sv => e c z sv (by revert c; decide +kernel)⟩
variable {σ τ ρ : Type} (a : Ln3 σ τ ρ) (p : TowerProofs.Rows.D) (X M : PS W4)
/-- one branch from height 0, with the registry key p; the rest of a is not read -/
def testRow : Ln3 σ τ ρ := (0, { a.2.1 with c := testNet, pin := p, cap := 4095 }, a.2.2)
/-- the memo format X, at sizes that the table accepts -/
def testEx (_ : TowerProofs.Rows.D) : Ex := ⟨.e, 16, false, false, [(.inl { X with ver := 2, len := 49, g := 8, t := 4 }, true)]⟩
/-- The table of branches passes its check, for every registry key. -/
theorem uTab_test : uTab (testRow a p) [] (testEx X) { M with ver := 1 } 8 1025 {} = true := by
  simp only [uTab, rowsOk, tabOk, exOk, tableOf, Table.ok, Table.live, Table.dev, Table.tab, Rw.br, Branch.ok, Branch.row, Branch.base, toBranch, testRow, testEx, cfg, rw, idx, DefaultFormat.all,
    map_cons, map_nil, all_cons, all_nil, flatMap_cons, flatMap_nil, append_nil, nodup_singleton, isEmpty_cons, Sum.isLeft, forall_mem_singleton, countP_nil, getD_cons_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, reduceCtorEq, or_true, if_true, and_true, true_and]
  dsimp only [Vs.s, PS.wide]
  and_intros <;> decide +kernel
/-- Its row has the specification's caps on the cycle: a block passes them exactly when it has at most 32 stamps of at most 4,095 groups. -/
theorem caps_test (t) (k : Blk W4) : (brAt (testRow a p) [] (testEx X) t).takes k = true ↔ k.length ≤ 32 ∧ ∀ s ∈ k, (s.map (·.1.As.length)).sum ≤ 4095 := by
  have e : brAt (testRow a p) [] (testEx X) t = (testRow a p).2.1.br (testEx X) := by simp only [brAt, rw, idx, countP_nil, getD_cons_zero]
  rw [e, Branch.takes, Bool.and_eq_true, all_eq_true]; exact and_congr decide_eq_true_iff (forall₂_congr fun _ _ => decide_eq_true_iff)
/-- Every row of a table that passes the check admits 32 stamps a block. -/
theorem uTab_stamps {b : Ln3 σ τ ρ} {l ex m cap cbLn L} (o : uTab b l ex m cap cbLn L = true) (t) : (brAt b l ex t).nst = 32 :=
  if_pos (.inr (rows_at (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).1 t).2.2.2.1)
/-- So the mechanical check of recU_chainO comes to three checks of the 15 circuit files, -/
theorem allU_test {z ct sv ad} (h1 : rowU testNet z ct (rgU p) = true) (h2 : svOk testNet z sv = true) (h3 : RecursiveGate.NodeGate.gateU testNet z ct ad (rgU p) = true) :
    allU (testRow a p) [] (testEx X) { M with ver := 1 } 8 1025 {} (fun _ => z) (fun _ => ct) (fun _ => sv) (fun _ => ad) = true := by
  simp only [allU, uRows, uTab_test, all_cons, all_nil, Bool.and_true, Bool.true_and, Bool.and_eq_true]; exact ⟨⟨h1, h2⟩, h3⟩
attribute [local irreducible] AllK AllSK uRows svOk tabOk in
/-- and the empty log is good for history and service proofs whenever that check passes. -/
theorem logs_good {b : Ln3 σ τ ρ} {l ex m cap cbLn L z ct sv ad} (o : allU b l ex m cap cbLn L z ct sv ad = true) : AllK (cfg b l 0).chid ∅ ∧ AllSK (cfg b l 0).chid ∅ := by
  obtain ⟨_, a⟩ := recU_all (Bool.and_eq_true_iff.1 o).1; unfold AllUReg at a
  have e : ∀ {R : Lg → Prop} {x y : ℝ}, TowerProofs.ChildLayoutSteps.bun.ideal.Rare (¬ R ·) ∅ 0 (x * ((0 : ℕ) * y + 1 / 2 * (0 : ℕ) ^ 2 / 2 ^ 256)) → R ∅ := fun h => by_contra fun n => by
    have := h Unit (.ret ()) fun _ => le_rfl
    rw [TowerProofs.Ideal.PrC_empty, ← TowerProofs.SqueezeOracle.Pr_eq (i := inferInstance)] at this
    simp [TowerProofs.Ideal.Ever, n, TowerProofs.pr] at this; linarith
  exact ⟨e (a.1 0 (Nat.zero_le _)), e (a.2.2.1 0 (Nat.zero_le _))⟩
#print axioms testNet_id
#print axioms svOk_pin
#print axioms caps_test
#print axioms uTab_stamps
#print axioms allU_test
#print axioms logs_good
end CompiledCircuits.Cfg
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {o : Ops W4} {P : Par} {Hs : Hist} {d J : Nat} {Row : W4 → W4 × W4 → Prop} {B : List (Call W4)} {ch : List (Blk W4 × List (Mt W4))}
/-- the note x is on the chain, and the body b shows one of its nullifiers -/
def Spent (o : Ops W4) (P : Par) (Hs : Hist) (J : Nat) (ch : List (Blk W4 × List (Mt W4))) (x : HN W4) (b : Body W4) : Prop :=
  x.2.cm o ∈ leafs o ch ∧ b ∈ bodies (ch.map (·.1)) ∧ ∃ g ∈ b.pairs, x.hit o P Hs J g = true
/-- at most the seats T of the account p have a key proof on f under a blinding of their key, and they are fewer than max(1, t) -/
def Short (o : Ops W4) (Row : W4 → W4 × W4 → Prop) (p : Quo W4) (f : W4) : Prop :=
  ∃ T : List Nat, T.length < max 1 p.t.toNat ∧ ∀ i k al, p.ks[i]? = some k → Row f (o.H 202 [al, k.2], al) → i ∈ T
theorem Short.not_met {p : Quo W4} {f} {Q : W4 × W4 → Prop} (s : Short o Row p f) (q : ∀ k, Q k → OpJ o Row B f k.2) : ¬ MetL p Q := by
  rintro ⟨l, n, e, t, m⟩; obtain ⟨T, u, v⟩ := s
  have := (n.subperm fun i x => have ⟨k, a, b⟩ := m i x; have ⟨al, c, _⟩ := q k b; v i k al a c).length_le
  have := length_pos_iff.2 e; omega
/-- THEFT IS REFUSED. SafeJ fails on every chain that spends a listed note with too few key proofs. -/
theorem Hon.SafeJ.refuses {h : Hon W4} {x b} (m : x ∈ h.notes) (s : Spent o P Hs J ch x.1 b) (t : Short o Row x.2 (labU o P b.toHd)) : ¬ h.SafeJ o P Hs d Row B ch J :=
  fun y => have ⟨g, u, v⟩ := s.2.2; t.not_met (B := B) (fun _ q => q.1) (y.2.1 x m s.1 b s.2.1 g u v)
/-- a block whose one payment creates the note x and shows its first nullifier -/
def spendOf (o : Ops W4) (P : Par) (Hs : Hist) (x : HN W4) (b : Body W4) : Body W4 := { b with pairs := [(x.nf o P Hs 0, .z)], cmF := x.2.cm o }
/-- Such chains exist: for every note and account there is one, with no key proof at all. -/
theorem theft_exists (x : HN W4 × Quo W4) (b : Body W4) : let y := spendOf o P Hs x.1 b
    Spent o P Hs (J + 1) [([[(y, 0, .z)]], [])] x.1 y ∧ Short o (fun _ _ => False) x.2 (labU o P y.toHd) :=
  ⟨⟨by simp [leafs, leavesM, Fam.mb, Blk.leaves, Body.leaves, spendOf], by simp [bodies], _, .head _, by simp [HN.hit, range_succ_eq_map]⟩, [], by simp, nofun⟩
/-- INFLATION IS REFUSED. SafeS fails on every chain whose pool holds less than one listed unspent note. -/
theorem Hon.SafeS.refuses {h : Hon W4} {x} (m : x ∈ h.notes) (l : x.1.2.cm o ∈ leafs o ch) (u : ∀ g ∈ pairsOf ch, x.1.hit o P Hs J g = false) (v : counter ch < x.1.2.v.toNat) : ¬ h.SafeS o P Hs ch J :=
  fun y => by have := y.short [x.1] (by simpa using ⟨_, m⟩) (by simp) (by simpa using ⟨l, fun a b => u (a, b)⟩); simp at this; omega
/-- Such a chain: one payment creates a note of value 1 from nothing. -/
theorem inflation_exists (x : HN W4) (v : x.2.v = 1) (b : Body W4) : let ch : List (Blk W4 × List (Mt W4)) := [([[({ b with pairs := [], cmF := x.2.cm o, vbal := 0, fee := 0 }, 0, .z)]], [])]
    x.2.cm o ∈ leafs o ch ∧ (∀ g ∈ pairsOf ch, x.hit o P Hs J g = false) ∧ counter ch < x.2.v.toNat :=
  ⟨by simp [leafs, leavesM, Fam.mb, Blk.leaves, Body.leaves], by simp [pairsOf, bodies], by rw [v]; exact (by decide : (0 : Int) < 1)⟩
theorem OrBreak.of_nc {W U β : Type} [DecidableEq W] {G : β → W} {enc H z} {C : List (Call W)} {us : List U} {f Q} (h : OrBreak G enc H z C us f Q) (n : NC H z (C ++ us.flatMap f)) : Q :=
  OrBad.of_nc (h.imp_right fun ⟨J, s, l, b, e, _⟩ => ⟨J, s, l, b, e, find_valid e⟩) n
variable {net chid β} {F : Fam o P Hs} {X} {G : β → W4} {enc}
attribute [local irreducible] OrBreak DevicePress.Screened clear1 clear2 stmtC DevicePress.devU in
open Fam DevicePress in
/-- EndD, the form with devices, refuses the same chains unless the calls that it lists collide. -/
theorem EndD.refuses {ρ A al} (E : SingleDevice.Box ρ) (nt : TransparentLane.Prim) (c : TransparentLane.Cf W4 Bytes) {x : HN W4 × Quo W4} {b} (la : Lawful o A) (ti : TiedBase F.boxed A d al) (k : x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au)
    (u : devU (R := TransparentLane.reads c) d F ch [x] [] [] ⊆ B) (n2 : NC o.H (zero o) (clear2 F ch ++ X.flatMap (cu2 F)))
    (n1 : NC o.H (zero o) (clear1 F ch ++ (stmtC (o := o) F.at' (fun _ => { two := true }) ch ++ B ++ (bodies (ch.map (·.1))).map fun b => (DomainTagNumber.msg, [b.m o P, (val o).n2 0 (.ofNat b.As.length)])) ++ X.flatMap (cu1 F)))
    (s : Spent o P Hs (P.x ch.length + 2) ch x.1 b) (t : Short o Row x.2 (labU o P b.toHd)) : ¬ EndD net chid d F ch Row B X G enc := by
  intro y; obtain ⟨g, p, q⟩ := s.2.2
  have y := y Empty (fun _ _ => False) ρ E nt c A (fun _ w => (w, w)) al [x] [] [] [] (fun e => e.elim) [] [] la ti (fun _ m => (not_mem_nil m).elim) (fun _ m => (not_mem_nil m).elim) (forall_mem_singleton.2 k) u (fun _ m => (not_mem_nil m).elim)
  exact t.not_met (B := B) (fun _ q => q.1) (((y.of_nc n2).of_nc n1).2 b s.2.1 x (.head _) s.1 g p q)
#print axioms EndD.refuses
#print axioms Hon.SafeJ.refuses
#print axioms theft_exists
#print axioms Hon.SafeS.refuses
#print axioms inflation_exists
end LedgerRules.Safe
/-! One theft on the test network, with the real hashes: no listed call breaks, so EndD is false. -/
namespace LedgerRules.Safe.Theft
open LedgerRules.ChainCircuits List CompiledCircuits CompiledCircuits.Cfg LedgerRules.RecursiveRows.RecursiveSoundness DevicePress
theorem nc_of {H : Nat → List W4 → W4} {z D} (h : let l := D.eraseDups.map fun a => H a.1 a.2; l.Nodup ∧ z ∉ l) : NC H z D :=
  ⟨fun _ a _ b => inj_on_of_nodup_map h.1 (mem_eraseDups.2 a) (mem_eraseDups.2 b), fun _ a e => h.2 (e ▸ mem_map_of_mem (mem_eraseDups.2 a))⟩
def w (n : Nat) : W4 := ⟨.ofNat n, 7, 0, 1⟩
theorem next : ∀ t : Nat, ((fun _ => testNet) 0).next ((fun _ => testNet) t) = true := fun _ => (by decide +kernel : testNet.next testNet = true)
def F := famQ (v := fun _ => testNet.dial) testNet.nt testNet.chid testNet.chid QuadByteHash.p12 4 (dials next)
abbrev o := opsQuadK testNet.nt testNet.chid testNet.chid QuadByteHash.p12
/-- an account with one seat and threshold 1, a note of value 1, and a block that creates and spends it -/
def pol : Quo W4 := ⟨1, [(w 1, w 2)], w 3⟩
def keys : PK W4 := ⟨pol.au o 4, w 4, w 5, w 6⟩
def x : HN W4 × Quo W4 := ((keys, ⟨keys.pk o testNet.P, w 7, w 8, 1⟩), pol)
def body : Body W4 := ⟨⟨1, [w 9], 0, 1, 0, 0, .z, []⟩, 0, [], 0, .z⟩
def ch : List (Blk W4 × List (Mt W4)) := [([[(spendOf o testNet.P (testNet.dial.h testNet.P) x.1 body, 0, .z)]], [])]
def lane : TransparentLane.Cf W4 Bytes := cfBr (primL 1 1) 0 [] fun _ => 1
def B : List (Call W4) := devU (R := TransparentLane.reads lane) 4 F ch [x] [] []
theorem theft_refused : ¬ DevicePress.EndD testNet.nt testNet.chid 4 F ch (fun _ _ => False) B [] QuadByteHash.p12 fun a => lanesQuad testNet.chid a.1 a.2 :=
  have t := theft_exists (J := testNet.P.x 1 + 1) x body
  EndD.refuses (A := ⟨[], ⟨1, 0, 0, 0, fun _ => [], fun _ => true, fun _ x => ([], x), fun x _ => x.1, fun x _ => x, fun _ => 0, fun _ _ => true⟩, 1⟩) (al := 1)
    ⟨1, .z, .z, fun _ => .z, fun _ => (false, 0), fun _ => .z, fun x => (x, x), fun _ _ _ _ _ => (), fun _ _ _ _ _ _ => (.z, ()), fun _ => true, fun _ _ _ _ _ _ => ()⟩ (primL 1 1) lane
    ⟨by decide, nofun, nofun⟩ nofun ⟨rfl, rfl⟩ (fun _ => id) (nc_of (by decide +kernel)) (nc_of (by decide +kernel)) t.1 t.2
#print axioms theft_refused
end LedgerRules.Safe.Theft
