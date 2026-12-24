import SeedRecovery.PlanForms
import SeedRecovery.LocalVerdicts
/-! Joined to the node with extra leaves: plans that stay spendable, and sending. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Ver Fam
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {B : Bs W β γ} {r : Ask W β γ} {au vr : W} {Au : Auth} {p : Plan W}
  {D : List (Call W)} {sig : Rows W} {fee n : Nat} {F : Fam o P Hs} {Sg : W × W → Prop} {ex : Nat → List W} {ch : List (Blk W × List (Mt W))} {ZB : List (List (WB W))}
/-- one input, at most one payee, voids -/
def ask1 (C : Nat) (x : Cr W) (y : Option (Pay W γ × U)) (till cap : U) (lane ck tau z R : W) (b : β) : Ask W β γ :=
  ⟨[.inp x.j x.nt :: (y.toList.map (fun y => .pay y.1 y.2) ++ replicate (C - 1 - y.toList.length) .void)], 0, till, x.nt.v - (y.map (·.2)).getD 0, cap, 0, lane, ck, tau, z, R, b⟩
theorem ask1_ok {y : Option (Pay W γ × U)} {x till cap lane ck tau z R b} (e : r = ask1 P.C x y till cap lane ck tau z R b) (C : X.C = P.C ∧ y.toList.length < P.C ∧ P.C ≤ P.maxN ∧ 12 + X.t + X.len < 65536)
    (g : ∀ u ∈ y, Good o P Hs X B r au vr u) (v : cap.toNat + UInt64.toNat ((y.map (·.2)).getD 0) ≤ x.nt.v.toNat) (t : X.fit P.branch till = true)
    (opn : ∀ q : SReq W, q.hd.lane = lane → q.hd.branch = P.branch → q.cells.length = 1 → (∀ x ∈ q.cells, x.rho = r.rho o P) → B.opn b q R = true) :
    r.ins = [(x.j, x.nt)] ∧ ((∀ y ∈ r.ins, y.2.pk = pkJ o P au vr y.1 ∧ y.2.v ≤ P.MAX) → AskOk o P Hs X B r au vr) := by
  have i : r.ins = [(x.j, x.nt)] := by subst e; cases y <;> simp [ask1, Ask.ins, Sl.inOf, filterMap_cons, filterMap_replicate]
  have w : r.w.toNat + UInt64.toNat ((y.map (·.2)).getD 0) = x.nt.v.toNat := by
    subst e; simp only [ask1]; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
  refine ⟨i, fun k => ⟨C.1, ?_, by subst e; simp only [ask1, length_singleton]; omega, k, ?_, .inl (e ▸ UInt64.zero_le), ?_, e ▸ t, ⟨e ▸ Nat.two_pow_pos _, fun _ => by simp [i]⟩,
    by subst e; exact opn⟩⟩
  · have := C.2.1; rw [show r.cells = _ from congrArg _ e]
    cases y <;> simp [ask1, Sl.payOf, filterMap_cons, filterMap_replicate] at this g ⊢ <;> first | omega | exact ⟨by omega, g⟩
  · rw [show r.cells = _ from congrArg _ e, show r.vbal = 0 from congrArg _ e]; cases y <;> simp [ask1, Sl.net, toInt] at w ⊢ <;> omega
  · have := (k (x.j, x.nt) (by simp [i])).2; rw [show r.cap = cap from congrArg _ e]; simp only [UInt64.le_iff_toNat_le] at *; omega
/-- on a chain that has the host's root, the host's leaves are there -/
theorem under_X (c : Cx o P D) {ls lv : List (List W)} (a : tree2C o (zero o) DomainTagNumber.nd P.dH P.dI ls ⊆ D) (b : tree2C o (zero o) DomainTagNumber.nd P.dH P.dI lv ⊆ D) (e : rt2 o P ls = rt2 o P lv)
    (s : ls.length ≤ 2 ^ P.dH) {l x} (m : l ∈ ls) (s' : l.length ≤ 2 ^ P.dI) (mx : x ∈ l) (nz : x ≠ zero o) : ∃ l ∈ lv, x ∈ l := by
  obtain ⟨i, li, rfl⟩ := getElem_of_mem m; obtain ⟨j, lj, rfl⟩ := getElem_of_mem mx
  have g := c.nc.same _ (append_subset.1 a).2 (append_subset.1 b).2 e i (by omega)
  have ta : treeC o (zero o) DomainTagNumber.nd P.dI ls[i] ⊆ D := fun _ u => a (mem_append_left _ (mem_flatMap.2 ⟨_, m, u⟩))
  simp only [getD_eq_getElem?_getD, getElem?_map, getElem?_eq_getElem li, Option.map_some, Option.getD_some] at g
  cases q : lv[i]? with
  | none => have := c.nc.same _ ta (ys := []) (by simp [treeC, ndC, tcalls_nil]) (by rw [g, q, AppendTrees.root_nil]; rfl) j (by omega); simp [lj, nz] at this
  | some l =>
    have := c.nc.same _ ta (fun _ u => b (mem_append_left _ (mem_flatMap.2 ⟨l, mem_of_getElem? q, u⟩))) (by rw [g, q]; rfl) j (by omega)
    exact ⟨l, mem_of_getElem? q, mem_of_getElem? (getD_some (by simpa [lj] using this) nz)⟩
variable (F Sg D ex ch ZB) in
/-- an accepted, witnessed chain (NodeIX.wit, linkX give it) -/
structure Nd : Prop where
  node : ∃ s, ChainS o P Hs F.sch (mbX o ex ch) s
  ok : F.OkX Sg D (leavesM (mbX o ex ch)) (viewsM o P (mbX o ex ch)) ZB.flatten (mkM o P ch) ex
  lay : Lay ZB
  eq : Safe.SeedWalletLaws.chOf ZB = blocks ch
  calls : clearX F ex ch ⊆ D
local notation "Q" => Fam.at' F (length ch)
local notation "HQ" => upH Hs (Fam.h F (length ch))
local notation "AR" => archS o P Hs (Fam.sch F) (mbX o ex ch)
variable (F ex ch r au vr p sig fee n) in
/-- a form exists and extends the chain, beside lx or any few native leaves -/
def Goes : Prop := ∃ y tab, Form (Hs := HQ) o Q r au vr (F.Au ch.length) p AR sig fee n y tab ∧
  ∀ ms : List W, ms.length ≤ (Q).maxN → ∃ s', ChainS o P Hs F.sch (([[y]], ms) :: mbX o ex ch) s'
variable (c : Cx o P D) (I : Nd D F Sg ex ch ZB)
include c I
theorem Nd.facts : Facts o P Hs D Sg (F.N 0).nfC (blocks ch) (insOfZ F ZB) := I.eq ▸ Safe.SeedWalletLaws.facts c I.ok.toOkY I.lay
/-- A plan made under the dials in force (branch), on ANY valid chain, with one old signature: open deadlines and cap, inputs under the anchor.
    It goes, at any fee to the cap, unless a mined bundle spends its coin, or spends an input under a signature of the account. -/
theorem stays {law} (m : Made o Q HQ X B r au vr Au p) (vD : formC (Hs := HQ) X r au vr p AR sig fee n (F.N ch.length).sc ⊆ D)
    (op : Open (o := o) (P := Q) (Hs := HQ) r au vr (F.Au ch.length) p AR sig fee n law) (nd : (r.ins.map (·.2.cm o)).Nodup)
    (ins : ∀ y ∈ r.ins, ∃ l ∈ (leavesM (mbX o ex ch)).take n, y.2.cm o ∈ l) : Goes r au vr p sig fee n F ex ch ∨ ∃ t i b, Safe.SeedWalletLaws.At (blocks ch) t i b ∧
      ((r.coin ≠ 0 ∧ b.coin = r.coin) ∨ ∃ y ∈ r.ins, y.2 ∈ insOfZ F ZB t i ∧ (y.2.pk = pkJ o P au vr y.1 → mkC o (pakV o au vr y.1) y.2 ⊆ D →
        ∃ g, Sg (au, g) ∧ ∀ au q, DRun o D au q → q.tau = none → q.msg o P = g → q.hd = b.toHd)) := by
  refine (Classical.em _).symm.imp_left fun no => ?_
  obtain ⟨s, h⟩ := I.node; obtain ⟨a1, a2, a3⟩ := h.arch
  have G := guardY (t := ch.length) c I.ok.toOkY (by simp [viewsM]); rw [← a2, ← a3] at G
  have f := I.facts c
  have ao : ArchOk o Q HQ AR := archS_ok F.sch_ok _ Q HQ
  have ac : ancsC o Q (AR).ancs ⊆ D := fun _ u => I.calls (by simp only [clearX, mem_append]; exact .inl (.inl (.inl (.inl u))))
  have fr : ∀ y ∈ r.ins, ¬ ∃ z ∈ ZB.flatten, y.2 ∈ (F.mv z).ins := fun y u ⟨z, mz, g⟩ => by
    obtain ⟨i, az⟩ := I.lay.atZ mz; have at' := az.at; rw [I.eq] at at'; rw [← az.ins] at g
    have oc : openC o (pakV o au vr y.1) y.2 ⊆ D := fun _ j => vD (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, u, mem_append_left _ j⟩)))
    exact no ⟨_, i, _, at', .inr ⟨y, u, g, fun pk mk => let ⟨v, w⟩ := f.shows at' g oc pk; f.sig at' mk w v⟩⟩
  have cn : r.coin = 0 ∨ ¬ ∃ z ∈ ZB.flatten, z.b.coin = r.coin := (Decidable.em _).imp_right fun z ⟨y, my, g⟩ => by
    obtain ⟨i, az⟩ := I.lay.atZ my; have at' := az.at; rw [I.eq] at at'; exact no ⟨_, i, _, at', .inl ⟨z, g⟩⟩
  rw [← a3] at ins
  obtain ⟨y, tab, k⟩ := m.form ao (cx c _) G ac vD op nd (fun y u => ⟨ins y u, fr y u⟩) cn
  refine ⟨y, tab, k, fun ms l => ?_⟩
  obtain ⟨s', g⟩ := k.node ms (by have := k.hd.2.2; have := (cx (F := F) c ch.length).ok.room.1; rw [length_append]; omega)
  exact ⟨s', .cons h (by rw [applyS, h.n F.sch_ok, mbX_len, ← a1]; exact g)⟩
/-- the premise ins of stays holds: ls are the leaves that the host saw under X -/
theorem ins_X {ls h} (a : tree2C o (zero o) DomainTagNumber.nd P.dH P.dI ls ⊆ D) (s : ls.length ≤ 2 ^ P.dH ∧ ∀ l ∈ ls, l.length ≤ 2 ^ P.dI) (e : rt2 o P ls = rtOf o P (leavesM (mbX o ex ch)) h) (hn : h ≤ n)
    (ins : ∀ y ∈ r.ins, Safe.noteC o y.2 ⊆ D ∧ ∃ l ∈ ls, y.2.cm o ∈ l) : ∀ y ∈ r.ins, ∃ l ∈ (leavesM (mbX o ex ch)).take n, y.2.cm o ∈ l := fun y u =>
  let ⟨k, l, m, g⟩ := ins y u; let ⟨l, m, g⟩ := under_X c a (I.ok.tree h) e s.1 m (s.2 l m) g (c.nc.ne (k (.head _))); ⟨l, (take_prefix_take_left hn).subset m, g⟩
variable (L : Safe.SeedWalletLaws.Law o P X) {bc : BC W β γ} (G : H1 o P Hs X B D bc (F.N 0).nfC Sg au vr) (k : Kept o P Hs X D (F.N 0).nfC (blocks ch) au vr)
omit c I in
variable (X B F D ex ch r au vr Au n) in
/-- built from (avk, vr), passed by Check with the lines asked, signed by the device, proved and mined in the next block -/
def Sends : Prop := ∀ low sd, Au.au o sd = au → ∃ p ls out, r.build o Q HQ Au X B au vr low = some p ∧ X.check o P Hs B au vr p.q r.ev = some ls ∧ ls.map Line.view = r.asked o X vr ∧
  ChainCircuits.sign o Q Au (fun _ q => (X.check o P Hs B au vr q r.ev).isSome) sd p.q = some out ∧ p.q.acts true = r.ins.map (·.2) ∧ p.q.hd.till = r.till ∧ p.q.hd.lane = r.lane ∧
  ∀ sig fee law, formC (Hs := HQ) X r au vr p AR sig fee n (F.N ch.length).sc ⊆ D → Open (o := o) (P := Q) (Hs := HQ) r au vr (F.Au ch.length) p AR sig fee n law →
    Goes r au vr p sig fee n F ex ch
include L G k
/-- Sending. Inputs: distinct items of the balance, credited below the anchor n. -/
theorem send (h : (∀ y ∈ r.ins, y.2.pk = pkJ o Q au vr y.1 ∧ y.2.v ≤ (Q).MAX) → AskOk o Q HQ X B r au vr) (nd : (r.ins.map (·.2.cm o)).Nodup)
    (ins : ∀ y ∈ r.ins, ∃ x ∈ bal (X.Rec o P Hs au vr (blocks ch)), y = (x.j, x.nt) ∧ x.t < n) (coin : ∀ t i b, Safe.SeedWalletLaws.At (blocks ch) t i b → b.coin = r.coin → r.coin = 0) :
    Sends X B r au vr Au D n F ex ch := fun low sd e => by
  have f := I.facts c
  obtain ⟨p, b, m⟩ := (h fun y u => by
    obtain ⟨x, mx, rfl, _⟩ := ins y u; have g := (mem_bal.1 mx).1
    exact ⟨(Rec_sound L g).1.pk, (credit_max c L I.ok.toOkY I.lay (I.eq ▸ g) (k x g).1 :)⟩).build (F.ok _) c.num ⟨L.1, L.2, L.3, L.4, L.5, L.6⟩ Au low
  obtain ⟨ls, l1, l2⟩ := m.chk
  refine ⟨p, ls, _, b, l1, l2, m.sign (F.ok _) e, m.ins, m.hd.1, m.hd.2.2.1, fun sig fee law vD op => (stays c I m vD op nd fun y u => ?_).resolve_right ?_⟩
  · obtain ⟨x, mx, rfl, lt⟩ := ins y u; obtain ⟨_, _, _, _, a, g⟩ := Rec_sound L (mem_bal.1 mx).1
    obtain ⟨z, az, rfl, t⟩ := I.lay.at (I.eq ▸ a); obtain ⟨l, el, sl⟩ := I.ok.has z az.mem
    exact ⟨l, mem_of_getElem? (i := z.t) (by rw [getElem?_take_of_lt (by omega), el]), sl g.leaf.2⟩
  · rintro ⟨t, i, b, a, g | ⟨y, u, g, _⟩⟩
    · exact g.1 (coin t i b a g.2)
    · obtain ⟨x, mx, rfl, _⟩ := ins y u; exact ((bal_iff c L f G k).1 mx).2 t i b a g
end LedgerRules.ChainCircuits.SeedWallet
namespace LedgerRules.ChainCircuits.SeedWallet
open List LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Ver Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {au vr : W} {Au : Auth} {D : List (Call W)} {n h u : Nat} {F : Fam o P Hs} {Sg : W × W → Prop}
  {ch : List (Blk W × List (Mt W))} {ZB : List (List (WB W))} {ix ln bk} (c : Cx o P D) (L : Safe.SeedWalletLaws.Law o P X) (nd : NodeIX F D u ix ln bk ch) (e : Safe.SeedWalletLaws.chOf ZB = blocks ch)
  (I : IX F Sg D (lvX F u ix ln bk ch) (viewsM o P (mbX o (exX o F.at' u ix ln bk) ch)) ZB (mkM o P ch) u ix ln bk)
  (k : Kept o P Hs X D (F.N 0).nfC (blocks ch) au vr) {x : Cr W} (mx : x ∈ bal (X.Rec o P Hs au vr (blocks ch))) (lt : x.t < n) (h0 : 0 < h) (hl : h ≤ ch.length)
  {w : Option (W × W × List W × U × Bool)} {S : Option (Pay W (Cl W) × U) → Prop} {till cap : U} (t0 : X.fit (F.at' ch.length).branch till = true) {ck z : W}
local notation "Q" => Fam.at' F (length ch)
local notation "EX" => exX o (Fam.at' F) u ix ln bk
local notation "RX" => rtOf o P (lvX F u ix ln bk ch) h
variable (o P Hs X au vr ch u h till) in
/-- what the user asks: nothing (all to the fee note), a fat line on a well-formed string, or a thin line on a parent below h, h on the grid.
    The second index fixes the payee of the request, a thin one up to the evidence for its parent. -/
inductive Want : Option (W × W × List W × U × Bool) → (Option (Pay W (Cl W) × U) → Prop) → Prop
  | keep : Want none (· = none)
  | fat {s : Str W} {tx v} : s.pk ≠ zero o → X.ok s.ek = true → s.es.length = X.V → s.ts.length = X.V → 0 < X.V → tx.length = X.t → X.v0 ≤ v → Want (some (s.pk, X.hr o s, tx, v, true)) (· = some (.fat s 0 tx, v))
  | thin {y : Out W} {tx v} : y ∈ parents (X.Rec o P Hs au vr ((blocks ch).take h)) → h % u = 0 → till.toNat ≤ y.t + X.Lam → y.nt.pk ≠ zero o → tx.length = X.t → X.v0 ≤ v →
      Want (some (y.nt.pk, y.hr, tx, v, false)) fun a => ∃ pa, a = some (.thin y.nt.pk y.hr y.ch pa tx, v)
include c L nd e I k mx lt h0 hl t0
theorem one_goes {β} {opn : β → SReq W → W → Bool} {bc lane tau} {b : β} (G : H1 o P Hs X ⟨opn, showsX o P X.off u⟩ D bc (F.N 0).nfC Sg au vr) (wt : Want o P Hs X au vr h u ch till w S)
    (C : X.C = (Q).C ∧ w.toList.length < X.C ∧ X.C ≤ (Q).maxN ∧ 12 + X.t + X.len < 65536) (v : cap.toNat + UInt64.toNat ((w.map (·.2.2.2.1)).getD 0) ≤ x.nt.v.toNat)
    (op : ∀ q : SReq W, q.hd.lane = lane → q.cells.length = 1 → (∀ y ∈ q.cells, y.rho = o.H DomainTagNumber.r [tau, x.nt.cm o]) → opn b q RX = true) :
    ∃ y, S y ∧ let r := ask1 X.C x y till cap lane ck tau z RX b
      r.asked o X vr = w.toList.map (0, ·) ∧ r.ins = [(x.j, x.nt)] ∧ Sends X ⟨opn, showsX o P X.off u⟩ r au vr Au D n F EX ch := by
  have mv : x.nt.v ≤ P.MAX := credit_max c L I.ok.toOkY I.lay (e ▸ (mem_bal.1 mx).1) (k x (mem_bal.1 mx).1).1
  have key : ∀ y : Option (Pay W (Cl W) × U), y.toList.length = w.toList.length → y.map (·.2) = w.map (·.2.2.2.1) →
      (∀ a ∈ y, Good o Q (upH Hs (F.h ch.length)) X ⟨opn, showsX o P X.off u⟩ (ask1 X.C x y till cap lane ck tau z RX b) au vr a) → let r := ask1 X.C x y till cap lane ck tau z RX b
      r.ins = [(x.j, x.nt)] ∧ Sends X ⟨opn, showsX o P X.off u⟩ r au vr Au D n F EX ch := fun y a1 a2 g => by
    obtain ⟨i, ok⟩ := ask1_ok (P := Q) (r := ask1 X.C x y till cap lane ck tau z RX b) (by rw [C.1]) (by omega) g (a2 ▸ v) t0 fun q a _ => op q a
    exact ⟨i, send c ⟨nd.node, I.ok, I.lay, e, (append_subset.1 nd.calls).1⟩ L G k ok (by simp [i]) (i ▸ forall_mem_singleton.2 ⟨x, mx, rfl, lt⟩) fun _ _ _ _ _ => rfl⟩
  have vm : ∀ {a : U}, cap.toNat + a.toNat ≤ x.nt.v.toNat → a ≤ P.MAX := fun g => by simp only [UInt64.le_iff_toNat_le] at *; omega
  cases wt with
  | keep => exact ⟨none, rfl, by simp [Ask.asked, ask1, Sl.payOf, filterMap_cons, filterMap_replicate], key none rfl rfl nofun⟩
  | @fat s tx a g1 g2 g3 g4 g5 g6 g7 => exact ⟨some (.fat s 0 tx, a), rfl, by simp [Ask.asked, ask1, Sl.payOf, filterMap_cons, filterMap_replicate, Pay.face, Pay.isFat],
      key _ rfl rfl (by rintro _ ⟨⟩; exact ⟨g7, vm v, g1, g6, g2, g3, g4, g5⟩)⟩
  | @thin y tx a g1 g2 g3 g4 g5 g6 =>
    obtain ⟨pa, g⟩ := I.thin (opn := opn) c L g2 (by simpa [leavesM] using hl) (e ▸ g1)
    exact ⟨some (.thin y.nt.pk y.hr y.ch pa tx, a), ⟨pa, rfl⟩, by simp [Ask.asked, ask1, Sl.payOf, filterMap_cons, filterMap_replicate, Pay.face, Pay.isFat],
      key _ rfl rfl (by rintro _ ⟨⟩; exact ⟨g6, vm v, g4, g5, fun q t => g q (by simp [ends, show q.hd.till = till from t, Ver.fit_till t0, g3])⟩)⟩
/-- Each item of the balance can be kept, paid fat, or paid thin at once; the node's pin test passes on every body with that expiry and lane word. -/
theorem goes_pin {l f tau j} {back : W → Option Nat} (G : H1 o P Hs X (bsP o P X.off u) D (bcP o P) (F.N 0).nfC Sg au vr) (wt : Want o P Hs X au vr h u ch till w S)
    (C : X.C = (Q).C ∧ w.toList.length < X.C ∧ X.C ≤ (Q).maxN ∧ 12 + X.t + X.len < 65536) (v : cap.toNat + UInt64.toNat ((w.map (·.2.2.2.1)).getD 0) ≤ x.nt.v.toNat)
    (bk' : back f = some j ∧ till.toNat = h + j) : ∃ r : Ask W _ _, (∃ y, S y ∧ ∃ a ∈ (archS o P Hs F.sch (mbX o EX ch)).ancs[h]?,
        r = ask1 X.C x y till cap (pinW o l f (a.word o P)) ck tau z RX (l, f, .ofNat (P.x a.n), a.hr, a.sp)) ∧ r.asked o X vr = w.toList.map (0, ·) ∧ r.ins = [(x.j, x.nt)] ∧ r.till = till ∧ r.cap = cap ∧ r.tau = tau ∧ r.ck = ck ∧ r.z = z ∧
      Sends X (bsP o P X.off u) r au vr Au D n F EX ch ∧ ∀ b : Body W, b.till = r.till → b.lane = r.lane → pinOk o P back (archS o P Hs F.sch (mbX o EX ch)).ancs ch.length b l f = true := by
  obtain ⟨s, g⟩ := nd.node; have sp := (g.spec F.sch_ok P Hs).anc
  obtain ⟨a, ea⟩ : ∃ a, (archS o P Hs F.sch (mbX o EX ch)).ancs[h]? = some a := ⟨_, getElem?_eq_getElem (by rw [sp.len]; simp [viewsM]; omega)⟩
  have rt : a.rt = RX := by
    rw [(sp.opn _ a ea).2.1, LedgerRules.ChainCircuits.root_eq]
    simp only [rtOf, rt2, AppendTrees.root2, viewsM, lvX, leavesM, map_take, map_map]; congr 3; funext b; exact LedgerRules.ChainCircuits.root_eq ..
  have nz := I.rt_nz c h0 (ne_nil_of_length_pos (by simp [leavesM]; omega))
  obtain ⟨y, a0, a1, a2, a3⟩ := one_goes (Au := Au) (ck := ck) (z := z) (tau := tau) (lane := pinW o l f (a.word o P)) (b := (l, f, .ofNat (P.x a.n), a.hr, a.sp)) c L nd e I k mx lt h0 hl t0 G wt C v
    fun q u _ _ => by simp only [opnP, u, Anc.word, rt]; simpa using nz
  exact ⟨_, ⟨y, a0, a, ea, rfl⟩, a1, a2, rfl, rfl, rfl, rfl, rfl, a3, fun b u v => by simp [pinOk, bk'.1, show b.till = till from u, bk'.2, hl, ea, v, ask1]⟩
/-- Floor rows and the leaf: tau names rt_h, so Form.flr gives the rows at g = 0 when h <= n -/
theorem goes_floor {lane s} (G : H1 o P Hs X (bsF o P X.off u) D (bcF o) (F.N 0).nfC Sg au vr) (wt : Want o P Hs X au vr h u ch till w S)
    (C : X.C = (Q).C ∧ w.toList.length < X.C ∧ X.C ≤ (Q).maxN ∧ 12 + X.t + X.len < 65536) (v : cap.toNat + UInt64.toNat ((w.map (·.2.2.2.1)).getD 0) ≤ x.nt.v.toNat) :
    ∃ r : Ask W _ _, (∃ y, S y ∧ r = ask1 X.C x y till cap lane ck (o.H DomainTagNumber.fl [s, RX]) z RX [(s, x.nt.cm o)]) ∧
      r.asked o X vr = w.toList.map (0, ·) ∧ r.ins = [(x.j, x.nt)] ∧ r.till = till ∧ r.cap = cap ∧ r.lane = lane ∧ r.ck = ck ∧ r.z = z ∧
      r.tau = o.H DomainTagNumber.fl [s, rtOf o Q (archS o P Hs F.sch (mbX o EX ch)).leaves (h * 2 ^ 0)] ∧ Sends X (bsF o P X.off u) r au vr Au D n F EX ch := by
  have nz := I.rt_nz c h0 (ne_nil_of_length_pos (by simp [leavesM]; omega)); obtain ⟨_, g⟩ := nd.node
  obtain ⟨y, a0, a1, a2, a3⟩ := one_goes (Au := Au) (ck := ck) (z := z) (tau := o.H DomainTagNumber.fl [s, RX]) (lane := lane) (b := [(s, x.nt.cm o)]) c L nd e I k mx lt h0 hl t0 G wt C v
    fun q _ u v => by have := opnF_live nz v; rwa [map_const', u] at this
  exact ⟨_, ⟨y, a0, rfl⟩, a1, a2, rfl, rfl, rfl, rfl, rfl, by rw [g.arch.2.2, Nat.pow_zero, Nat.mul_one]; rfl, a3⟩
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.stays
#print axioms LedgerRules.ChainCircuits.SeedWallet.send
#print axioms LedgerRules.ChainCircuits.SeedWallet.ins_X
#print axioms LedgerRules.ChainCircuits.SeedWallet.goes_pin
#print axioms LedgerRules.ChainCircuits.SeedWallet.goes_floor
