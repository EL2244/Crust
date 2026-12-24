import LedgerRules.ExampleData
import LedgerRules.LiveLaw
/-! Non-vacuity. On a hash with collisions, under both windows, the premises of the integrity theorems hold on one chain
    (good_oneWord, good_twoWord; with a virtual action and two ranges good_V); on weakened hashes a mint and two respends are accepted and the finder fires (all_fire).
    Kernel-checked. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
variable {W : Type} [DecidableEq W] (k : Kit W)
abbrev HS := hGap k.P k.two 4
def NS : Slot k.o k.P (HS k) := k.slot (hGap_sound k.o k.two k.ok 4 k.ord k.num k.hl)
def covers (s : Scn W) (p : Pack W) : Bool := p.all fun y => (y.1.facts k.o k.P y.2.2).all ((s.X.map (·.1)).contains ·)
instance (ch : List (Blk W)) : Decidable (OneUse ch) := inferInstanceAs (Decidable (Pairwise _ _))
/-- the premises of bare -/
def bareOk (s : Scn W) : Bool := (runCh k (HS k) s.ch).isSome && decide (OneUse s.ch) &&
  s.X.all (trueLog k (HS k) s.log) && s.ch.all fun b => covers k s b.flatten
def calls (B : List (Call W)) (s : Scn W) : List (Call W) := (chainC (NS k).sc s.ch ++ B) ++ s.X.flatMap (witC (NS k).sc)
variable {k} in
theorem bareOk_iff {s} (h : bareOk k s = true) : (∃ st, Chain k.o k.P (HS k) s.ch st) ∧ OneUse s.ch ∧
    (∀ y ∈ s.X, True1 k.o k.P (HS k) box (· ∈ s.log) y) ∧
    ∀ b ∈ s.ch, ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts k.o k.P y.2.2, f ∈ s.X.map (·.1) := by
  simp only [bareOk, covers, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, contains_iff_mem] at h
  exact ⟨runCh_ok _ _ h.1.1.1, h.1.1.2, fun y m => trueLog_ok _ _ (h.1.2 y m), h.2⟩
variable {k} in
theorem bare_ex {s} (h : bareOk k s = true) (B) : OrBad k.o.H (zero k.o) (chainC (NS k).sc s.ch ++ B) s.X (witC (NS k).sc)
    (WitChain box (NS k) (· ∈ s.log) (calls k B s) s.ch) :=
  let ⟨⟨_, c⟩, u, t, v⟩ := bareOk_iff h; bare k.ok k.num B c u t v

/-! The honest story. -/
variable (s : Story W) (B : List (Call W))
def kA : PK W := key k 1 1
def nA : Note W := s.old.headD ⟨zero k.o, zero k.o, zero k.o, 0⟩
def nfA : W := (HS k).Nf (val k.o) ((kA k).mkk k.o k.P (nA k s)) 3
/-- B, the opening of the old note, the second version -/
def extra : List (Call W) := B ++ openC k.o (kA k) (nA k s) ++
  (NS k).nfC ((kA k).mkk k.o k.P (nA k s)) 3 ++ s.ver.flatMap fun y => hdC k.o y.1.toHd
abbrev D1 := calls k (extra k s B) s.toScn
abbrev D2 := (chainC (NS k).sc s.ch ++ itemsC k.o k.P s.ch ++ []) ++ (s.lfs k).flatMap (Lf.calls (NS k).sc)
abbrev ZZ := mkZ k.o k.P s.wb
def verZ (y : Body W × Nat × W) : WB W := wbOf k.o k.P (lk s.X) y.1 y.2.2 y.2.1 0
def leavesOk : Bool := (s.lfs k).all (fun e => (e.tab k.o k.P).all (trueLog k (HS k) s.log)) &&
  s.ch.all (·.all fun p => (p.items k.o k.P).all (((s.lfs k).map (·.item k.o)).contains ·))
/-- two cells, outputs first (rho owed) or two ranges; both spends born two epochs back, one a fee change; rows read; anchor lifted -/
def far (z : WB W) : Bool := z.c == 2 && (k.split || (z.lk k.o k.P 0).owed) && (z.mv k.o k.P).ins == s.old && s.old.length == 2 &&
  (z.sps k.o k.P).all (fun a => (a.p.b (val k.o) k.P).toNat + 2 ≤ z.b.x.toNat) &&
  (ZZ k s).any (fun y => (z.sps k.o k.P).any fun a => a.cm k.o k.P == y.b.cmF) && (z.vw 1).hist.any (fun r => (r.bs.drop 3).contains true) &&
  (s.lfs k).any (fun e => e.i.m == z.b.m k.o k.P && e.ls.length == 1) && z.t == (HS k).exp 2 &&
  s.ver.any fun y => y.1.m k.o k.P == z.b.m k.o k.P && y.1.fee != z.b.fee && y.1.cmF != z.b.cmF
def storyOk : Bool := (ZZ k s).any (far k s) && (nA k s).pk == (kA k).pk k.o k.P && (leaves k.o k.P s.ch).any (·.contains ((nA k s).cm k.o)) &&
  (shown (acts (views k.o k.P s.ch))).contains (3, nfA k s) && covers k s.toScn s.ver &&
  (ZZ k s).any (fun z => ((z.aps k.o k.P).filter (·.isV k.o k.P)).length == k.vs.length && s.ch.head?.any (·.map (·.length) == [2])) &&
  s.ver.all fun y => (((arch k.o k.P (HS k) (s.ch.drop (s.ch.length - y.2.1))).st.cks k.P (HS k).exp y).all (·.2)) &&
    y.2.1 ≤ s.ch.length && (((verZ k s y).aps k.o k.P).all (!·.isV k.o k.P) && decide (y.1.pairs.length ≤ y.1.n.toNat)) && y.1.pairs.any fun g => (shown (acts (views k.o k.P s.ch))).any (·.2 == g.1)

structure Good : Prop where
  bare : WitChain box (NS k) (· ∈ s.log) (D1 k s B) s.ch
  leaves : WitChain box (NS k) (· ∈ s.log) (D2 k s) s.ch
  chain : COk box (NS k) (· ∈ s.log) (D1 k s B) (ChainCircuits.leaves k.o k.P s.ch) (views k.o k.P s.ch) (ZZ k s) ∧ Ledger k.o k.P (ZZ k s)
  /-- by noBurn -/
  burn : ∃ z ∈ ZZ k s, nA k s ∈ (z.mv k.o k.P).ins
  virt : ∃ z ∈ ZZ k s, ((z.aps k.o k.P).filter (·.isV k.o k.P)).length = k.vs.length
  pay : ∃ z ∈ ZZ k s, far k s z = true ∧ nA k s ∈ (z.mv k.o k.P).ins ∧ (nA k s).pk = (kA k).pk k.o k.P ∧ ∃ y ∈ s.ver,
    y.1.fee ≠ z.b.fee ∧ y.1.m k.o k.P = z.b.m k.o k.P ∧ BOk box (NS k) (· ∈ s.log) (D1 k s B) (verZ k s y) ∧
    /- by noRoadblock -/ ∃ x ∈ ZZ k s, (∃ n ∈ ((verZ k s y).mv k.o k.P).ins, n ∈ (x.mv k.o k.P).ins) ∨ (y.1.coin ≠ 0 ∧ x.b.coin = y.1.coin) ∨ ∃ u ∈ (verZ k s y).ds k.o k.P, u ∈ x.ds k.o k.P

variable {k s B}
theorem good {t1 t2 : BT W} (b : bareOk k s.toScn = true) (l : leavesOk k s = true) (g : storyOk k s = true)
    (n1 : t1.ok k (D1 k s B) = true) (n2 : t2.ok k (D2 k s) = true) : Good k s B := by
  obtain ⟨⟨st, ch⟩, u, t, v⟩ := bareOk_iff b
  have c : Cx k.o k.P (D1 k s B) := ⟨BT.nc n1, k.num, k.ok⟩
  have wd : ∀ f ∈ s.X.map (·.1), Wd box (NS k) (· ∈ s.log) (D1 k s B) (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t y my).1, e ▸ fun _ a => mem_append_right _ (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t y my).2⟩
  have e : s.wb.map (·.1) = s.ch := by simp [Scn.wb, Function.comp_def]
  have cD : chainC (NS k).sc s.ch ⊆ D1 k s B := fun _ a => mem_append_left _ (mem_append_left _ a)
  have xD : extra k s B ⊆ D1 k s B := fun _ a => mem_append_left _ (mem_append_right _ a)
  simp only [extra, append_subset] at xD
  have H := link (ls := s.wb) c (e.symm ▸ ch) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H
  simp only [leavesOk, Bool.and_eq_true, all_eq_true, contains_iff_mem] at l
  simp only [storyOk, covers, Bool.and_eq_true, all_eq_true, any_eq_true, contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨z, mz, fz⟩, pk⟩, lf, ml, mc⟩, sh⟩, cv⟩, zv, mv, ev, _⟩, vr⟩ := g
  refine ⟨(bare_ex b _).of_nc (BT.nc n1), (leaves_end k.ok k.num [] ch u (fun e m y q => trueLog_ok _ _ (l.1 e m y q)) l.2).of_nc (BT.nc n2),
    ⟨H, H.ledger c⟩, H.noBurn c xD.1.1.2 pk ml mc xD.1.2 sh rfl, ⟨zv, mv, ev⟩, z, mz, fz, ?_, pk, ?_⟩
  all_goals
    simp only [far, Bool.and_eq_true, any_eq_true, beq_iff_eq, bne_iff_ne] at fz
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, ins⟩, l2⟩, _⟩, _⟩, _⟩, _⟩, _⟩, y, my, ⟨em, fee⟩, _⟩ := fz
  · rw [ins, nA]; cases q : s.old with | nil => simp [q] at l2 | cons => exact .head _
  · obtain ⟨⟨⟨ck, le⟩, nv⟩, g, mg, d, md, ed⟩ := vr y my
    obtain ⟨s0, c0, p, pf⟩ := Chain.suffix ((take_append_drop (s.ch.length - y.2.1) s.ch).symm ▸ ch)
    have sp := ch.spec k.ok (NS k).toSound
    have bo := ((c0.spec k.ok (NS k).toSound).cks (NS k).toSound).1 (c0.arch.1 ▸ ck)
    rw [take_append_drop] at pf
    rw [views_length, length_drop, Nat.sub_sub_self le] at bo
    obtain ⟨an, k1, k2⟩ := bo.known
    obtain ⟨h, an⟩ := wb_ok (id := 0) c sp.anc (sp.n ▸ sp.room) (fun _ a => cD (by simp only [chainC, mem_append]; exact .inl (.inl (.inl a))))
      views_root { bo with known := ⟨an, by rw [← pf, getElem?_append_left (List.getElem?_eq_some_iff.1 k1).1, k1], k2⟩ } (Nat.le_refl _)
      (fun _ a => xD.2 (mem_flatMap.2 ⟨y, my, a⟩)) fun f m => wd f (cv y my f m)
    exact ⟨y, my, fee, em, h, H.noRoadblock c h an mg md (.inl ed) fun v => v.elim (fun ⟨a, m, v, _⟩ => by simpa [v] using nv.1 a m) fun ⟨_, b, _⟩ => absurd b.1 (Nat.not_lt.2 nv.2)⟩

def sty (k : Kit W) : Story W := (story k (HS k)).getD {}
def cert (k : Kit W) (B : List (Call W) := []) : BT W := BT.of k (D1 k (sty k) B ++ D2 k (sty k))
def Pre (k : Kit W) (t : BT W) : Prop := bareOk k (sty k).toScn = true ∧ leavesOk k (sty k) = true ∧
  storyOk k (sty k) = true ∧ t.ok k (D2 k (sty k)) = true
theorem Pre.good {t t' : BT W} (h : Pre k t) (n : t'.ok k (D1 k (sty k) B) = true) : Good k (sty k) B :=
  Demo.good h.1 h.2.1 h.2.2.1 n h.2.2.2
def tW : BT Nat := eval% cert kitL
def tI : BT Nat := eval% cert (kitN mix)
def tV : BT Nat := eval% cert kitV
theorem pre_oneWord : Pre kitL tW := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem pre_twoWord : Pre (kitN mix) tI := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem pre_V : Pre kitV tV := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem good_oneWord : Good kitL (sty kitL) [] := pre_oneWord.good (t' := tW) (by decide +kernel)
theorem good_twoWord : Good (kitN mix) (sty (kitN mix)) [] := pre_twoWord.good (t' := tI) (by decide +kernel)
theorem good_V : Good kitV (sty kitV) [] := pre_V.good (t' := tV) (by decide +kernel)
/-- two lanes (lanes_end) -/
abbrev D3 (k : Kit W) := (chainC (NS k).sc (sty k).ch ++ factsC k.o k.P (sty k).ch ++ []) ++ (sty k).X.flatMap (laneC (NS k).sc)
theorem Pre.lanes {t t' : BT W} (h : Pre k t) (n : (t'.ok k (D3 k) && (sty k).X.all fun y => match y.1 with | .d .. => false | _ => true) = true) :
    WitChain box (NS k) (· ∈ (sty k).log) (D3 k) (sty k).ch := by
  obtain ⟨⟨_, c⟩, u, g, v⟩ := bareOk_iff h.1
  simp only [Bool.and_eq_true, all_eq_true] at n
  refine (lanes_end k.ok k.num [] c u (fun y m => ⟨g y m, fun _ _ e => by simpa [e] using n.2 y m⟩) fun b mb p mp y my => ?_).of_nc (BT.nc n.1)
  obtain ⟨f, mf, rfl⟩ := mem_map.1 my
  obtain ⟨z, mz, mf⟩ := mem_flatMap.1 mf
  obtain ⟨x, mx, rfl⟩ := mem_map.1 (v b mb z (mem_flatten.2 ⟨p, mp, mz⟩) f mf)
  exact mem_map_of_mem mx
theorem lanes_twoWord : WitChain box (NS (kitN mix)) (· ∈ (sty (kitN mix)).log) (D3 (kitN mix)) (sty (kitN mix)).ch :=
  pre_twoWord.lanes (t' := eval% BT.of (kitN mix) (D3 (kitN mix))) (by decide +kernel)
-- the premises of good under tagged BLAKE3 (an interpreted run, not a kernel proof)
#guard [kitB false, kitB true].all fun k => let s := sty k; let t := cert k
  bareOk k s.toScn && leavesOk k s && storyOk k s && t.ok k (D1 k s []) && t.ok k (D2 k s)
-- blocks, clear calls of the chain (listed, distinct), calls of each witness
#eval [kitL, kitN mix, kitV].map fun k => let s := sty k; let c := chainC (NS k).sc s.ch
  (s.ch.length, c.length, c.eraseDups.length, s.X.map fun y => (witC (NS k).sc y).length)

/-! The finder fires. -/
def gain (s : Scn W) : Int := ((bodies s.ch).map fun b => toInt b.vbal + b.fee.toNat).sum
/-- the finder succeeds on all calls, and on the clear calls with at most two witnesses -/
def Fires (k : Kit W) (s : Scn W) : Prop := find k.o.H (zero k.o) (calls k [] s) ≠ none ∧ ∃ J ⊆ s.X, J.length ≤ 2 ∧
  ∃ b, find k.o.H (zero k.o) ((chainC (NS k).sc s.ch ++ []) ++ J.flatMap (witC (NS k).sc)) = some b ∧ b.Valid k.o.H (zero k.o)
/-- more left the pool than entered it, on an accepted chain with true facts -/
theorem fires {s : Scn W} (h : bareOk k s = true ∧ 0 < gain s) : Fires k s := by
  have n : ¬ WitChain box (NS k) (· ∈ s.log) (calls k [] s) s.ch := fun ⟨_, Z, e, _, L⟩ => by
    have := L.supply; have g := h.2; rw [gain, ← e, map_map] at g; simp only [Function.comp_def] at g; omega
  exact ⟨fun e => n ((bare_ex h.1 []).of_nc (find_none.1 e)), (bare_ex h.1 []).resolve_left n⟩
def thf (t n how : Nat) : Scn Nat := (theft (kitN (weak t n)) (HS (kitN mix (how != 2))) how).getD {}
theorem mint_ok : bareOk (kitN (weak DomainTagNumber.cm 2)) (thf DomainTagNumber.cm 2 0) = true ∧ 0 < gain (thf DomainTagNumber.cm 2 0) := by decide +kernel
theorem twice_ok : bareOk (kitN (weak DomainTagNumber.nk 0)) (thf DomainTagNumber.nk 0 1) = true ∧ 0 < gain (thf DomainTagNumber.nk 0 1) := by decide +kernel
theorem late_ok : bareOk (kitN (weak DomainTagNumber.gap 0) false) (thf DomainTagNumber.gap 0 2) = true ∧ 0 < gain (thf DomainTagNumber.gap 0 2) := by decide +kernel
theorem all_fire : Fires (kitN (weak DomainTagNumber.cm 2)) (thf DomainTagNumber.cm 2 0) ∧ Fires (kitN (weak DomainTagNumber.nk 0)) (thf DomainTagNumber.nk 0 1) ∧
    Fires (kitN (weak DomainTagNumber.gap 0) false) (thf DomainTagNumber.gap 0 2) := ⟨fires mint_ok, fires twice_ok, fires late_ok⟩
/-- the kernel runs the finder itself on the mint's witnesses -/
theorem mint_find : (find (weak DomainTagNumber.cm 2) 0 ((thf DomainTagNumber.cm 2 0).X.flatMap (witC (NS (kitN (weak DomainTagNumber.cm 2))).sc))).isSome = true := by
  decide +kernel
/-- with the unweakened hash the same three scripts give no accepted chain -/
theorem theft_refused : ([0, 1, 2].all fun h => (theft (kitN mix) (HS (kitN mix (h != 2))) h).all fun s => !bareOk (kitN mix (h != 2)) s) = true := by
  decide +kernel
def shw {P : Prop} {H z} : P ⊕' {b : Bad Nat // b.Valid H z} → Option (Bad Nat) | .inl _ => none | .inr b => some b.1
-- the collision that the extractor returns in each of the three attacks
#eval (shw (bare_ex mint_ok.1 []).run, shw (bare_ex twice_ok.1 []).run, shw (bare_ex late_ok.1 []).run)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.good_oneWord
#print axioms LedgerRules.Safe.Demo.good_twoWord
#print axioms LedgerRules.Safe.Demo.good_V
#print axioms LedgerRules.Safe.Demo.all_fire
