import FeeChannel.TagWitness
import FeeChannel.ViewerFold
/-! The payee's readers on the toy chain of the own-tag example: a long payment of 3 and a short one of 6, found on heads and by the viewing key alone. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def moreP := LgT.flatMap (·.calls fo FF 1) ++ adrC kF.o fo (full kF.o kF.P fo aB) ++
  readC kF.o kF.P fo (au 2) (vr 2) (HS kF) (NS kF).nfC (sG.ch.length / kF.P.E + 1) (rows sG.ch) []
def tP : BT Nat := eval% BT.of kF (calls kF moreP sG.toScn)
def pkP (j : Nat) := (fo.pub kF.o (au 2) (vr 2) j).pk kF.o kF.P
theorem gotP : (fo.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows sG.ch)).map (fun y => (y.1.1, y.2.v)) = [(2, 3), (3, 6)] := by decide +kernel
/-- The second payment has no entry for the payee: it is found through a hit on the first receipt. -/
theorem hitP : ∃ x ∈ fo.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows sG.ch), ∃ b ∈ rows sG.ch, b.1 = 3 ∧ fo.hits kF.o kF.P (HS kF) x b = true ∧
    fo.incoming kF.o kF.P (fo.ik kF.o (vr 2)) pkP b.2 = [] := by
  have k : (fo.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows sG.ch)).any (fun x => (rows sG.ch).any fun b => b.1 == 3 && fo.hits kF.o kF.P (HS kF) x b &&
    (fo.incoming kF.o kF.P (fo.ik kF.o (vr 2)) pkP b.2).isEmpty) = true := by decide +kernel
  simpa only [any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] using k
theorem viewP : TdV kF.o kF.P (HS kF) fo (fo.ik kF.o (vr 2)) pkP 4 (rows sG.ch) ∧
    ∀ y, y ∈ (fo.syncV kF.o kF.P (HS kF) (fo.ik kF.o (vr 2)) pkP dgM (fo.indexL kF.o kF.P 1 dgM 4 (rows sG.ch) []) []).flatMap (·.got) ↔
      y ∈ fo.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows sG.ch) := by
  obtain ⟨Z, c, H, er, sb, _⟩ := wit_of (s := sG) (B := moreP) (t := tP) (by decide +kernel) (by decide +kernel)
  have T := tdV (ik := fo.ik kF.o (vr 2)) (pkOf := pkP) (X := fo) c H er fun _ u => (append_subset.1 sb).2
    (mem_append_left _ (let ⟨x, a, b⟩ := mem_flatMap.1 u; mem_flatMap.2 ⟨x, mem_append_left _ a, b⟩))
  rw [show sG.ch.length = 4 by decide +kernel] at T
  exact ⟨T, (exactV c.ok.on (.born [] nofun) T).resolve_right (by simp)⟩
theorem exactP : ∃ w, fo.syncH kF.o kF.P (HS kF) (au 2) (vr 2) 1 dgM (fun _ => 9) (fun _ _ => false) (fun _ => 3) 4 (fo.indexH kF.o kF.P 1 dgM 2 4 (rows sG.ch) [])
      (fo.backH kF.o kF.P (HS kF) (au 2) (vr 2) 1 0 {}) = some w ∧
    Exact kF.o kF.P (HS kF) fo (au 2) (vr 2) 2 (fun _ => 9) (rows sG.ch) [] (fun _ _ => false) (fun _ => 3) 4 (fo.backH kF.o kF.P (HS kF) (au 2) (vr 2) 1 0 {}) w ∧
    ∀ u ∈ [(2, 3), (3, 6)], ∃ A g, .rcv u.1 A g ∈ w.S ∧ g.v = u.2 := by
  obtain ⟨Z, c, H, er, sb, _, cn⟩ := wit_of (s := sG) (B := moreP) (t := tP) (by decide +kernel) (by decide +kernel)
  have l := lit_any (ms := []) c H er cn.arch.2.1 (append_subset.1 sb).2 nofun
  have nd := l.nd.map_on (f := (·.2.A kF.o)) fun _ m _ m' => A_once c H er m m'
  obtain ⟨w, e, p⟩ := exactH (k := 2) (G := 1) (dg := dgM) (tr := 0) (cap := fun _ => 9) (lazy := fun _ _ => false) (up := fun _ => 3) (h := 4) c.ok.on nd (by decide) (fun _ => by simp)
    ((show sG.ch.length = 4 by decide +kernel) ▸ l.td) (.born (h := 0) (l := []) nofun) nofun
    fun x t a b => show t / 2 < 3 by cases e : x.rx; have := b e; omega; have := a e; omega
  replace p := p.resolve_right (by simp)
  refine ⟨w, e, p, fun u m => ?_⟩
  obtain ⟨y, my, rfl⟩ := mem_map.1 (gotP ▸ m)
  exact ⟨_, _, p.got y my (.head _), rfl⟩
/-- The premises of topH hold together: the approval of the short payment is found, the payee's session is exact, and it holds the note shown. -/
theorem topP : ∃ b ∈ rows sG.ch, ∃ dp ls w, Found kF.o kF.P (HS kF) fo (arch kF.o kF.P (HS kF) sG.ch) sG.ch [] (au 1) (vr 1) b dp ls [aB] ∧
    Exact kF.o kF.P (HS kF) fo (au 2) (vr 2) 2 (fun _ => 9) (rows sG.ch) [] (fun _ _ => false) (fun _ => 3) 4 (fo.backH kF.o kF.P (HS kF) (au 2) (vr 2) 1 0 {}) w ∧
    0 < fo.q (fo.ik kF.o aB.2.1) ∧ aB.2.2 < 2 ^ 128 ∧ ∃ x ∈ dp.outs.zip ls, x.1.v = 6 ∧ x.2.fp ≠ zero kF.o ∧
      x.2.fp = fo.fp kF.o (full kF.o kF.P fo aB).pk (dg kF.o (full kF.o kF.P fo aB)) ∧ .hld b.1 (fo.pub kF.o (au 2) (vr 2) 77, x.1) ∈ w.S := by
  obtain ⟨Z, c, H, er, sb, _, cn⟩ := wit_of (s := sG) (B := moreP) (t := tP) (by decide +kernel) (by decide +kernel)
  have k : (sG.log.all (fun e => e.1 != au 1 || sG.lg.any fun l => (prT l).isSome && (pfT l).2.2.any (·.2 == e.2)) &&
    sG.lg.any fun l => (prT l).any fun r => (rows sG.ch).any fun b => l.1.hd.m kF.o kF.P == b.2.m kF.o kF.P &&
      (r.1.outs.zip r.2.1).any fun x => x.1.v == 6 && x.2.fp != zero kF.o && x.2.fp == fo.fp kF.o (full kF.o kF.P fo aB).pk (dg kF.o (full kF.o kF.P fo aB))) = true := by
    decide +kernel
  simp only [Option.any_eq_true, any_eq_true, all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at k
  obtain ⟨lg, l, ml, r, pr, b, mb, e, x, mx, ⟨v, nz⟩, ef⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (er ▸ mb)
  have s1 := append_subset.1 (append_subset.1 sb).1
  have sc {l} (m : l ∈ sG.lg) (p : (prT l).isSome = true) : (pfT l).calls fo FF 1 ⊆ calls kF moreP sG.toScn :=
    fun _ q => s1.1 (mem_flatMap.2 ⟨_, mem_map_of_mem (mem_filter.2 ⟨m, p⟩), q⟩)
  have hon : FeePay.Hon kF.o kF.P fo (calls kF moreP sG.toScn) FF (· ∈ sG.log) Z (au 1) := fun y my lo hi s => by
    obtain ⟨l, ml, p, u, mu, e⟩ := (lg _ s).resolve_left (· rfl)
    have sl := sc ml p
    obtain ⟨r, p⟩ := Option.isSome_iff_exists.1 p
    obtain ⟨ks, a, b, q, f⟩ := Pf.run (Fm := FF) (X := fo) (d := 1) (x := pfT l) c ⟨_, none, r.1, r.2.1, by rw [pfT, p]; exact p, fun _ _ _ _ => id⟩ sl mu
    exact ⟨_, _, ks, a, b, q.trans e, fun _ => f y (H.body y my).1⟩
  have f := found_any (ms := []) (as := [aB]) (N' := NS kF) c ⟨toy_law.1, toy_law.2, toy_law.3, by decide⟩ H er (PS.filed_chain cn) c (fun _ _ _ _ => id) pr
    (sc ml (Option.isSome_of_eq_some pr)) (fun _ q => s1.2 (by simpa using q)) hon mz e
  obtain ⟨w, -, p, -⟩ := exactP
  obtain ⟨_, _, _, _, h⟩ := (topH f (.head _) (by decide) (by decide) p x mx nz ef).resolve_right fun ⟨_, _, bad⟩ => toy_ok _ _ bad
  exact ⟨_, mb, _, _, w, f, p, by decide, by decide, x, mx, v, nz, ef, h⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.gotP
#print axioms LedgerRules.Safe.Demo.hitP
#print axioms LedgerRules.Safe.Demo.viewP
#print axioms LedgerRules.Safe.Demo.exactP
#print axioms LedgerRules.Safe.Demo.topP
