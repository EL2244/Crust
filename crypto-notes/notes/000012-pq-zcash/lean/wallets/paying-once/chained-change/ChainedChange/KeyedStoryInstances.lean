import ChainedChange.KeyedLineExample
/-! The theorems applied to the story, kernel-checked. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4000
def cl2 (y : It Nat) : Bool := KR.kx y == 1 && 2 ≤ KR.dt y && 256 ≤ y.getD 1 0
/-- the outputs of that class -/
def co2 (n : Note Nat) : Bool := n.pk == pkk 2 1 && (sK false).KL.any fun p => 2 ≤ p.2.date && (p.1.acts false).contains n
/-- payX, pay and heldX applied. The class: lines on 1 dated 2 or later, two debts; three presses pay it, two are mined, the last on a window cut above the origin. -/
theorem pay_K : let s := sK false; let Y := (ZK s).filter (·.ln au1 onl0); let F := Fam.const box (NS kO) kO.ok
    (s.KL.flatMap (·.2.lines)).countP cl2 = 3 ∧ (Y.flatMap fun z => (s.KL.filter (·.1.hd == z.b.toHd)).flatMap (·.1.acts false)).countP co2 = 2 ∧
    (∃ p ∈ s.KL, ∃ m ∈ p.2.ms, cl2 m.2.1.2 = true ∧ m.2.2.base ≠ 0) ∧ ∃ ps : WB Nat → Kp Nat, (∀ z ∈ Y, KOn oo kO.P s.KL (ps z) z) ∧
      (Y.flatMap fun z => (ps z).2.lines ++ (ps z).2.ext).countP cl2 ≤ 2 ∧
      (Y.flatMap fun z => (ps z).1.acts false).countP co2 ≤ 2 ∧ ∃ y ∈ Y, ∃ g ∈ (ps y).2.chgs, svn oo g.n ∈ (F.mv y).outs ∧ ∀ z ∈ ZK s, g.n ∉ (F.mv z).ins := by
  intro s Y F
  obtain ⟨c, H, G, lv, one⟩ := good_K.1
  obtain ⟨z, mz, f, up⟩ : ∃ z ∈ Y, kx0 1 ∈ z.dks oo kO.P ∧ ∀ w ∈ ZK s, z.t < w.t → onl0 w.b.toHd = true := by decide +kernel
  have k : ∀ z ∈ Y, ∃ p, KOn oo kO.P s.KL p z := fun z m => (H.khas c G (mem_filter.1 m).1).1.1 (mem_filter.1 m).2
  obtain ⟨ps, ch⟩ := Classical.axiomOfChoice fun w => show ∃ p, w ∈ Y → KOn oo kO.P s.KL p w from
    (Classical.em (w ∈ Y)).elim (fun m => (k w m).imp fun _ a _ => a) fun n => (k z mz).imp fun _ _ m => absurd m n
  have cv : ∀ p ∈ s.KL, ∀ m ∈ p.2.ms, m.2.2.base = zero oo ∨ ∃ w ∈ m.2.2.past, KR.dt w < 2 := by decide +kernel
  have cover : ∀ A m B, Y.flatMap ((ks KR (DK s) F ps).mx 1) = A ++ m :: B → (Mo.items m).countP cl2 ≠ 0 → m.2.2.base = zero oo ∨
      (∃ w ∈ m.2.2.past, ∀ y, cl2 y = true → KR.dt w < KR.dt y) ∨ ∀ a ∈ A, (Mo.items a).countP cl2 ≠ 0 → KR.nm m.1.2 < KR.nm a.2.1.2 + KR.r0 := fun A m B e _ => by
    obtain ⟨y, my, h, _⟩ := H.mo c G ch (m := m) (e ▸ mem_append_right _ (.head _))
    exact (cv _ (ch y my).1 m h).imp_right fun ⟨w, a, b⟩ => .inl ⟨w, a, fun y q => by simp only [cl2, Bool.and_eq_true, decide_eq_true_eq] at q; exact Nat.lt_of_lt_of_le b q.1.2⟩
  have home : ∀ p ∈ s.KL, Home KR cl2 1 p.2 := by unfold Home; decide +kernel
  have duty : ∀ p ∈ s.KL, ∀ m ∈ p.2.ms, KR.kx m.1.2 = 1 → m.items.countP cl2 ≠ 0 → m.2.2.past.countP cl2 + m.items.countP cl2 ≤ 2 := by decide +kernel
  have key : ∀ j < 16, pkk 2 1 = (if j = 3 then pkk 1 5 else pkk 2 j) → j = 1 := by decide +kernel
  have late : ∀ p ∈ s.KL, ∀ n ∈ p.1.acts false, co2 n = true → 2 ≤ p.2.date := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ps, ch, H.payX c G ch (one 1) home duty cover,
    (H.pay (co := co2) c G ch (one 1) lv home duty cover (fun p m n mn y f l d a => ?_) fun n a => ?_).2, ?_⟩
  · obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 f
    have k : KR.kx y = 1 := key _ (of_decide_eq_true u) ((beq_iff_eq.1 (Bool.and_eq_true_iff.1 a).1).symm.trans (beq_iff_eq.1 v))
    exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 k, decide_eq_true (d ▸ late p m n mn a)⟩, l⟩
  · have a : n.pk = pkk 2 1 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 a).1; rw [a]; exact ⟨.inl (by decide +kernel), fun j e => by cases (beq_iff_eq.1 e : j = 5); decide +kernel⟩
  · obtain ⟨_, y, my, g, a, b, d, _⟩ := H.heldX c G ch (one 1) lv (fun _ => kO_isD) (by decide +kernel) (by decide +kernel) mz f up
    exact ⟨y, my, g, a, b, d⟩
/-- carry and Lead.pass applied to requests of the story -/
theorem live_K : (∃ p ∈ (sK false).KL, ∃ h k y c, let x := Kx.carry oo KR h k y c p.2.sds
      pass no (krule oo no false cfLine KR true au1 kx0 p.1 x ++ klive oo no false cfLine KR kO.P au1 vr1 kx0 (· == 5) [5, 0] p.1 x) = true) ∧
    ∃ p ∈ (sK false).KL, ∃ h l s I y c, I.length = 5 ∧ pass no (krule oo no false cfLine KR true au1 kx0 p.1 (Kx.plain oo KR h l s I y c p.2.sds)) = true := by
  let Q (p : Kp Nat) (c : Cg Nat) (m : Note Nat) (y : It Nat) := whole p.1 = true ∧ p.1.acts false = [c.n, m] ∧ c.n ≠ m ∧ m.pk ≠ zero oo ∧ other oo no cfLine p.2.sds m = true ∧ KR.fit m y = true ∧ KR.pay p.1.hd [] = true ∧ KR.isL y = true
  constructor
  · obtain ⟨p, mp, h, _, k, _, y, _, c, _, m, _, r, _, ⟨w, u, b1, b2, b3, b4, b5, b6⟩, ⟨a1, a2, a3, a4, i, v⟩, ⟨k1, k2, n, d⟩, c2, c3, c4, c5, ⟨fe, c6, c8⟩, g⟩ : ∃ p ∈ (sK false).KL, ∃ h ∈ p.2.leads, ∃ k ∈ p.2.orgs, ∃ y ∈ p.2.lines,
        ∃ c ∈ p.2.chgs, ∃ m ∈ p.1.acts false, ∃ r ∈ h.rs, Q p c m y ∧ (h.n.psi = padL oo no (oo.H DomainTagNumber.r [h.ev.tau, h.ev.g oo au1]) h.xs (h.D oo) ∧ cfLine h.cs = true ∧ h.n.rcm = rcmOf oo (tk, h.cs) h.n.psi ∧
        h.rs = [r] ∧ p.1.acts true = [h.n] ∧ req oo false au1 p.1 = [(kx0 k.1, k.2)]) ∧ (KR.kx (KR.o0 k.1) = k.1 ∧ KR.kx y = k.1 ∧ KR.nm y = KR.nm (KR.o0 k.1) + 1 ∧ KR.dt (KR.o0 k.1) ≤ KR.dt y) ∧
        c.n.pk = (pakV oo au1 vr1 5).pk oo kO.P ∧ c.rho = oo.H DomainTagNumber.r [c.ev.tau, c.ev.g oo au1] ∧ cfLine c.cs = true ∧ c.n.rcm = rcmOf oo (tk, c.cs) c.n.psi ∧ (∃ fe ∈ (p.1.chg oo kO.P).toList, fe.pk = (pakV oo au1 vr1 0).pk oo kO.P) ∧
        ∀ g ∈ (Kx.carry oo KR h k y c p.2.sds).chgs, c.n.psi = padL oo no c.rho c.xs (g.D oo (rsOf oo KR (Kx.carry oo KR h k y c p.2.sds))) := by decide +kernel
    exact ⟨p, mp, h, k, y, c, carry a1 a2 a3 a4 rfl w i v u b1 b2 b3 b4 b5 b6 k1 k2 n d rfl c2 c3 c4 c5 (Option.mem_toList.1 c6) rfl c8 g⟩
  · obtain ⟨p, mp, h, _, z, _, c, _, m, _, ⟨w, u, b1, b2, b3, b4, b5, b6⟩, a, l, i, k, n, d, g⟩ : ∃ p ∈ (sK false).KL, ∃ h ∈ p.2.leads, ∃ z ∈ p.2.ms, ∃ c ∈ p.2.chgs, ∃ m ∈ p.1.acts false,
        Q p c m z.2.1.2 ∧ Lead oo cfLine au1 h z.1 z.2.2.path (z.2.2.past ++ [it 1]) ∧ (z.2.2.past ++ [it 1]).length = 5 ∧ h.n ∈ p.1.acts true ∧ KR.kx z.2.1.2 = KR.kx z.1.2 ∧
        KR.nm z.2.1.2 = KR.nm z.1.2 + 1 ∧ KR.dt z.1.2 ≤ KR.dt z.2.1.2 ∧ let x := Kx.plain oo KR h z.1 z.2.2.path (z.2.2.past ++ [it 1]) z.2.1.2 c p.2.sds
        ∀ g ∈ x.chgs, c.n.psi = padL oo no c.rho c.xs (g.D oo (rsOf oo KR x)) := by unfold Lead; decide +kernel
    exact ⟨p, mp, h, _, _, _, _, c, l, a.pass rfl w i u b1 b2 b3 b4 b5 b6 k n d g⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.pay_K
#print axioms LedgerRules.Safe.Demo.live_K
