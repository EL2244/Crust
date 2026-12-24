import SeedRecovery.AttackScripts
import SeedRecovery.NodeLink
import SeedRecovery.FeeNoteRecord
/-! From Boolean tests on a scene to the premises of the two main theorems. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam
def FD : Fam o P HD := .const box ND kD.ok
abbrev nfD := (FD.N 0).nfC
def Sc.cm (s : Sc) : List (Blk Nat × List (Mt Nat)) := s.ch.map (·, [])
def Sc.bk (s : Sc) : List (Bk Nat) := s.ch.reverse.map Ex.bk
def Sc.lx (s : Sc) := lvX FD 2 ixD lnD s.bk s.cm
def runS : List (MB Nat) → Option (St Nat (HD.S Nat))
  | [] => some (genesis o P HD)
  | b :: r => (runS r).bind fun s => (applyS o P HD FD.sch s b).toOption
theorem runS_ok : ∀ {ch s}, runS ch = some s → ChainS o P HD FD.sch ch s
  | [], _, e => by cases e; exact .nil
  | b :: r, s, e => by
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 e
    refine .cons (runS_ok a) ?_
    cases q : applyS o P HD FD.sch s0 b <;> rw [q] at e <;> cases e; rfl
/-- the node accepts under rule IX; each fact has a true witness whose signature is in the log -/
def Sc.node (s : Sc) : Bool := (runS (mbX o (exX o FD.at' 2 ixD lnD s.bk) s.cm)).isSome && decide (OneUse s.ch) && s.bk.all (fun B => B.bs.length < 2 ^ 64 && B.nl < 2 ^ 64) &&
  s.X.all (trueLog kD HD s.log) && s.ch.all (·.flatten.all fun y => (y.1.facts o P y.2.2).all ((s.X.map (·.1)).contains ·))
def Sc.floor (s : Sc) : Bool := s.X.all fun | (.v x, .v _ w) => s.fl.any fun r => r.p.length == P.dH && P.ok (flr (val o) x w r) | _ => true
def back (f : Nat) : Option Nat := some f
def Sc.pinned (s : Sc) : Bool := s.bods.zipIdx.all fun B => B.1.all fun b => s.prs.any fun p => let e := p.pin; let h := b.till.toNat - e.2.1
  e.2.1 ≤ b.till.toNat && h ≤ B.2 && p.ev.X == rtOf o P s.lx h && b.lane == pinW o e.1 e.2.1 (ancOf (val o) P e.2.2.1 p.ev.X e.2.2.2.1 e.2.2.2.2)
def Pr.evP (p : Pr) : Evd Nat (Nat × Nat × U × Nat × Nat) (Cl Nat) := ⟨p.ev.X, p.ev.z, p.pin, p.ev.ys⟩
def recC (off : List Nat) (s : Sc) (sd : Nat) : List (Call Nat) := (Ver.crs (s.log' off sd)).flatMap fun x =>
  crC o (XD off) (au sd) (vr sd) x ++ [0, 1].flatMap (nfD ((pakV o (au sd) (vr sd) x.j).mkk o P x.nt))
/-- every call of node, provers, devices, SHOW and readers -/
def Sc.D (off : List Nat) (s : Sc) : List (Call Nat) := [clearX FD (exX o FD.at' 2 ixD lnD s.bk) s.cm ++ ixC o FD.at' 2 ixD lnD s.bk, s.X.flatMap (witC ND.sc), s.fl.flatMap (flrC o),
  s.prs.flatMap (fun p => devC ND.sc (au p.sd) p.q ++ chkC o P (XD off) (bcF o) nfD (au p.sd) (vr p.sd) p.q p.ev ++ pinC o P p.pin p.ev.X),
  adrs.flatMap (fun a => shwC o P (XD off) (au a.1) (vr a.1) a.2), [1, 2].flatMap (recC off s)].flatten
variable {off : List Nat} {s : Sc}
theorem bods_eq : blocks s.cm = s.bods := by simp [blocks, Sc.cm, Sc.bods]
theorem subD : (clearX FD (exX o FD.at' 2 ixD lnD s.bk) s.cm ++ ixC o FD.at' 2 ixD lnD s.bk ⊆ s.D off) ∧ (∀ y ∈ s.X, witC ND.sc y ⊆ s.D off) ∧ (∀ r ∈ s.fl, flrC o r ⊆ s.D off) ∧
    (∀ p ∈ s.prs, (devC ND.sc (au p.sd) p.q ⊆ s.D off ∧ chkC o P (XD off) (bcF o) nfD (au p.sd) (vr p.sd) p.q p.ev ⊆ s.D off) ∧ pinC o P p.pin p.ev.X ⊆ s.D off) ∧
    (∀ a ∈ adrs, shwC o P (XD off) (au a.1) (vr a.1) a.2 ⊆ s.D off) ∧ ∀ sd ∈ [1, 2], ∀ x, .cr x ∈ s.log' off sd → crC o (XD off) (au sd) (vr sd) x ⊆ s.D off := by
  have h := Subset.refl (s.D off)
  conv at h => lhs; simp only [Sc.D, flatten_cons, flatten_nil, append_nil]
  have f {α} {l : List α} {g : α → List (Call Nat)} {D} (h : l.flatMap g ⊆ D) (a) (m : a ∈ l) : g a ⊆ D := fun _ y => h (mem_flatMap.2 ⟨a, m, y⟩)
  obtain ⟨a, h⟩ := append_subset.1 h; obtain ⟨b, h⟩ := append_subset.1 h; obtain ⟨c, h⟩ := append_subset.1 h; obtain ⟨d, h⟩ := append_subset.1 h; obtain ⟨e, h⟩ := append_subset.1 h
  exact ⟨a, f b, f c, fun p m => (append_subset.1 (f d p m)).imp_left append_subset.1, f e, fun sd m x k => (append_subset.1 (f (f h sd m) x (mem_crs.2 k))).1⟩
theorem node_ok (n : s.node = true) : NodeIX FD (s.D off) 2 ixD lnD s.bk s.cm ∧ ∀ l r, l :: r <:+ s.cm → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o P y.2.2,
    ∃ w, (f, w) ∈ s.X ∧ True1 o P HD box (· ∈ s.log) (f, w) := by
  simp only [Sc.node, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, contains_iff_mem, Option.isSome_iff_exists] at n
  obtain ⟨⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩, e⟩ := n
  have m : mints s.cm = [] := by simp [mints, Sc.cm]
  refine ⟨⟨⟨_, runS_ok a⟩, by simp [Sc.bk, blocks, Sc.cm, Ex.bk, Function.comp_def], by decide, fun B k => ⟨(c B k).1, ?_, (c B k).2⟩,
    ⟨by simpa [Sc.cm, Function.comp_def] using b, by simp [m]⟩, by simp [m], subD.1⟩, fun l r u y my f mf => ?_⟩
  · obtain ⟨_, _, rfl⟩ := mem_map.1 k; exact (by decide : 1 < 2 ^ 64)
  · obtain ⟨x, mx, rfl⟩ := mem_map.1 (u.subset (.head _)); obtain ⟨⟨_, w⟩, mz, rfl⟩ := mem_map.1 (e x mx y my f mf)
    exact ⟨w, mz, trueLog_ok _ _ (d _ mz)⟩
section
variable {β} (B : Bs Nat β (Cl Nat)) (bc : BC Nat β (Cl Nat)) (ev : Pr → Evd Nat β (Cl Nat)) (off s)
/-- the premises of the two main theorems but Law and Base: clean calls (among them those of SHOW and the readers), the ledger facts, presses, H1 -/
structure Pre (ins : Nat → Nat → List (Note Nat)) : Prop where
  cx : Cx o P (s.D off)
  facts : Facts o P HD (s.D off) (· ∈ s.log) nfD s.bods ins
  press : ∀ p ∈ s.prs, ∃ ls, Press o P HD (XD off) B (s.D off) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ls
  h1 : ∀ sd ∈ [1, 2], H1 o P HD (XD off) B (s.D off) bc nfD (· ∈ s.log) (au sd) (vr sd)
variable {B bc ev off s}
theorem pre_of {ins} (c : Cx o P (s.D off)) (f : Facts o P HD (s.D off) (· ∈ s.log) nfD s.bods ins) (g : s.signed = true)
    (k : ∀ p ∈ s.prs, (sign o P box (fun _ _ => true) p.sd p.q).isSome = true ∧ ((XD off).check o P HD B (au p.sd) (vr p.sd) p.q (ev p)).isSome = true ∧
      chkC o P (XD off) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ⊆ s.D off) : Pre off s B bc ev ins := by
  have pr : ∀ p ∈ s.prs, ∃ ls, Press o P HD (XD off) B (s.D off) bc nfD (au p.sd) (vr p.sd) p.q (ev p) ls := fun p m =>
    let ⟨a, b, d⟩ := k p m; let ⟨_, a⟩ := Option.isSome_iff_exists.1 a; let ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    ⟨_, ⟨P, HD, ND, box, _, _, _, kD.ok, a, (subD.2.2.2.1 p m).1.1, rfl⟩, b, d⟩
  refine ⟨c, f, pr, fun sd m y l => ?_⟩
  simp only [Sc.signed, all_eq_true, Bool.or_eq_true, bne_iff_ne, any_eq_true, Bool.and_eq_true, beq_iff_eq] at g
  obtain ⟨p, mp, ⟨rfl, t⟩, e⟩ := (g _ l sd m).resolve_left (· rfl)
  exact let ⟨ls, u⟩ := pr p mp; ⟨_, _, ls, u, t, e⟩
end
def Sc.good (off : List Nat) (s : Sc) (t : BT Nat) : Bool := t.ok kD (s.D off) && s.node && s.floor
def no : Nat → Bool := ([] : List Nat).contains
/-- the floor rule and IX. Base is that of the whole climb test. -/
theorem preF {t} (g : s.good off t = true) (h : s.h1 off = true) : ∃ ins, Pre off s (BD off) (bcF o) (·.ev) ins ∧ Base o (bsF o P no 2) (s.D off) (bcF o) s.bods (rtOf o P s.lx) := by
  simp only [Sc.good, Sc.h1, Pr.ok, Sc.floor, Bool.and_eq_true, all_eq_true] at g h
  have c : Cx o P (s.D off) := ⟨BT.nc g.1.1, kD.num, kD.ok⟩
  obtain ⟨n, w⟩ := node_ok (off := off) g.1.2
  obtain ⟨ins, a, b⟩ := n.endF (Sg := (· ∈ s.log)) (g := 0) (off := no) c (fun _ => rfl) fun l r u y my f mf => by
    obtain ⟨x, m, k⟩ := w l r u y my f mf
    refine ⟨x, k, subD.2.1 _ m, ?_⟩
    have := g.2 _ m
    cases f <;> cases x <;> try trivial
    simp only [any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact let ⟨r, p, q, v⟩ := this; ⟨r, q, v, subD.2.2.1 r p⟩
  rw [bods_eq] at a b
  exact ⟨ins, pre_of c a h.2 fun p m => ⟨(h.1 p m).1, (h.1 p m).2, (subD.2.2.2.1 p m).1.2⟩, b⟩
def Sc.goodP (s : Sc) (t : BT Nat) : Bool := t.ok kD (s.D []) && s.node && s.pinned && s.signed && s.prs.all fun p =>
  (sign o P box (fun _ _ => true) p.sd p.q).isSome && ((XD []).check o P HD (bsP o P no 2) (au p.sd) (vr p.sd) p.q p.evP).isSome
/-- the pin rule and IX; no floor row is read -/
theorem preP {t} (g : s.goodP t = true) : ∃ ins, Pre [] s (bsP o P no 2) (bcP o P) (·.evP) ins ∧ Base o (bsP o P no 2) (s.D []) (bcP o P) s.bods (rtOf o P s.lx) := by
  simp only [Sc.goodP, Sc.pinned, Bool.and_eq_true, all_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := g
  have c : Cx o P (s.D []) := ⟨BT.nc g1, kD.num, kD.ok⟩
  obtain ⟨n, w⟩ := node_ok (off := []) g2
  obtain ⟨ins, a, b⟩ := n.endP (Sg := (· ∈ s.log)) (back := back) (off := no) c (fun _ => rfl)
    (fun l r u y my f mf => let ⟨x, m, k⟩ := w l r u y my f mf; ⟨x, k, subD.2.1 _ m⟩) fun z ⟨i, l, e, f⟩ => by
      rw [bods_eq] at e
      obtain ⟨p, m, ⟨⟨u1, u2⟩, u3⟩, u4⟩ := g3 (l, z.t) (mem_zipIdx_iff_getElem?.2 e) _ (mem_of_getElem? f)
      have v := (subD (off := []).2.2.2.1 p m).2; rw [u3] at u4 v
      exact .inr (.inr ⟨p.pin, _, rfl, u1, u2, u4, v⟩)
  rw [bods_eq] at a b
  exact ⟨ins, pre_of c a g4 fun p m => ⟨(g5 p m).1, (g5 p m).2,
    append_subset.2 ⟨(subD.2.2.2.1 p m).2, (append_subset.1 (subD.2.2.2.1 p m).1.2).2⟩⟩, b⟩
end LedgerRules.Safe.Ex
