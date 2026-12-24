import LeftOrRightTable
import CreditOracle
/-! (1) The credit oracle inside the table game. (2) Address unlinkability: two worlds assign the issued addresses to different accounts, and the attacker also sees transactions. -/
set_option linter.unusedSectionVars false
namespace WalletSymbolic
open Tm
section gen
variable [Sc]

section
variable {S W : Type} {m : S → Nat} {md : S → Nat → Mode} {H U : Tm → Prop}
theorem bas_shape {F : Fam S W} {op} (o : F.Ok H U m md op) (x : Idx m md ⊕ W × Nat) :
    idOf (F.bas op x) ≠ none ∨ ∃ y, F.bas op x = h .nf y ∨ F.bas op x = h .salt y ∨ F.bas op x = h .lk y := by
  rcases x with x | ⟨w, _ | j⟩
  · rcases id_hd (o.ok _ _ x.2.1) x.2.2 with u | u
    · left; intro e; cases u.symm.trans e
    · obtain ⟨y, v⟩ := nf_head (p := F.P x.1.1 x.1.2.1) (r := F.r x.1.1) (i := x.1.2.1) u.1
      exact .inr ⟨y, .inl v⟩
  · exact .inr ⟨_, .inr (.inl rfl)⟩
  · simp only [Fam.bas, Fam.xh]; split
    · exact .inr ⟨_, .inr (.inl rfl)⟩
    · exact .inr ⟨_, .inr (.inr rfl)⟩
theorem bas_pat {F G : Fam S W} {op} (oF : F.Ok H U m md op) (oG : G.Ok H U m md op)
    (pat : ∀ x y : Idx m md, x.1.2.2.isNf → y.1.2.2.isNf → (F.hd x = F.hd y ↔ G.hd x = G.hd y)) :
    ∀ x y : Idx m md ⊕ W × Nat, F.bas op x = F.bas op y ↔ G.bas op x = G.bas op y := by
  rintro (x | x) (y | y)
  · refine ⟨fun e => ?_, fun e => ?_⟩
    · rcases hd_inj F oF.ok x y e with rfl | ⟨a, b⟩; rfl; exact (pat x y a b).1 e
    · rcases hd_inj G oG.ok x y e with rfl | ⟨a, b⟩; rfl; exact (pat x y a b).2 e
  · exact ⟨fun e => (xh_ne oF x y e).elim, fun e => (xh_ne oG x y e).elim⟩
  · exact ⟨fun e => (xh_ne oF y x e.symm).elim, fun e => (xh_ne oG y x e.symm).elim⟩
  · exact ⟨fun e => xh_inj F e ▸ rfl, fun e => xh_inj G e ▸ rfl⟩
end

namespace Game
variable {S W : Type} {g : Game S W}
theorem okF (f : g.Fair) : g.F.Ok g.P.H g.U g.m g.md g.op :=
  ⟨fun _ => coins f (.inl rfl), fun s i l => row_ok f (.inl rfl) (f.rowF s i l), fun _ => e_ok f (.inl rfl), fun _ => Pol.H_free rfl⟩
theorem okG (f : g.Fair) : g.G.Ok g.P.H g.U g.m g.md g.op :=
  ⟨fun _ => coins f (.inr rfl), fun s i l => row_ok f (.inr rfl) (f.rowG s i l), fun _ => e_ok f (.inr rfl), fun _ => Pol.H_free rfl⟩
theorem cs (f : g.Fair) {F : Fam S W} (o : F.Ok g.P.H g.U g.m g.md g.op) : CS g.P.H g.U (F.bas (m := g.m) (md := g.md) g.op) where
  side := side (fun s u => by obtain ⟨t, x, a, b, _⟩ := hU f s u; exact ⟨t, x, a, b⟩) o
  has := fun x => (fine_bas o x).2.2
  tags := fun s u => by obtain ⟨t, x, a, _, b⟩ := hU f s u; exact ⟨t, x, a, by grind⟩
  nobl := fun i x w y => by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    (rcases bas_shape o i with u | ⟨_, u⟩ <;> rw [e] at u
     · exact u rfl
     · simp [pkOf] at u)
/-- In the table game, an account with hidden ivk answers a credit query alike in both worlds, unless c or cm is copied. -/
theorem table_credit (f : g.Fair)
    (pat : ∀ x y : Idx g.m g.md, x.1.2.2.isNf → y.1.2.2.isNf → (g.F.hd x = g.F.hd y ↔ g.G.hd x = g.G.hd y))
    {b} (hb : ¬ g.P.gIv b) {it it' : Item} {o o'} (a : o ∈ it.outs) (a' : o' ∈ it'.outs)
    (q : ORel (Rel g.C (g.F.bas (m := g.m) (md := g.md) g.op) (g.G.bas g.op)) o o')
    (nc : ∀ i, o.c ≠ g.F.bas (m := g.m) (md := g.md) g.op i ∧ o.cm ≠ g.F.bas g.op i) :
    ansIn (acct b).ow (acct b).iv o = ansIn (acct b).ow (acct b).iv o' :=
  have cl : ∀ {t}, plain t = true → Cl g.U t := fun p s u => by obtain ⟨t, y, rfl, _, e⟩ := hU f s u; exact plain_sub e p
  credit_in (cs f (okF f)) (cs f (okG f)) (bas_pat (okF f) (okG f) pat) (cl rfl) (cl rfl) (Pol.b_dk.2 hb)
    (rho_in_ad a) (rho_in_ad a') q nc
theorem table_credit_own (f : g.Fair)
    (pat : ∀ x y : Idx g.m g.md, x.1.2.2.isNf → y.1.2.2.isNf → (g.F.hd x = g.F.hd y ↔ g.G.hd x = g.G.hd y))
    {b} (hb : ¬ g.P.gChg b) {it it' : Item} {o o'} (a : o ∈ it.outs) (a' : o' ∈ it'.outs)
    (q : ORel (Rel g.C (g.F.bas (m := g.m) (md := g.md) g.op) (g.G.bas g.op)) o o')
    (nc : ¬ OwnExc (g.F.bas (m := g.m) (md := g.md) g.op) (acct b).chg o)
    (nc' : ¬ OwnExc (g.G.bas (m := g.m) (md := g.md) g.op) (acct b).chg o') :
    Own (acct b).chg (acct b).ow o = Own (acct b).chg (acct b).ow o' :=
  credit_own (cs f (okF f)) (cs f (okG f)) (bas_pat (okF f) (okG f) pat)
    (fun s u => by obtain ⟨t, y, rfl, _, e⟩ := hU f s u; exact plain_sub e rfl) (Pol.b_chg.2 hb)
    (rho_in_ad a) (rho_in_ad a') q nc nc'
end Game

/-! Replay: a session whose coins repeat is the same build (V fixes the plans), so it repeats handles; that keeps equivalence. -/
theorem replay_same {z hk x ps z' hk' x' ps'} (e : coin z hk x ps = coin z' hk' x' ps') : ps = ps' := (V_inj (coin_iff.1 e).2.2).2
def Rc.map {C J J'} (π : J → J') : Rc C J → Rc C J'
  | .known t c => .known t c
  | .var j => .var (π j)
  | .pair a b => .pair (a.map π) (b.map π)
  | .h t a => .h t (a.map π)
  | .msk a b => .msk (a.map π) (b.map π)
  | .siv a b => .siv (a.map π) (b.map π)
  | .ek a b => .ek (a.map π) (b.map π)
  | .enc a b c d => .enc (a.map π) (b.map π) (c.map π) (d.map π)
  | .des o a b => .des o (a.map π) (b.map π)
theorem Rc.eval_map {C J J'} (π : J → J') (φ : J' → Tm) (a : Rc C J) : (a.map π).eval φ = a.eval (φ ∘ π) := by
  induction a <;> simp_all [Rc.map, Rc.eval]
theorem SE.repeat {C J J'} {φ ψ : J' → Tm} (e : SE C φ ψ) (π : J → J') : SE C (φ ∘ π) (ψ ∘ π) := fun a b => by
  simpa only [Rc.eval_map] using e (a.map π) (b.map π)

inductive AF | pk | sg | e | d
def Addr.part (A : Addr) : AF → Tm | .pk => A.pk | .sg => A.sg | .e => A.e | .d => A.d
/-- d = F(dk; x): x = fresh bytes, an index (the PRP is modelled as a PRF) or the default -/
def Acct.dv (B : Acct) (x : Tm) : Tm := h .dv (dkOf B.iv B.ow ⊗ x)
def Acct.iss (B : Acct) (x : Tm) : Addr := B.addr (B.dv x)
/-- an issued address whose dt and bl are hidden, not seen before -/
structure AOK (H U : Tm → Prop) (B : Acct) (d : Tm) : Prop where
  dt : Bd H (dtOf B.iv B.ow)
  sd : Bd H (sdOf (dtOf B.iv B.ow))
  dk : Bd H (dkOf B.iv B.ow)
  bl : Bd H (blOf B.iv B.ow (B.dv d))
  u : U (B.dv d)
  us : U (sdOf (dtOf B.iv B.ow))
  x : ¬ H (B.iss d).pk ∧ ¬ H (B.iss d).sg ∧ ¬ H (B.dv d)
theorem fine_addr {H U B d} (a : AOK H U B d) : ∀ x, Fine H U ((B.iss d).part x)
  | .pk => ⟨fun y => a.x.1 y.2, .inr a.bl, _, a.u, by simp [Addr.part, Acct.iss, Acct.addr, mkAddr, pkOf, blOf, bkOf, Sub]⟩
  | .sg => ⟨fun y => a.x.2.1 y.2, .inl a.dt, _, a.u, by simp [Addr.part, Acct.iss, Acct.addr, mkAddr, sgOf, Sub]⟩
  | .e => ⟨id, a.sd, _, a.us, by simp [Addr.part, Acct.iss, Acct.addr, mkAddr, ekOf, Sub]⟩
  | .d => ⟨fun y => a.x.2.2 y.2, .inl a.dk, _, a.u, Sub.refl _⟩
theorem part_inj {B B' : Acct} {d d' x x'} : (B.iss d).part x = (B'.iss d').part x' ↔
    x = x' ∧ ((B = B' ∧ d = d') ∨ (x = .e ∧ (B.iss d).e = (B'.iss d').e)) := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, e⟩⟩; rfl; exact e⟩
  have := @ow_inj _ B B'
  cases x <;> cases x' <;> first | exact ⟨rfl, .inr ⟨rfl, e⟩⟩ |
    (simp [Addr.part, Acct.iss, Acct.dv, Acct.addr, mkAddr, ekOf, pkOf, blOf, bkOf, sgOf, dtOf, dkOf, sdOf] at e <;> simp_all)
section
variable {S W Y : Type} {m : S → Nat} {md : S → Nat → Mode} {H U : Tm → Prop}
def basIdx (F : Fam S W) (op : W → Nat → Bool) (f : Y → Acct) (d : Y → Tm) : (Idx m md ⊕ W × Nat) ⊕ Y × AF → Tm
  | .inl x => F.bas op x
  | .inr y => ((f y.1).iss (d y.1)).part y.2
def frameShown (F : Fam S W) (op : W → Nat → Bool) (f : Y → Acct) (d : Y → Tm) : (Shown m md ⊕ W × Nat ⊕ W × Nat) ⊕ Y → Tm
  | .inl x => F.frame op x
  | .inr y => ((f y).iss (d y)).pk ⊗ ((f y).iss (d y)).body ⊗ ((f y).iss (d y)).au
theorem sideFam (hU : ∀ s, U s → ∃ g x, s = h g x ∧ Bd H x) {F : Fam S W} {op} (o : F.Ok H U m md op) {f : Y → Acct} {d}
    (a : ∀ y, AOK H U (f y) (d y)) : Side H (Com H U) (basIdx (m := m) (md := md) F op f d) :=
  have z : ∀ x, Fine H U (basIdx (m := m) (md := md) F op f d x) := fun
    | .inl x => fine_bas o x
    | .inr y => fine_addr (a y.1) y.2
  ⟨com_closed hU, fun _ c => c.1, fun x => (z x).1,
    fun x _ c n => by obtain ⟨s, u, y⟩ := (z x).2.2; exact c.2 s u (y.trans n), fun x => (z x).2.1⟩
theorem bas_ne {F : Fam S W} {op} (o : F.Ok H U m md op) (x : Idx m md ⊕ W × Nat) (B : Acct) (d y) :
    F.bas op x ≠ (B.iss d).part y := fun e => by
  rcases bas_shape o x with u | ⟨_, u⟩ <;> rw [e] at u
  · exact u (by cases y <;> rfl)
  · cases y <;> simp [Addr.part, Acct.iss, Acct.dv, Acct.addr, mkAddr, ekOf, pkOf, sgOf] at u
theorem patFam {F G : Fam S W} {op} (oF : F.Ok H U m md op) (oG : G.Ok H U m md op) {f g : Y → Acct} {d d' : Y → Tm}
    (pat : ∀ x y : Idx m md, x.1.2.2.isNf → y.1.2.2.isNf → (F.hd x = F.hd y ↔ G.hd x = G.hd y))
    (pa : ∀ y z, (f y = f z ∧ d y = d z) ↔ (g y = g z ∧ d' y = d' z))
    (pe : ∀ y z, ((f y).iss (d y)).e = ((f z).iss (d z)).e ↔ ((g y).iss (d' y)).e = ((g z).iss (d' z)).e) :
    ∀ x y : (Idx m md ⊕ W × Nat) ⊕ Y × AF, basIdx F op f d x = basIdx F op f d y ↔ basIdx G op g d' x = basIdx G op g d' y := by
  rintro (x | x) (y | y)
  · exact bas_pat oF oG pat x y
  · exact ⟨fun e => (bas_ne oF _ _ _ _ e).elim, fun e => (bas_ne oG _ _ _ _ e).elim⟩
  · exact ⟨fun e => (bas_ne oF _ _ _ _ e.symm).elim, fun e => (bas_ne oG _ _ _ _ e.symm).elim⟩
  · have := pa x.1 y.1
    have := pe x.1 y.1
    simp only [basIdx, part_inj]; grind
/-- Equal leakage with the owners of any number of issued addresses and their indices changed (only "same address" and "same ek" show;
under MK the latter is the scope). Sealed payments of the builds may go to these addresses. -/
theorem unlinkable (hU : ∀ s, U s → ∃ g x, s = h g x ∧ Bd H x) {F G : Fam S W} {op}
    (oF : F.Ok H U m md op) (oG : G.Ok H U m md op) {f g : Y → Acct} {d d' : Y → Tm}
    (aF : ∀ y, AOK H U (f y) (d y)) (aG : ∀ y, AOK H U (g y) (d' y))
    (pa : ∀ y z, (f y = f z ∧ d y = d z) ↔ (g y = g z ∧ d' y = d' z))
    (pe : ∀ y z, ((f y).iss (d y)).e = ((f z).iss (d z)).e ↔ ((g y).iss (d' y)).e = ((g z).iss (d' z)).e)
    (ag : ∀ s i, i < m s → Agree (Com H U) (Rel (Com H U) (basIdx (m := m) (md := md) F op f d) (basIdx G op g d')) (F.P s i) (G.P s i) (md s i))
    (st : ∀ w i, op w i = true → G.st w i = F.st w i ∧ Com H U (F.st w i))
    (pat : ∀ x y : Idx m md, x.1.2.2.isNf → y.1.2.2.isNf → (F.hd x = F.hd y ↔ G.hd x = G.hd y)) :
    SE (Com H U) (frameShown (m := m) (md := md) F op f d) (frameShown G op g d') := by
  refine static_equiv (sideFam hU oF aF) (sideFam hU oG aG) (patFam oF oG pat pa pe) ?_
  have ch := Rel.chal (C := Com H U) (L := basIdx (m := m) (md := md) F op f d) (R := basIdx G op g d')
  rintro ((⟨⟨s, i, x⟩, l, ⟨f, e⟩ | a⟩ | x | ⟨w, i⟩) | y)
  · cases e
    exact rel_fld (r := F.r s) (s := G.r s) (i := i) (fun n => com_closed hU _ (.num n)) (ag s i l) (fun x a => ch (.inl (.inl ⟨(s, i, x), l, a⟩))) f
  · exact ch (.inl (.inl ⟨(s, i, x), l, a⟩))
  · exact ch (.inl (.inr x))
  · have := ch (.inl (.inr (w, i+1)))
    cases e : op w i <;> simp only [basIdx, Fam.bas, Fam.xh, e] at this
    · exact this
    · exact .h _ (.pair this (.ofEq (st w i e)))
  · have b := Rel.pair (ch (.inr (y, .d))) (.pair (ch (.inr (y, .sg))) (ch (.inr (y, .e))))
    exact .pair (ch (.inr (y, .pk))) (.pair b (.h _ (.pair (ch (.inr (y, .pk))) b)))
end
/-! Mints: payee, miner and text are hidden; height, rank, parent and value are public and equal. Not composed with cells. -/
structure MP where
  (ovk r text : Tm)
  A : Addr
  kp : Bool
inductive MF | N | cm | c | out | mem
def MP.mint (p : MP) (pos prev : Tm) (mu i : Nat) : Mint := mkMint p.ovk p.A pos prev mu (nonce p.r i) p.text (fsOf p.r i p.kp)
def Mint.part (m : Mint) : MF → Tm | .N => m.N | .cm => m.cm | .c => m.c | .out => m.out | .mem => m.mem
structure MOK (H U : Tm → Prop) (p : MP) : Prop where
  co : Coins H U p.r
  o : Bd H p.ovk ∨ p.kp = false
  l : Locked w0 H p.A.e
  hid : ∀ g x, g = Tag.mu ∨ g = .note ∨ g = .rcm → Sub p.r x → H (h g x)
theorem fine_mint {H U p pos prev mu i} (a : MOK H U p) (x) : Fine H U ((p.mint pos prev mu i).part x) := by
  have n : Sub p.r (adMint (pos ⊗ prev) mu (nonce p.r i)) := by simp [adMint, nonce, Sub]
  have m : Bd H (muOf p.ovk (adMint (pos ⊗ prev) mu (nonce p.r i)) p.A.adr (fsOf p.r i p.kp)) :=
    ⟨bad_arg a.co a.o _ _, a.hid _ _ (by simp) (by simp [Sub, n])⟩
  have k : Bd H (kPay p.ovk p.A (adMint (pos ⊗ prev) mu (nonce p.r i)) (fsOf p.r i p.kp)) :=
    ⟨.inl m, a.hid _ _ (by simp) (by simp [Sub, n])⟩
  have s : Sub p.r (kPay p.ovk p.A (adMint (pos ⊗ prev) mu (nonce p.r i)) (fsOf p.r i p.kp)) := by simp [kPay, kNote, Sub, n]
  cases x
  · exact fine_r a.co (by simp)
  · exact (fine_note (ad := p.r) (t := p.r) a.co k s).1 (a.hid _ _ (by simp) (by simp [Sub, s]))
  · exact ⟨fun x => x.elim (fun x => x.1 m) (fun x => x.2 a.l), ⟨m, a.l⟩, _, a.co.u,
      by simp [Mint.part, MP.mint, mkMint, encOf, Sub, n]⟩
  · have : ∀ cm, Bd H (opad p.ovk (adMint (pos ⊗ prev) mu (nonce p.r i)) cm (fsOf p.r i p.kp)) := fun _ =>
      ⟨bad_arg a.co a.o _ _, a.co.hid .out _ (by simp) (by simp [Sub, n])⟩
    exact ⟨fun x => x.elim (fun x => x.2 (this _)) (fun x => x.1), this _, _, a.co.u,
      by simp [Mint.part, MP.mint, mkMint, opad, Sub, n]⟩
  · exact (fine_note a.co k s).2.2
theorem mint_inj {p q : MP} {a b c i a' b' c' i' x y} (e : (p.mint a b c i).part x = (q.mint a' b' c' i').part y) :
    p.r = q.r ∧ i = i' ∧ x = y := by
  cases x <;> cases y <;>
  simp [Mint.part, MP.mint, mkMint, nonce, cmOf, cmRaw, encOf, opad, memOf, adMint] at e <;> simp_all
theorem mints_hidden {H U Y} (hU : ∀ s, U s → ∃ g x, s = h g x ∧ Bd H x) {p q : Y → MP} (pos prev : Y → Tm) (mu i : Y → Nat)
    (a : ∀ y, MOK H U (p y)) (b : ∀ y, MOK H U (q y))
    (ip : ∀ y z, (p y).r = (p z).r → i y = i z → y = z) (iq : ∀ y z, (q y).r = (q z).r → i y = i z → y = z) :
    SE (Com H U) (fun x : Y × MF => ((p x.1).mint (pos x.1) (prev x.1) (mu x.1) (i x.1)).part x.2)
      (fun x => ((q x.1).mint (pos x.1) (prev x.1) (mu x.1) (i x.1)).part x.2) := by
  have sd : ∀ {p : Y → MP}, (∀ y, MOK H U (p y)) →
      Side H (Com H U) (fun x : Y × MF => ((p x.1).mint (pos x.1) (prev x.1) (mu x.1) (i x.1)).part x.2) := fun a =>
    ⟨com_closed hU, fun _ c => c.1, fun x => (fine_mint (a _) _).1,
      fun x _ c n => by obtain ⟨s, u, y⟩ := (fine_mint (a x.1) x.2).2.2; exact c.2 s u (y.trans n), fun x => (fine_mint (a _) _).2.1⟩
  refine static_equiv (sd a) (sd b) ?_ fun j => .chal j
  rintro ⟨y, f⟩ ⟨z, g⟩
  refine ⟨fun e => ?_, fun e => ?_⟩ <;> obtain ⟨u, v, w⟩ := mint_inj e
  · cases ip y z u v; cases w; rfl
  · cases iq y z u v; cases w; rfl
/-- sanity: MOK holds with nothing revealed -/
example (a b : Nat) : MOK (Pol.H ⟨w0, fun _ _ => False, fun t _ => t ≠ .nf, fun _ => False⟩) (· = hedgedSalt (nm 0) (hkOf a) (num 0))
    ⟨(acct a).ovk, hedgedSalt (nm 0) (hkOf a) (num 0), num 0, (acct b).addr (num 0), true⟩ :=
  ⟨⟨rfl, ⟨.inr (.inl ⟨id, fun ⟨_, _, x⟩ => x⟩), rfl, nofun⟩,
    by rintro _ x (rfl | rfl | rfl | rfl | rfl) <;> first | exact Pol.H_free rfl | exact fun y => y.2 rfl,
    by rintro _ x (rfl | rfl | rfl | rfl | rfl | rfl) _ <;> exact ⟨rfl, nofun⟩⟩,
   .inl (Pol.b_ovk.2 (by simp [Pol.gOvk, Pol.gZ, Pol.gSeed])), Pol.b_sd.2 (by simp [Pol.gDt, Pol.gIv, Pol.gZ, Pol.gSeed]),
   by rintro _ x (rfl | rfl | rfl) _ <;> exact ⟨rfl, nofun⟩⟩
end gen
/-! sanity (diversified DK): addresses of index 0, 1, 2, .. of account 0 against the index-0 address of accounts 0, 1, 2, ..; prv, chg, ovk, hk of every account revealed -/
namespace AddressUnlinking
def P : Pol := ⟨w0, fun _ l => l = .prv ∨ l = .chg ∨ l = .ovk ∨ l = .hk, fun t _ => t = .bl ∨ t = .blo, fun _ => False⟩
def U (t : Tm) : Prop := ∃ a n, t = (acct a).dv (num n) ∨ t = sdOf (dtOf (acct a).iv (acct a).ow)
def E : Fam Empty Empty := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
theorem aok [Sc] a n : AOK P.H U (acct a) (num n) :=
  have z : ¬ P.gDt a := by simp [P, Pol.gDt, Pol.gIv, Pol.gZ, Pol.gSeed]
  ⟨Pol.b_dt.2 z, Pol.b_sd.2 z, Pol.b_dk.2 fun y => z (.inr y), ⟨.inl ⟨.inl (Pol.b_dk.2 fun y => z (.inr y)), rfl, .inl rfl⟩, rfl, .inr rfl⟩,
    ⟨a, n, .inl rfl⟩, ⟨a, n, .inr rfl⟩, fun y => (by simpa [P] using y.2), Pol.H_free rfl, fun y => (by simpa [P] using y.2)⟩
theorem hU [Sc] : ∀ s, U s → ∃ g x, s = h g x ∧ Bd P.H x := by
  rintro _ ⟨a, n, rfl | rfl⟩
  · exact ⟨_, _, rfl, .inl (aok a n).dk⟩
  · exact ⟨_, _, rfl, (aok a n).dt⟩
section
attribute [local instance] scDiv
theorem sane : SE (Com P.H U) (frameShown (m := nofun) (md := nofun) E nofun (fun _ => acct 0) num) (frameShown E nofun acct fun _ => num 0) :=
  have o : E.Ok P.H U nofun nofun nofun := ⟨nofun, nofun, nofun, fun _ => Pol.H_free rfl⟩
  unlinkable hU o o (aok 0) (fun n => aok n 0)
    (fun _ _ => by simp [acct, skOf])
    (fun _ _ => by simp [Acct.iss, Acct.addr, mkAddr, ekOf, Sc.rr, Acct.dv, sdOf, dtOf, dkOf, sgOf]) nofun nofun (fun x => nomatch x.1.1)
end
section
attribute [local instance] scMK
/-- MK: eight addresses of one account in eight scopes against eight accounts; two addresses in one scope are linked -/
theorem saneMK : SE (Com P.H U) (frameShown (m := nofun) (md := nofun) E nofun (fun _ => acct 0) fun y : Fin 8 => num y)
    (frameShown E nofun (fun y => acct y) fun _ => num 0) :=
  have o : E.Ok P.H U nofun nofun nofun := ⟨nofun, nofun, nofun, fun _ => Pol.H_free rfl⟩
  unlinkable hU o o (fun n => aok 0 n) (fun n => aok n 0) (fun _ _ => by simp [acct, skOf])
    (fun y z => by simp [Acct.iss, Acct.addr, mkAddr, ekOf, Sc.rr, Acct.dv, sdOf, dtOf]; omega) nofun nofun (fun x => nomatch x.1.1)
theorem scope_links {C : Tm → Prop} : ¬ SE C (fun y : Nat => ((acct 0).iss (num y)).e) (fun y => ((acct y).iss (num y)).e) := fun e => by
  have := (e (.var 0) (.var 8)).2.1 rfl
  simp [Rc.eval, Acct.iss, Acct.addr, mkAddr, ekOf, sdOf, dtOf] at this
end
variable [Sc]
theorem knows a : Com P.H U (key a .prv) ∧ Com P.H U (key a .chg) := by
  refine ⟨⟨Pol.giv_good (P := P) (.key (.inl rfl)), ?_⟩, ⟨Pol.giv_good (P := P) (.key (.inr (.inl rfl))), ?_⟩⟩ <;>
  (rintro _ ⟨b, n, rfl | rfl⟩ <;> simp [key, prvOf, Sub, Acct.dv, sdOf, acct, skOf, Acct.ow, Acct.chg, Acct.nk, Acct.vs,
    Acct.pol, Acct.l15, Acct.fill, Acct.Z])
/-- negative: dtk links addresses -/
theorem dtk_links {C : Tm → Prop} (c : C (dtOf (acct 0).iv (acct 0).ow)) (n : C (num 1)) :
    ¬ SE C ((acct 0).addr (num 1)).part ((acct 1).addr (num 1)).part := fun e => by
  have := (e (.h .sg (.pair (.known _ c) (.known _ n))) (.var .sg)).2.1 rfl
  simp [Rc.eval, Addr.part, Acct.addr, mkAddr, sgOf, dtOf] at this
/-- negative: with bl = d (rule deleted), ow (so prv) links addresses -/
theorem bl_is_d {C : Tm → Prop} (c : C (acct 0).ow) (n : C (num 1)) :
    ¬ SE C (fun _ : Unit => pkOf (acct 0).ow (num 1)) (fun _ => pkOf (acct 1).ow (num 1)) := fun e => by
  have := (e (.h .pk (.pair (.known _ c) (.known _ n))) (.var ())).2.1 rfl
  simp [Rc.eval, pkOf] at this
end AddressUnlinking
end WalletSymbolic
