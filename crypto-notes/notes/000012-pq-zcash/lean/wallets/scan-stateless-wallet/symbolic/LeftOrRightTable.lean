import BuildEquivalence
import KeyLevelSecrecy
/-! The left-or-right theorem in the words of the table: hypotheses on revealed key levels, fresh names and withheld values. Sanity instance, distinguishers. -/
set_option linter.unusedSectionVars false
namespace WalletSymbolic
open Tm

structure Game (S W : Type) where
  R : Nat → Lvl → Prop          -- revealed levels
  SN : Nat → Prop               -- secret names (fresh z, unknown d)
  Wh : Tm → Prop                -- withheld old values: pk, bl of unknown addresses, keys, pads, rcm of old notes, d
  NF : Tm → Prop                -- real nullifiers first shown in the challenge
  m : S → Nat
  md : S → Nat → Mode
  op : W → Nat → Bool
  F : Fam S W
  G : Fam S W
namespace Game
variable [Sc] {S W : Type} (g : Game S W)
def isR (s : S) (r : Tm) : Prop := r = g.F.r s ∨ r = g.G.r s
def isE (w : W) (e : Tm) : Prop := e = g.F.e w ∨ e = g.G.e w
def U (t : Tm) : Prop := (∃ s, g.isR s t) ∨ (∃ w, g.isE w t) ∨ g.NF t
def inner (t : Tm) : Prop := ∃ s r i x, g.isR s r ∧ idOf t = some (Hd.code x |>.1, r, i, Hd.code x |>.2) ∧ ¬ (g.md s i).act x
def Sx : Tag → Tm → Prop
  | .own, x => (∃ s r, g.isR s r ∧ Sub r x) ∨ g.Wh (h .own x)
  | .blo, x => (∃ s r, g.isR s r ∧ Sub r x) ∨ g.Wh (h .blo x)
  | .pad, x => (∃ s r, g.isR s r ∧ Sub r x) ∨ g.Wh (h .pad x)
  | .out, x => (∃ s r, g.isR s r ∧ Sub r x) ∨ g.Wh (h .out x)
  | .mem, x => (∃ s r, g.isR s r ∧ Sub r x) ∨ g.Wh (h .mem x)
  | .fs, x => (∃ s r, g.isR s r ∧ Sub r x) ∨ g.Wh (h .fs x)
  | .hsalt, x => ∃ s, g.isR s (h .hsalt x)
  | .salt, x => ∃ w, g.isE w (h .salt x) ∨ ∃ e i, g.isE w e ∧ h .salt x = saltOf e (i+1) ∧ g.op w i = false
  | .nf, _ => False
  | t, x => g.inner (h t x) ∨ g.Wh (h t x)
def P : Pol := ⟨w0, g.R, g.Sx, g.SN⟩
def C : Tm → Prop := Com g.P.H g.U
def RowN (a : Nat) (x : Option Real) : NfMode → Prop
  | .hid => match x with
    | none => ¬ g.P.gNk a ∨ ¬ g.P.gChg a
    | some n => g.NF (n.nf (acct a))
  | .del => ¬ g.P.gChg a
  | _ => True
def Row1 (a : Nat) : Out1 → Out1Mode → Prop
  | .own _ _, .seal | .own _ _, .delo => ¬ g.P.gChg a
  | .own _ _, .chg => True
  | .own _ _, _ => False
  | .pay _ _ _ _, .ovk => True
  | .pay _ _ _ _, .chg | .pay _ _ _ _, .delo => False
  | .pay _ _ _ kp, .payee => ¬ g.P.gOvk a ∨ kp = false
  | .pay A _ _ kp, .arr => (¬ g.P.gOvk a ∨ kp = false) ∧
      ∃ b d, A = (acct b).addr d ∧ ¬ g.P.gIv b ∧ g.Wh A.pk ∧ g.Wh (blOf (acct b).iv (acct b).ow d) ∧
        g.Wh (bkOf (acct b).iv (acct b).ow d)
  | .pay A _ _ kp, _ => (¬ g.P.gOvk a ∨ kp = false) ∧ ∃ b d, A = (acct b).addr d ∧ ¬ g.P.gDt b
/-- the table read as a condition: a part of a cell may differ between left and right only if no revealed level opens it -/
def Row (p : Plan) (m : Mode) : Prop := ∃ a0 a1, p.a0 = acct a0 ∧ p.b0 = acct a0 ∧ p.a1 = acct a1 ∧ p.b1 = acct a1 ∧
  g.RowN a0 p.i0 m.n0 ∧ g.RowN a1 p.i1 m.n1 ∧ (m.o0 ≠ .opn → ¬ g.P.gChg a0) ∧ g.Row1 a1 p.o1 m.o1
/-- the coin condition: z fresh, or the hedge key hidden (hk, or F(vs; hedge) on a host without hk) -/
def Salted (z : Nat) (k : Tm) : Prop := g.SN z ∨ ∃ a, (k = hkOf a ∧ ¬ g.P.gHk a) ∨ (k = h .hk (acct a).vs ∧ ¬ g.P.gZ a)
structure Fair : Prop where
  r : ∀ s r, g.isR s r → (∃ z a V, r = hedgedSalt (nm z) a V ∧ g.Salted z a) ∧ ∀ t, g.isR t r → t = s
  e : ∀ w e, g.isE w e → (∃ z a x y u, e = eOf (nm z) a x y u ∧ g.Salted z a) ∧ ∀ v, g.isE v e → v = w
  nf : ∀ t, g.NF t → ∃ a, ∃ n : Real, t = n.nf (acct a) ∧
    (¬ g.P.gNk a ∨ g.P.bad (rcmOf n.k (pkOf (acct a).ow n.bl) n.v n.rho) ∨ g.P.bad n.bl)
  wh : ∀ t s r c i j, g.Wh t → g.isR s r → idOf t ≠ some (c, r, i, j)
  rowF : ∀ s i, i < g.m s → g.Row (g.F.P s i) (g.md s i)
  rowG : ∀ s i, i < g.m s → g.Row (g.G.P s i) (g.md s i)
variable {g}
theorem salted {z a} (x : g.Salted z a) (y : Tm) : Bd g.P.H (nm z ⊗ a ⊗ y) := by
  rcases x with x | ⟨a, ⟨rfl, x⟩ | ⟨rfl, x⟩⟩
  · exact .inl x
  · exact .inr (.inl (Pol.b_hk.2 x))
  · exact .inr (.inl ⟨Pol.b_vs.2 x, fun ⟨_, y, _⟩ => by cases y⟩)
theorem hU (f : g.Fair) (s) (u : g.U s) : ∃ t x, s = h t x ∧ Bd g.P.H x ∧ (t = .hsalt ∨ t = .salt ∨ t = .nf) := by
  rcases u with ⟨s, u⟩ | ⟨w, u⟩ | u
  · obtain ⟨z, a, V, rfl, x⟩ := (f.r _ _ u).1; exact ⟨_, _, rfl, salted x _, .inl rfl⟩
  · obtain ⟨z, a, _, _, _, rfl, x⟩ := (f.e _ _ u).1; exact ⟨_, _, rfl, .inr (salted x _), .inr (.inl rfl)⟩
  · obtain ⟨a, n, rfl, x⟩ := f.nf _ u
    refine ⟨_, _, rfl, ?_, .inr (.inr rfl)⟩
    rcases x with x | x | x
    · exact .inl (Pol.b_nk.2 x)
    · exact .inr (.inl x)
    · exact .inr (.inr (.inr x))
theorem coins (f : g.Fair) {s r} (u : g.isR s r) : Coins g.P.H g.U r where
  u := .inl ⟨s, u⟩
  bad := by obtain ⟨z, a, V, rfl, x⟩ := (f.r _ _ u).1; exact ⟨salted x _, rfl, s, u⟩
  rel := by rintro _ x (rfl | rfl | rfl | rfl | rfl) <;> first | exact Pol.H_free rfl | exact fun y => y.2
  hid := by rintro _ x (rfl | rfl | rfl | rfl | rfl | rfl) n <;> exact ⟨rfl, .inl ⟨s, r, u, n⟩⟩
theorem inn (f : g.Fair) {s r i t} (x : Hd) (u : g.isR s r) (e : idOf t = some (x.code.1, r, i, x.code.2)) :
    (g.inner t ∨ g.Wh t) ↔ ¬ (g.md s i).act x := by
  refine ⟨?_, fun a => .inl ⟨s, r, i, x, u, e, a⟩⟩
  rintro (⟨s', r', i', x', u', e', a⟩ | w)
  · rw [e] at e'; simp at e'
    obtain ⟨c, rfl, rfl, d⟩ := e'
    cases Hd.code_inj (Prod.ext c d); cases (f.r _ _ u).2 _ u'; exact a
  · exact (f.wh _ _ _ _ _ _ w u e).elim
theorem row_ok (f : g.Fair) {s r i p} (u : g.isR s r) (w : g.Row p (g.md s i)) : OK g.P.H g.U p r i (g.md s i) := by
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  obtain ⟨a, b, rfl, rfl, rfl, rfl, n0, n1, o0, h1⟩ := w
  have H : ∀ {t y} (x : Hd), t = Tag.mu ∨ t = .note ∨ t = .rcm ∨ t = .pk ∨ t = .drho ∨ t = .drcm ∨ t = .dbl →
      idOf (h t y) = some (x.code.1, r, i, x.code.2) → (g.P.H (h t y) ↔ ¬ (g.md s i).act x) := by
    rintro _ y x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) e <;> exact (Pol.H_soft rfl).trans (inn f x u e)
  have nf : ∀ {a x j}, g.RowN a x .hid → g.P.H (dm (acct a) r i j .rcm) → HidNf g.P.H g.U (acct a) r i j x := by
    intro a x j y z
    cases x with
    | none => exact y.elim (fun y => .inl (Pol.b_nk.2 y)) fun y => .inr ⟨Pol.b_chg.2 y, z⟩
    | some n =>
      obtain ⟨a', n', e, x⟩ := f.nf _ y
      obtain ⟨rfl, e2⟩ := real_nf_inj e
      refine ⟨.inr (.inr y), ?_⟩
      rw [e2]; exact x.imp Pol.b_nk.2 id
  have ov : ∀ {kp}, (¬ g.P.gOvk b ∨ kp = false) → Bd g.P.H (acct b).ovk ∨ kp = false := fun x => x.imp Pol.b_ovk.2 id
  have lk : ∀ {A : Addr}, (∃ b d, A = (acct b).addr d ∧ ¬ g.P.gDt b) → Locked w0 g.P.H A.e := by
    rintro _ ⟨b, d, rfl, x⟩; exact Pol.b_sd.2 x
  refine ⟨fun e => nf (e ▸ n0) ((H (.d0 .rcm) (by simp [DT.tag]) rfl).2 (by simp [Mode.act, e])),
    fun e => nf (e ▸ n1) ((H (.d1 .rcm) (by simp [DT.tag]) rfl).2 (by simp [Mode.act, e])),
    fun e => Pol.b_chg.2 (o0 e), ?_,
    fun e => (H .rcm0 (by simp) rfl).2 (by simp [Mode.act, e]),
    fun e => (H .rcm1 (by simp) (by cases o1 <;> rfl)).2 (by rcases e with e | e <;> simp [Mode.act, e]),
    fun e => ⟨fun y => (H .rcm0 (by simp) rfl).1 y e, fun y => (H .pk0 (by simp) rfl).1 y e⟩,
    fun e y => (H .rcm1 (by simp) (by cases o1 <;> rfl)).1 y e,
    fun e => ⟨Pol.b_chg.2 (by rw [e] at n0; exact n0), fun t y => (H (.d0 t) (by cases t <;> simp [DT.tag]) (by cases t <;> rfl)).1 y e⟩,
    fun e => ⟨Pol.b_chg.2 (by rw [e] at n1; exact n1), fun t y => (H (.d1 t) (by cases t <;> simp [DT.tag]) (by cases t <;> rfl)).1 y e⟩⟩
  cases o1 with
  | own v t =>
    cases e : (g.md s i).o1 <;> rw [e] at h1 <;> first | exact h1.elim | trivial | exact Pol.b_chg.2 h1 | skip
    exact ⟨Pol.b_chg.2 h1, fun y => (H .pk1 (by simp) rfl).1 y e⟩
  | pay A v t kp =>
    have mu := H (t := .mu) (y := (acct b).ovk ⊗ adOf (inNf (acct b) r i 1 i1) (nonce r i) 1 ⊗ A.adr ⊗ fsOf r i kp) .mu (by simp) rfl
    have k := H (t := .note) (y := muOf (acct b).ovk (adOf (inNf (acct b) r i 1 i1) (nonce r i) 1) A.adr (fsOf r i kp) ⊗
      adOf (inNf (acct b) r i 1 i1) (nonce r i) 1 ⊗ A.d ⊗ A.pk) .k (by simp) rfl
    cases e : (g.md s i).o1 <;> rw [e] at h1 <;> simp only [Mode.act, e] at mu k
    · exact ⟨ov h1.1, mu.2 (by simp), lk h1.2, k.2 (by simp)⟩
    · exact ⟨ov h1, fun y => mu.1 y (by simp)⟩
    · obtain ⟨x, c, d, rfl, y, z, q⟩ := h1
      exact ⟨ov x, fun y => mu.1 y (by simp), ⟨.inr ⟨.inl ⟨.inl (Pol.b_dk.2 y), rfl, .inr q.2⟩, rfl, .inr q.1⟩, rfl, .inr z⟩, k.2 (by simp)⟩
    · exact ⟨ov h1.1, mu.2 (by simp), lk h1.2, fun y => k.1 y trivial⟩
    · trivial
    · exact h1.elim
    · exact h1.elim
    · exact ⟨ov h1.1, mu.2 (by simp), lk h1.2, k.2 (by simp)⟩
theorem e_ok (f : g.Fair) {w e} (u : g.isE w e) :
    g.U e ∧ Bd g.P.H e ∧ ¬ g.P.H (saltOf e 0) ∧ ∀ i, g.P.H (saltOf e (i+1)) ↔ g.op w i = false := by
  have ne : ∀ v i, ¬ g.isE v (saltOf e i) := fun v i x => by
    obtain ⟨_, _, _, _, _, y, _⟩ := (f.e _ _ x).1; simp [saltOf, eOf] at y
  refine ⟨.inr (.inl ⟨w, u⟩), ?_, ?_, fun i => ⟨?_, fun o => ⟨rfl, w, .inr ⟨e, i, u, rfl, o⟩⟩⟩⟩
  · obtain ⟨z, a, _, _, _, rfl, x⟩ := (f.e _ _ u).1; exact ⟨.inr (salted x _), rfl, w, .inl u⟩
  · rintro ⟨_, v, x | ⟨_, _, _, x, _⟩⟩
    · exact ne v 0 x
    · simp [saltOf] at x
  · rintro ⟨_, v, x | ⟨e', j, y, x, o⟩⟩
    · exact (ne v _ x).elim
    · simp [saltOf] at x; obtain ⟨rfl, rfl⟩ := x; cases (f.e _ _ u).2 _ y; exact o

/-- Left or right, by the table. -/
theorem table (f : g.Fair)
    (ag : ∀ s i, i < g.m s → Agree g.C (Rel g.C (g.F.bas (m := g.m) (md := g.md) g.op) (g.G.bas g.op)) (g.F.P s i) (g.G.P s i) (g.md s i))
    (st : ∀ w i, g.op w i = true → g.G.st w i = g.F.st w i ∧ g.C (g.F.st w i))
    (pat : ∀ x y : Idx g.m g.md, x.1.2.2.isNf → y.1.2.2.isNf → (g.F.hd x = g.F.hd y ↔ g.G.hd x = g.G.hd y)) :
    SE g.C (g.F.frame (m := g.m) (md := g.md) g.op) (g.G.frame g.op) :=
  equal_leakage (fun s u => by obtain ⟨t, x, a, b, _⟩ := hU f s u; exact ⟨t, x, a, b⟩)
    ⟨fun _ => coins f (.inl rfl), fun s i l => row_ok f (.inl rfl) (f.rowF s i l), fun _ => e_ok f (.inl rfl), fun _ => Pol.H_free rfl⟩
    ⟨fun _ => coins f (.inr rfl), fun s i l => row_ok f (.inr rfl) (f.rowG s i l), fun _ => e_ok f (.inr rfl), fun _ => Pol.H_free rfl⟩
    ag st pat

/-- no coin, salt or nullifier inside -/
def plain : Tm → Bool
  | pair a b | msk a b | siv a b | ek a b => plain a && plain b
  | h t x => t != .hsalt && t != .salt && t != .nf && plain x
  | enc a b c d => plain a && plain b && plain c && plain d
  | _ => true
theorem plain_sub {t x s} (e : t = Tag.hsalt ∨ t = .salt ∨ t = .nf) (p : plain s = true) : ¬ Sub (h t x) s := by
  induction s <;> simp_all [plain, Sub] <;> grind
theorem plain_C (f : g.Fair) {t} (x : ¬ g.P.bad t) (p : plain t = true) : g.C t :=
  ⟨x, fun s u => by obtain ⟨t, y, rfl, _, e⟩ := hU f s u; exact plain_sub e p⟩
theorem key_C (f : g.Fair) {a l} (r : g.R a l) : g.C (key a l) :=
  plain_C f (Pol.giv_good (.key r)) (by cases l <;> rfl)
theorem plain_e {b d} (p : plain d = true) : plain ((acct b).addr d).e = true := by
  have k : plain (dtOf (acct b).iv (acct b).ow) = true := rfl
  rcases Sc.ok (dtOf (acct b).iv (acct b).ow) d with e | ⟨n, e⟩ <;> simp [Acct.addr, mkAddr, ekOf, e, plain, sdOf, sgOf, p, k]
/-- an address whose pk and d are not withheld is common knowledge (d a number, a name or F(dk; x)) -/
theorem addr_C (f : g.Fair) (b d) (p : plain d = true) (x : ¬ g.P.bad d) (w : ¬ g.Wh ((acct b).addr d).pk) :
    let A := (acct b).addr d; g.C A.pk ∧ g.C A.d ∧ g.C A.sg ∧ g.C A.e ∧ g.C A.au := by
  have k : plain (acct b).iv = true ∧ plain (acct b).ow = true := ⟨rfl, rfl⟩
  have e := plain_e (b := b) p
  have p1 : plain ((acct b).addr d).pk = true := by simp [Acct.addr, mkAddr, pkOf, blOf, bkOf, dkOf, plain, k, p]
  have p2 : plain ((acct b).addr d).sg = true := by simp [Acct.addr, mkAddr, sgOf, dtOf, plain, k, p]
  have p3 : plain ((acct b).addr d).d = true := p
  refine ⟨plain_C f ?_ p1, plain_C f x p, plain_C f (fun y => Bool.noConfusion y.2.1) p2, plain_C f id e,
    plain_C f (fun y => Bool.noConfusion y.2.1) (by simp [Addr.au, Addr.body, plain, p1, p2, p3, e])⟩
  rintro ⟨_, _, ⟨_, _, _, _, _, e, _⟩ | x⟩
  · cases e
  · exact w x
/-- earlier cells (any coins, known or not) are common knowledge; their values and texts may be public -/
theorem old_C {p : Plan} {r i x} (cl : ∀ s, g.U s → ¬ Sub s (p.fld r i x))
    (v : ¬ g.P.bad p.v0 ∧ ¬ g.P.bad p.v1 ∧ ¬ g.P.bad p.text)
    (o : ∀ A v t k, p.o1 = .pay A v t k → ¬ g.P.bad A.d ∧ (¬ g.P.bad (p.mu1 r i) ∨ Locked w0 g.P.H A.e) ∧
      (¬ g.P.bad A.pk ∨ g.P.bad (opad p.b1.ovk (p.ad1 r i) (p.cm1 r i) (fsOf r i k)))) : g.C (p.fld r i x) := by
  refine ⟨?_, cl⟩
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  cases x
  case nf0 => cases i0 <;> exact fun y => y.2.2
  case nf1 => cases i1 <;> exact fun y => y.2.2
  case cm0 | cm1 | N => exact fun y => Bool.noConfusion y.2.1
  case hdr0 => exact fun y => y.elim (fun y => v.1 y.1) fun y => y.1
  case hdr1 => exact fun y => y.elim (fun y => v.2.1 y.1) fun y => y.1
  case mem =>
    rintro ⟨_, (y | y) | y⟩
    · exact Bool.noConfusion y.2.1
    · exact Bool.noConfusion y.2.1
    · exact v.2.2 y
  case c =>
    cases o1 with
    | own => exact fun y => Bool.noConfusion y.2.1
    | pay A v t k =>
      obtain ⟨a, b, _⟩ := o _ _ _ _ rfl
      rintro (y | y)
      · exact a y.2
      · exact b.elim (fun b => b y.1) y.2
  case out =>
    cases o1 with
    | own => exact fun y => Bool.noConfusion y.2.1
    | pay A v t k =>
      obtain ⟨_, _, c⟩ := o _ _ _ _ rfl
      rintro (⟨y | y, z⟩ | y)
      · exact c.elim (fun c => c y) z
      · exact Bool.noConfusion y.2.1
      · exact y.1
end Game

/-! ## Sanity: one game that uses every mode. Revealed: 2 seed, 3 dtk, 4 ovk, 5 chg + prv, 6 prv (prover), 7 fvk; 0, 1 nothing.
z is known on the left (dead RNG, hk hidden), fresh on the right. -/
namespace LeftRightSanity
variable [Sc]
def ad (b n : Nat) : Addr := (acct b).addr (num n)
def nt (n : Nat) : Real := ⟨num n, num n, num n, num n, num n⟩
def pl (a : Nat) (x y : Option Real) (v : Nat) (o : Out1) : Plan := ⟨acct a, acct a, x, y, acct a, acct a, num v, o⟩
def PL : Nat → Plan
  | 0 => pl 0 (some (nt 1)) none 3 (.pay (ad 1 1) (num 5) (num 1) true)
  | 1 => pl 0 none none 0 (.pay (ad 2 1) (num 5) (num 1) true)
  | 2 => pl 0 none none 0 (.pay (ad 3 9) (num 5) (num 1) true)
  | 3 => pl 0 none none 0 (.pay (ad 1 2) (num 5) (num 1) true)
  | 4 => pl 4 none none 1 (.pay (ad 1 2) (num 5) (num 1) true)
  | 5 => pl 5 none none 1 (.own (num 5) (num 1))
  | 6 => pl 6 none none 1 (.own (num 5) (num 1))
  | 7 => pl 6 (some (nt 3)) none 1 (.pay (ad 1 2) (num 5) (num 1) true)
  | _ => pl 7 (some (nt 4)) none 1 (.pay (ad 0 1) (num 5) (num 1) false)
def PR : Nat → Plan
  | 0 => pl 1 none (some (nt 2)) 8 (.own (num 0) (num 0))
  | 1 => pl 1 none none 2 (.pay (ad 2 1) (num 5) (num 1) false)
  | 2 => pl 1 none none 0 (.pay (ad 3 9) (num 6) (num 2) true)
  | 3 => pl 1 none none 0 (.pay (ad 1 2) (num 5) (num 1) true)
  | 4 => pl 4 none none 2 (.pay (ad 1 2) (num 5) (num 1) true)
  | 5 => pl 5 none none 1 (.own (num 5) (num 1))
  | 6 => pl 6 none none 1 (.own (num 5) (num 2))
  | 7 => pl 6 (some (nt 3)) none 1 (.pay (ad 1 2) (num 5) (num 2) false)
  | _ => pl 7 (some (nt 4)) none 1 (.pay (ad 1 1) (num 6) (num 2) false)
def md : Nat → Mode
  | 0 => ⟨.hid, .hid, .seal, .seal⟩
  | 1 => ⟨.hid, .hid, .seal, .payee⟩
  | 2 => ⟨.hid, .hid, .seal, .arr⟩
  | 3 => ⟨.hid, .hid, .seal, .disc⟩
  | 4 => ⟨.hid, .hid, .seal, .ovk⟩
  | 5 => ⟨.dum, .dum, .opn, .chg⟩
  | 6 => ⟨.del, .del, .del, .delo⟩
  | 7 => ⟨.shown, .del, .del, .delp⟩
  | _ => ⟨.rel, .dum, .opn, .seal⟩
def g : Game Unit Unit where
  R a l := (a = 2 ∧ l = .seed) ∨ (a = 3 ∧ l = .dtk) ∨ (a = 4 ∧ l = .ovk) ∨ (a = 5 ∧ (l = .chg ∨ l = .prv)) ∨
    (a = 6 ∧ l = .prv) ∨ (a = 7 ∧ l = .fvk)
  SN n := n = 1
  Wh t := t = (ad 3 9).pk ∨ t = blOf (acct 3).iv (acct 3).ow (num 9) ∨ t = bkOf (acct 3).iv (acct 3).ow (num 9)
  NF t := t = (nt 1).nf (acct 0) ∨ t = (nt 2).nf (acct 1)
  m _ := 9
  md _ := md
  op _ i := i == 5
  F := ⟨fun _ => hedgedSalt (nm 0) (hkOf 0) (num 1), fun _ => PL, fun _ _ _ => rfl,
    fun _ => eOf (nm 0) (hkOf 0) (num 1) (num 1) (num 1), fun _ i => num i, fun _ _ _ => rfl⟩
  G := ⟨fun _ => hedgedSalt (nm 1) (hkOf 2) (num 2), fun _ => PR, fun _ _ _ => rfl,
    fun _ => eOf (nm 1) (hkOf 2) (num 2) (num 2) (num 2), fun _ _ => num 5, fun _ _ _ => rfl⟩
macro "lv" : tactic => `(tactic| simp [g, Game.P, Pol.gSeed, Pol.gZ, Pol.gHk, Pol.gNk, Pol.gOw, Pol.gIv, Pol.gChg, Pol.gOvk, Pol.gDt])
theorem nine {i} (l : i < 9) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
macro "row" : tactic => `(tactic| (refine ⟨_, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
  first | trivial | exact Or.inl rfl | exact Or.inr rfl | (intro x; exact (x rfl).elim) | (intro _; lv; done) | (left; lv; done)
        | (refine ⟨?_, _, _, rfl, ?_, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩ <;> first | (left; lv; done) | (lv; done))
        | (refine ⟨?_, _, _, rfl, ?_⟩ <;> first | exact Or.inr rfl | (left; lv; done) | (lv; done))
        | (show ¬ g.P.gChg _; lv; done)))
theorem fair : g.Fair where
  r := by
    rintro _ _ (rfl | rfl)
    · exact ⟨⟨_, _, _, rfl, .inr ⟨0, .inl ⟨rfl, by lv⟩⟩⟩, fun _ _ => rfl⟩
    · exact ⟨⟨_, _, _, rfl, .inl rfl⟩, fun _ _ => rfl⟩
  e := by
    rintro _ _ (rfl | rfl)
    · exact ⟨⟨_, _, _, _, _, rfl, .inr ⟨0, .inl ⟨rfl, by lv⟩⟩⟩, fun _ _ => rfl⟩
    · exact ⟨⟨_, _, _, _, _, rfl, .inl rfl⟩, fun _ _ => rfl⟩
  nf := by rintro _ (rfl | rfl) <;> exact ⟨_, _, rfl, .inl (by lv)⟩
  wh := by rintro _ _ _ _ _ _ (rfl | rfl | rfl) _ e <;> cases e
  rowF := by intro _ i l; rcases nine l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> row
  rowG := by intro _ i l; rcases nine l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> row
theorem cn n : g.C (num n) := Game.plain_C fair id rfl
theorem ca {b n} (x : b ≠ 3) : g.C (ad b n).pk ∧ g.C (ad b n).d ∧ g.C (ad b n).sg ∧ g.C (ad b n).e ∧ g.C (ad b n).au :=
  Game.addr_C fair b (num n) rfl id (by simp [g, ad, Acct.addr, mkAddr, pkOf, blOf, bkOf, x])
theorem cnk {a} (x : g.P.gNk a) : g.C (acct a).nk ∧ g.C (acct a).ow :=
  ⟨Game.plain_C fair (fun y => Pol.b_nk.1 y x) rfl, Game.plain_C fair (fun y => Pol.b_ow.1 y (.inr (.inr x))) rfl⟩
theorem cch {a} (x : g.P.gChg a) : g.C (acct a).chg := Game.plain_C fair (fun y => Pol.b_chg.1 y x) rfl
theorem inj {F : Fam Unit Unit} (ok : ∀ s i, i < g.m s → OK g.P.H g.U (F.P s i) (F.r s) i (g.md s i)) (c : Nat × Fld)
    (one : ∀ i f, i < 9 → (md i).act (.f f) → (F.P () i).real f = true → (i, f) = c)
    (x y : Idx g.m g.md) (e : F.hd x = F.hd y) : x = y := by
  rcases hd_inj F ok x y e with e | ⟨a, b⟩
  · exact e
  obtain ⟨⟨_, i, x⟩, l, p⟩ := x
  obtain ⟨⟨_, j, y⟩, k, q⟩ := y
  rcases x with f | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact a.elim
  rcases y with f' | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact b.elim
  cases u : (F.P () i).real f
  · obtain ⟨_, rfl, rfl, _⟩ := fresh u e; rfl
  · cases v : (F.P () j).real f'
    · obtain ⟨_, rfl, rfl, _⟩ := fresh v e.symm; rfl
    · cases (one i f l p u).trans (one j f' k q v).symm; rfl
theorem sane : SE g.C (g.F.frame (m := g.m) (md := g.md) g.op) (g.G.frame g.op) := by
  refine Game.table fair ?_ ?_ ?_
  · have n5 := @cnk _ 5 (by lv); have n6 := @cnk _ 6 (by lv); have n7 := @cnk _ 7 (by lv)
    have c5 := @cch _ 5 (by lv); have c7 := @cch _ 7 (by lv)
    have a1 := @ca _ 1 2 (by decide); have a2 := @ca _ 2 1 (by decide)
    intro _ i l; rcases nine l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial, nofun, nofun, trivial⟩
    · exact ⟨trivial, trivial, nofun, nofun, _, _, _, _, _, rfl, rfl, a2.1, a2.2.1, a2.2.2.1, a2.2.2.2.1, cn _, cn _⟩
    · exact ⟨trivial, trivial, nofun, nofun, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, cn _,
        Game.plain_C fair (Pol.good_free rfl) rfl, Game.plain_C fair id (Game.plain_e rfl)⟩
    · exact ⟨trivial, trivial, nofun, nofun, _, _, _, _, _, _, rfl, rfl, rfl, a1.1, cn _, cn _⟩
    · exact ⟨trivial, trivial, nofun, nofun, _, _, _, rfl, rfl, rfl, Game.key_C fair (l := .ovk) (by lv),
        a1.1, a1.2.1, a1.2.2.1, a1.2.2.2.1, cn _, cn _⟩
    · exact ⟨⟨rfl, rfl, rfl, n5.1, c5, n5.2⟩, ⟨rfl, rfl, rfl, n5.1, c5, n5.2⟩, nofun, fun _ => ⟨rfl, rfl, c5, n5.2, cn _⟩,
        _, _, rfl, rfl, rfl, c5, n5.2, cn _, cn _⟩
    · exact ⟨⟨rfl, rfl, rfl, n6⟩, ⟨rfl, rfl, rfl, n6⟩, fun _ => ⟨rfl, cn _⟩, nofun, rfl, cn _⟩
    · refine ⟨⟨_, rfl, rfl, rfl, fun x => x.2.2, ?_⟩, ⟨rfl, rfl, rfl, n6⟩, fun _ => ⟨rfl, cn _⟩, nofun,
        _, _, _, _, _, _, _, rfl, rfl, rfl, a1.1, cn _⟩
      intro s u x
      obtain ⟨t, y, rfl, b, e⟩ := Game.hU fair s u
      rcases x with x | x
      · cases x
        exact closed (w := w0) (K := g.C) (fun _ c => c.1) (by
          have := D.ax (w := w0) n6.1; have := D.ax (w := w0) n6.2
          repeat' first | assumption | apply D.num | apply D.pair | apply D.h) b
      · exact Game.plain_sub e rfl x
    · exact ⟨⟨_, _, rfl, rfl, rfl, n7.1, n7.2, .base (cn _), .base (cn _), .base (cn _), .base (cn _), .base (cn _)⟩,
        ⟨rfl, rfl, rfl, n7.1, c7, n7.2⟩, nofun, fun _ => ⟨rfl, rfl, c7, n7.2, cn _⟩, trivial⟩
  · intro _ i e
    have : i = 5 := by simpa [g] using e
    subst this; exact ⟨rfl, cn _⟩
  · intro x y _ _
    refine ⟨fun e => inj (fun s i l => Game.row_ok fair (.inl rfl) (fair.rowF s i l)) (0, .nf0) ?_ x y e ▸ rfl,
      fun e => inj (fun s i l => Game.row_ok fair (.inr rfl) (fair.rowG s i l)) (0, .nf1) ?_ x y e ▸ rfl⟩ <;>
    (intro i f l a r; rcases nine l with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;>
      first | rfl | (cases r; done) | (cases a; done))
end LeftRightSanity

/-! ## Sanity 2: coins from Build's V, constant z; a retry on one input, then a spend of the change; ivk of both builders revealed -/
namespace LeftRightRows
open LeftRightSanity
attribute [local instance] scMK
def p0 (a v : Nat) : Plan := pl a (some (nt a)) none 1 (.pay (ad 2 v) (num v) (num 0) true)
def co (a : Nat) (p : Plan) : Tm := coin (nm 0) (hkOf a) (num 0) [p]
def ch (a v : Nat) : Real := ⟨(p0 a v).k0 (co a (p0 a v)) 0, blOwn ((p0 a v).k0 (co a (p0 a v)) 0) (acct a).ow, num 1, (nt a).nf (acct a), num 0⟩
def P (a u v : Nat) : Fin 3 → Plan
  | 0 => p0 a u
  | 1 => p0 a v
  | 2 => pl a (some (ch a v)) none 1 (.own (num 0) (num 0))
theorem co_inj {a b p q} (e : co a p = co b q) : a = b ∧ p = q := by
  obtain ⟨_, x, y⟩ := coin_iff.1 e
  exact ⟨by simpa [hkOf] using x, by simpa using (V_inj y).2⟩
theorem three (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by omega
def fam (a u v : Nat) (n : u ≠ v) : Fam (Fin 3) Empty := ⟨fun s => co a (P a u v s), fun s _ => P a u v s,
  fun s t e => by
    have := (co_inj e).2
    rcases three s with rfl | rfl | rfl <;> rcases three t with rfl | rfl | rfl <;> first | rfl | (simp [P, p0, pl, n, n.symm] at this),
  nofun, nofun, nofun⟩
def g : Game (Fin 3) Empty where
  R a l := l = .ivk ∧ a < 2
  SN _ := False
  Wh _ := False
  NF t := ∃ a, ∃ n : Real, a < 2 ∧ t = n.nf (acct a) ∧ (n = nt a ∨ ∃ v, n = ch a v)
  m _ := 1
  md _ _ := ⟨.hid, .hid, .seal, .seal⟩
  op := nofun
  F := fam 0 5 6 (by decide)
  G := fam 1 7 8 (by decide)
macro "lw" : tactic => `(tactic| simp [g, Game.P, Pol.gSeed, Pol.gZ, Pol.gHk, Pol.gNk, Pol.gOw, Pol.gIv, Pol.gChg, Pol.gOvk, Pol.gDt])
theorem row {a u v} (l : a < 2) (s) : g.Row (P a u v s) ⟨.hid, .hid, .seal, .seal⟩ := by
  rcases three s with rfl | rfl | rfl
  · exact ⟨_, _, rfl, rfl, rfl, rfl, ⟨a, _, l, rfl, .inl rfl⟩, .inl (by lw), fun _ => by lw, .inl (by lw), _, _, rfl, by lw⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, ⟨a, _, l, rfl, .inl rfl⟩, .inl (by lw), fun _ => by lw, .inl (by lw), _, _, rfl, by lw⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, ⟨a, _, l, rfl, .inr ⟨_, rfl⟩⟩, .inl (by lw), fun _ => by lw, by show ¬ g.P.gChg _; lw⟩
theorem fair : g.Fair where
  r := by
    rintro s _ (rfl | rfl)
    · refine ⟨⟨_, _, _, rfl, .inr ⟨0, .inl ⟨rfl, by lw⟩⟩⟩, ?_⟩
      rintro t (e | e); exact (g.F.inj _ _ e).symm; cases (co_inj e).1
    · refine ⟨⟨_, _, _, rfl, .inr ⟨1, .inl ⟨rfl, by lw⟩⟩⟩, ?_⟩
      rintro t (e | e); cases (co_inj e).1; exact (g.G.inj _ _ e).symm
  e := nofun
  nf := by rintro _ ⟨a, n, _, rfl, _⟩; exact ⟨_, _, rfl, .inl (by lw)⟩
  wh := fun _ _ _ _ _ _ x => x.elim
  rowF := fun s _ _ => row (by decide) s
  rowG := fun s _ _ => row (by decide) s
theorem sane : SE g.C (g.F.frame (m := g.m) (md := g.md) g.op) (g.G.frame g.op) := by
  refine Game.table fair (fun _ _ _ => ⟨trivial, trivial, nofun, nofun, trivial⟩) nofun ?_
  rintro ⟨⟨s, i, x⟩, l, _⟩ ⟨⟨t, j, y⟩, k, _⟩ a b
  have l : i < 1 := l
  have k : j < 1 := k
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  rcases x with f | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact a.elim
  rcases y with f' | _ | _ | _ | _ | _ | _ | _ | _ <;> try exact b.elim
  show ((g.F.P s 0).fld (g.F.r s) 0 f = (g.F.P t 0).fld (g.F.r t) 0 f' ↔ (g.G.P s 0).fld (g.G.r s) 0 f = (g.G.P t 0).fld (g.G.r t) 0 f')
  cases f <;> (try exact a.elim) <;> cases f' <;> (try exact b.elim) <;>
  rcases three s with rfl | rfl | rfl <;> rcases three t with rfl | rfl | rfl <;> decide +kernel
end LeftRightRows

/-! ## Distinguishers: each hypothesis of the table is needed (C any knowledge holding the named terms) -/
namespace LeftRightTable
open LeftRightSanity
variable [Sc] {C : Tm → Prop} (r s : Tm)
/-- dtk: a cell with no payee shows, and so does the paid account -/
theorem dtk_payee (c : C (sdOf (dtOf (acct 1).iv (acct 1).ow))) : ¬ SE C ((PL 0).fld r 0) ((PR 0).fld s 0) := fun e => by
  have := (e (.des .dec (.var .c) (.known _ c)) (.var .c)).1.2 rfl
  simp [Rc.eval, des, PL, pl, Plan.fld, encOf, ad, Acct.addr, mkAddr, ekOf] at this
def adR (j : Nat) (c : C (num j)) (f : Fld) : Rc C Fld := .h .ad (.pair (.var f) (.pair (.var .N) (.known _ c)))
/-- chg: the builder shows -/
theorem chg_builder (c : C (acct 0).chg) (z : C (num 0)) : ¬ SE C ((PL 0).fld r 0) ((PR 0).fld s 0) := fun e => by
  have := (e (.des .unm (.var .hdr0) (.h .pad (.pair (.h .own (.pair (.known _ c) (adR 0 z .nf0))) (.var .cm0)))) (.var .c)).1.2
    (by simp [Rc.eval, adR, des, PR, pl, Plan.fld, hdrOf, padOf, Plan.k0, kOwn])
  simp [Rc.eval, adR, des, PL, pl, Plan.fld, hdrOf, padOf, Plan.k0, kOwn, Plan.ad0, adOf] at this
/-- ovk: authorship of a recorded payment shows -/
theorem ovk_author (c : C (acct 0).ovk) (z : C (num 0)) (o : C (num 1)) : ¬ SE C ((PL 3).fld r 0) ((PR 3).fld s 0) := fun e => by
  have := (e (.des .unm (.var .out) (.h .out (.pair (.known _ c) (.pair (adR 1 o .nf1) (.pair (.var .cm1) (.known _ z)))))) (.var .c)).1.2
    (by simp [Rc.eval, adR, des, PR, pl, Plan.fld, opad])
  simp [Rc.eval, adR, des, PL, pl, Plan.fld, opad, Plan.ad1, adOf, fsOf] at this
/-- dtk and the address: the value shows -/
theorem dtk_pk_value (c : C (sdOf (dtOf (acct 3).iv (acct 3).ow))) (p : C (ad 3 9).pk) (n : ∀ n, C (num n)) :
    ¬ SE C ((PL 2).fld r 0) ((PR 2).fld s 0) := fun e => by
  have := (e (.des .unm (.var .hdr1) (.h .pad (.pair (.h .note (.pair (.des .dec (.var .c) (.known _ c))
    (.pair (adR 1 (n 1) .nf1) (.pair (.known _ (n 9)) (.known _ p))))) (.var .cm1)))) (.known _ (n 5))).2
  simp [Rc.eval, adR, des, PL, PR, pl, Plan.fld, hdrOf, padOf, Plan.k1, Plan.pk1, Plan.v1, Plan.cm1, kPay, kNote, Plan.ad1, adOf,
    encOf, ad, Acct.addr, mkAddr, ekOf] at this
/-- prv + chg: a dummy input is told from a real one -/
theorem prv_chg_dummy (a : C (acct 1).nk) (b : C (acct 1).ow) (c : C (acct 1).chg) (n : ∀ n, C (num n)) :
    ¬ SE C ((pl 1 none none 8 (.own (num 0) (num 0))).fld r 0) ((PR 0).fld s 0) := fun e => by
  let x : Rc C Fld := .pair (.known _ c) (.pair (.known _ b) (.pair (.var .N) (.known _ (n 1))))
  have := (e (.h .nf (.pair (.known _ a) (.pair (.h .drcm x) (.pair (.h .leaf (.pair (.h .cm (.pair (.known _ (n 0)) (.pair (.h .drho x)
    (.pair (.h .drcm x) (.h .pk (.pair (.known _ b) (.h .dbl x))))))) (.known _ (n 0)))) (.h .dbl x))))) (.var .nf1)).2.1 rfl
  simp [x, Rc.eval, PR, pl, Plan.fld, Plan.nf1, inNf, Real.nf, nfOf, rcmOf] at this
/-- a retry on one input is told from two unrelated spends, with no key at all -/
theorem retry (r' s' : Tm) : ¬ SE C (fun b : Bool => (PL 0).fld (if b then r else r') 0 .nf0)
    (fun b => (if b then PL 0 else PL 7).fld (if b then s else s') 0 .nf0) := fun e => by
  have := (e (.var true) (.var false)).2.1 rfl
  have := real_nf_inj (Option.some.inj this)
  simp [nt] at this
/-- z, hk and V known: the build is named -/
theorem coins_known (c : C r) (ne : r ≠ s) (z : C (num 0)) (p q : Plan) : ¬ SE C (p.fld r 0) (q.fld s 0) := fun e => by
  have := (e (.h .non (.pair (.known _ c) (.known _ z))) (.var .N)).2.1 rfl
  simp [Rc.eval, Plan.fld, nonce, ne] at this
end LeftRightTable
end WalletSymbolic
