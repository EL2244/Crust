import StaticEquivalence
import Freshness
import Scan
/-! Static equivalence of two families of builds with equal leakage (symbolic form of the privacy argument). -/
namespace WalletSymbolic
open Tm

/-- nf: hidden; shown before; dummy under opened keys; real under opened keys; dummy given to a prover -/
inductive NfMode | hid | shown | dum | rel | del deriving DecidableEq
/-- output 0: sealed; chg opened; witness given to a prover -/
inductive Out0Mode | seal | opn | del deriving DecidableEq
/-- output 1: sealed; payee (or its ivk, or dtk + pk) is the attacker's; arrival only (dtk known, pk unknown);
(pk, k) disclosed; ovk opened; chg opened; witness of an own / a pay output given to a prover -/
inductive Out1Mode | seal | payee | arr | disc | ovk | chg | delo | delp deriving DecidableEq
/-- the leakage class of a cell: how each nf, output 0 and output 1 stand towards the attacker -/
structure Mode where
  n0 : NfMode
  n1 : NfMode
  o0 : Out0Mode
  o1 : Out1Mode
inductive DT | rho | rcm | bl
def DT.tag : DT → Tag | .rho => .drho | .rcm => .drcm | .bl => .dbl
def dm (A : Acct) (r : Tm) (i j : Nat) (g : DT) : Tm := h g.tag (A.chg ⊗ A.ow ⊗ nonce r i ⊗ num j)
inductive Hd | f (f : Fld) | mu | k | rcm0 | rcm1 | pk0 | pk1 | d0 (g : DT) | d1 (g : DT)
def Plan.rcm0 (p : Plan) (r : Tm) (i : Nat) : Tm := rcmOf (p.k0 r i) (p.pk0 r i) p.v0 (p.nf0 r i)
def Plan.rcm1 (p : Plan) (r : Tm) (i : Nat) : Tm := rcmOf (p.k1 r i) (p.pk1 r i) p.v1 (p.nf1 r i)
def Plan.mu1 (p : Plan) (r : Tm) (i : Nat) : Tm := match p.o1 with
  | .own _ _ => num 0
  | .pay A _ _ kp => muOf p.b1.ovk (p.ad1 r i) A.adr (fsOf r i kp)
def Plan.hd (p : Plan) (r : Tm) (i : Nat) : Hd → Tm
  | .f f => p.fld r i f
  | .mu => p.mu1 r i
  | .k => p.k1 r i
  | .rcm0 => p.rcm0 r i
  | .rcm1 => p.rcm1 r i
  | .pk0 => p.pk0 r i
  | .pk1 => p.pk1 r i
  | .d0 g => dm p.a0 r i 0 g
  | .d1 g => dm p.a1 r i 1 g
def Mode.act (m : Mode) : Hd → Prop
  | .f .N => True
  | .f .nf0 => m.n0 = .hid
  | .f .nf1 => m.n1 = .hid
  | .f .cm0 => m.o0 = .seal
  | .f .hdr0 => m.o0 ≠ .opn
  | .f .cm1 => m.o1 = .seal ∨ m.o1 = .arr
  | .f .hdr1 | .f .mem => (m.o1 = .seal ∨ m.o1 = .arr) ∨ m.o1 = .delo ∨ m.o1 = .delp
  | .f .c => m.o1 = .seal ∨ m.o1 = .disc ∨ m.o1 = .chg ∨ m.o1 = .delo ∨ m.o1 = .delp
  | .rcm0 | .pk0 => m.o0 = .del
  | .rcm1 => m.o1 = .delo ∨ m.o1 = .delp
  | .pk1 => m.o1 = .delo
  | .d0 _ => m.n0 = .del
  | .d1 _ => m.n1 = .del
  | .f .out => m.o1 ≠ .ovk
  | .mu => m.o1 = .payee ∨ m.o1 = .arr
  | .k => m.o1 = .disc

structure Coins (H U : Tm → Prop) (r : Tm) : Prop where
  u : U r
  bad : Bd H r
  rel : ∀ g x, g = Tag.cm ∨ g = .nf ∨ g = .non ∨ g = .flc ∨ g = .flo → ¬ H (h g x)
  hid : ∀ g x, g = Tag.own ∨ g = .blo ∨ g = .pad ∨ g = .out ∨ g = .mem ∨ g = .fs → Sub r x → H (h g x)
/-- a hidden nullifier: nk hidden, or (dummy) chg hidden, or (real) rcm or bl hidden; a real one was not shown before -/
def HidNf (H U : Tm → Prop) (A : Acct) (r : Tm) (i j : Nat) : Option Real → Prop
  | none => Bd H A.nk ∨ (Bd H A.chg ∧ H (dm A r i j .rcm))
  | some n => U (n.nf A) ∧ (Bd H A.nk ∨ Bd H (rcmOf n.k (pkOf A.ow n.bl) n.v n.rho) ∨ Bd H n.bl)
def Side1 (H : Tm → Prop) (p : Plan) (r : Tm) (i : Nat) (m : Out1Mode) : Prop := match p.o1, m with
  | .own _ _, .seal => Bd H p.b1.chg
  | .own _ _, .chg => True
  | .own _ _, .delo => Bd H p.b1.chg ∧ ¬ H (p.pk1 r i)
  | .own _ _, _ => False
  | .pay _ _ _ _, .ovk => True
  | .pay _ _ _ _, .chg => False
  | .pay _ _ _ _, .delo => False
  | .pay A _ _ kp, .delp => (Bd H p.b1.ovk ∨ kp = false) ∧ H (p.mu1 r i) ∧ Locked w0 H A.e ∧ H (p.k1 r i)
  | .pay A _ _ kp, .seal => (Bd H p.b1.ovk ∨ kp = false) ∧ H (p.mu1 r i) ∧ Locked w0 H A.e ∧ H (p.k1 r i)
  | .pay A _ _ kp, .disc => (Bd H p.b1.ovk ∨ kp = false) ∧ H (p.mu1 r i) ∧ Locked w0 H A.e ∧ ¬ H (p.k1 r i)
  | .pay _ _ _ kp, .payee => (Bd H p.b1.ovk ∨ kp = false) ∧ ¬ H (p.mu1 r i)
  | .pay A _ _ kp, .arr => (Bd H p.b1.ovk ∨ kp = false) ∧ ¬ H (p.mu1 r i) ∧ Bd H A.pk ∧ H (p.k1 r i)
/-- what must be hidden on one side -/
structure OK (H U : Tm → Prop) (p : Plan) (r : Tm) (i : Nat) (m : Mode) : Prop where
  n0 : m.n0 = .hid → HidNf H U p.a0 r i 0 p.i0
  n1 : m.n1 = .hid → HidNf H U p.a1 r i 1 p.i1
  o0 : m.o0 ≠ .opn → Bd H p.b0.chg
  o1 : Side1 H p r i m.o1
  r0 : m.o0 = .seal → H (p.rcm0 r i)
  r1 : m.o1 = .seal ∨ m.o1 = .arr → H (p.rcm1 r i)
  x0 : m.o0 = .del → ¬ H (p.rcm0 r i) ∧ ¬ H (p.pk0 r i)
  x1 : m.o1 = .delo ∨ m.o1 = .delp → ¬ H (p.rcm1 r i)
  d0 : m.n0 = .del → Bd H p.a0.chg ∧ ∀ g, ¬ H (dm p.a0 r i 0 g)
  d1 : m.n1 = .del → Bd H p.a1.chg ∧ ∀ g, ¬ H (dm p.a1 r i 1 g)
/-- Q t u: the attacker makes t on the left and u on the right by one recipe -/
def AgN (C : Tm → Prop) (Q : Tm → Tm → Prop) (A B : Acct) (x y : Option Real) : NfMode → Prop
  | .hid => True
  | .shown => ∃ n, x = some n ∧ y = some n ∧ A = B ∧ C (n.nf A)
  | .dum => x = none ∧ y = none ∧ A = B ∧ C A.nk ∧ C A.chg ∧ C A.ow
  | .del => x = none ∧ y = none ∧ A = B ∧ C A.nk ∧ C A.ow
  | .rel => ∃ n n', x = some n ∧ y = some n' ∧ A = B ∧ C A.nk ∧ C A.ow ∧
      Q n.k n'.k ∧ Q n.bl n'.bl ∧ Q n.v n'.v ∧ Q n.rho n'.rho ∧ Q n.w n'.w
def Ag1 (C : Tm → Prop) (p q : Plan) : Out1Mode → Prop
  | .seal => True
  | .payee => ∃ A v t k k', p.o1 = .pay A v t k ∧ q.o1 = .pay A v t k' ∧ C A.pk ∧ C A.d ∧ C A.sg ∧ C A.e ∧ C v ∧ C t
  | .arr => ∃ pk pk' d sg e v v' t t' k k', p.o1 = .pay ⟨pk, d, sg, e⟩ v t k ∧ q.o1 = .pay ⟨pk', d, sg, e⟩ v' t' k' ∧
      C d ∧ C sg ∧ C e
  | .disc => ∃ A A' v t k k', p.o1 = .pay A v t k ∧ q.o1 = .pay A' v t k' ∧ A'.pk = A.pk ∧ C A.pk ∧ C v ∧ C t
  | .ovk => ∃ A v t, p.o1 = .pay A v t true ∧ q.o1 = .pay A v t true ∧ q.b1 = p.b1 ∧ C p.b1.ovk ∧
      C A.pk ∧ C A.d ∧ C A.sg ∧ C A.e ∧ C v ∧ C t
  | .chg => ∃ v t, p.o1 = .own v t ∧ q.o1 = .own v t ∧ q.b1 = p.b1 ∧ C p.b1.chg ∧ C p.b1.ow ∧ C v ∧ C t
  | .delo => q.v1 = p.v1 ∧ C p.v1
  | .delp => ∃ A A' v t t' k k', p.o1 = .pay A v t k ∧ q.o1 = .pay A' v t' k' ∧ A'.pk = A.pk ∧ C A.pk ∧ C v
/-- what the two sides must agree on: the opened objects -/
structure Agree (C : Tm → Prop) (Q : Tm → Tm → Prop) (p q : Plan) (m : Mode) : Prop where
  n0 : AgN C Q p.a0 q.a0 p.i0 q.i0 m.n0
  n1 : AgN C Q p.a1 q.a1 p.i1 q.i1 m.n1
  x0 : m.o0 = .del → q.v0 = p.v0 ∧ C p.v0
  o0 : m.o0 = .opn → q.b0 = p.b0 ∧ q.v0 = p.v0 ∧ C p.b0.chg ∧ C p.b0.ow ∧ C p.v0
  o1 : Ag1 C p q m.o1

section
variable {H U : Tm → Prop} {r : Tm}
def Fine (H U : Tm → Prop) (t : Tm) : Prop := ¬ Bd H t ∧ Opq H t ∧ ∃ s, U s ∧ Sub s t
theorem fine_nf (P : Coins H U r) {A i j x} (a : HidNf H U A r i j x) : Fine H U (inNf A r i j x) := by
  have rl := fun x => P.rel .nf x (by simp)
  cases x with
  | none =>
    refine ⟨by simp [inNf, dumNf, nfOf, rl], ?_, r, P.u, by simp [inNf, dumNf, nfOf, Sub, nonce]⟩
    rcases a with a | a
    · exact .inl a
    · exact .inr (.inl ⟨.inl a.1, a.2⟩)
  | some n =>
    refine ⟨by simp [inNf, Real.nf, nfOf, rl], ?_, _, a.1, Sub.refl _⟩
    rcases a.2 with a | a | a <;> simp only [inNf, Real.nf, nfOf, Opq, bad_pair] <;> simp only [a, true_or, or_true]
theorem fine_note (P : Coins H U r) {k pk v rho ad t : Tm} (b : Bd H k) (n : Sub r k) :
    (H (rcmOf k pk v rho) → Fine H U (cmOf k pk v rho)) ∧ Fine H U (hdrOf k pk v rho) ∧ Fine H U (memOf k ad (cmOf k pk v rho) t) := by
  have h2 := P.hid .pad (k ⊗ cmOf k pk v rho) (by simp) (by simp [Sub, n])
  have h3 := P.hid .mem k (by simp) n
  have rl := fun x => P.rel .cm x (by simp)
  refine ⟨fun h1 => ⟨by simp [cmOf, cmRaw, rl], .inr (.inr (.inl ⟨.inl b, h1⟩)), r, P.u, by simp [cmOf, cmRaw, rcmOf, Sub, n]⟩,
    ⟨?_, by simp [hdrOf, padOf, Opq, h2, b], r, P.u, by simp [hdrOf, padOf, Sub, n]⟩,
    ⟨by simp [memOf, h3, b], by simp [memOf, Opq, h3, b], r, P.u, by simp [memOf, Sub, n]⟩⟩
  exact fun y => y.elim (fun a => a.2 ⟨.inl b, h2⟩) fun a => a.1
theorem fine_rcm (P : Coins H U r) {k pk v rho : Tm} (b : Bd H k) (n : Sub r k) (x : ¬ H (rcmOf k pk v rho)) :
    Fine H U (rcmOf k pk v rho) := ⟨fun y => x y.2, .inl b, r, P.u, by simp [rcmOf, Sub, n]⟩
theorem fine_pk (P : Coins H U r) {k ow : Tm} (b : Bd H k) (n : Sub r k) (x : ¬ H (pkOf ow (blOwn k ow))) :
    Fine H U (pkOf ow (blOwn k ow)) :=
  ⟨fun y => x y.2, .inr ⟨.inl b, P.hid .blo _ (by simp) (by simp [Sub, n])⟩, r, P.u, by simp [pkOf, blOwn, Sub, n]⟩
theorem fine_dm (P : Coins H U r) {A : Acct} {i j g} (b : Bd H A.chg ∧ ∀ g, ¬ H (dm A r i j g)) : Fine H U (dm A r i j g) :=
  ⟨fun y => b.2 g y.2, .inl b.1, r, P.u, by simp [dm, nonce, Sub]⟩
theorem fine_r (P : Coins H U r) {g i} (e : g = Tag.non ∨ g = .flc ∨ g = .flo) : Fine H U (h g (r ⊗ num i)) :=
  ⟨by simp [P.rel g _ (.inr (.inr e))], by simp [Opq, P.bad], r, P.u, by simp [Sub]⟩
theorem in_ad {nf i j} : Sub r (adOf nf (nonce r i) j) := by simp [adOf, nonce, Sub]
theorem bad_own (P : Coins H U r) {c nf i j} (b : Bd H c) :
    Bd H (kOwn c (adOf nf (nonce r i) j)) ∧ Sub r (kOwn c (adOf nf (nonce r i) j)) :=
  ⟨⟨.inl b, P.hid .own _ (by simp) (by simp [Sub, in_ad])⟩, by simp [kOwn, Sub, in_ad]⟩
theorem bad_arg (P : Coins H U r) {o i kp} (b : Bd H o ∨ kp = false) (x y : Tm) : Bd H (o ⊗ x ⊗ y ⊗ fsOf r i kp) := by
  rcases b with b | rfl
  · exact .inl b
  · exact .inr (.inr (.inr ⟨.inl P.bad, P.hid .fs _ (by simp) (by simp [Sub])⟩))
theorem fine_out (P : Coins H U r) {o i kp nf cm adr} (b : Bd H o ∨ kp = false) :
    Fine H U (msk adr (opad o (adOf nf (nonce r i) 1) cm (fsOf r i kp))) := by
  have : Bd H (opad o (adOf nf (nonce r i) 1) cm (fsOf r i kp)) :=
    ⟨bad_arg P b _ _, P.hid .out _ (by simp) (by simp [Sub, in_ad])⟩
  exact ⟨fun x => x.elim (fun x => x.2 this) (fun x => x.1), this, r, P.u, by simp [opad, Sub, in_ad]⟩
theorem fine_c (P : Coins H U r) {A : Addr} {mu nf i} (b : Bd H mu) (l : Locked w0 H A.e) :
    Fine H U (encOf A mu (adOf nf (nonce r i) 1)) :=
  ⟨fun x => x.elim (fun x => x.1 b) (fun x => x.2 l), ⟨b, l⟩, r, P.u,
    by simp [encOf, Sub, in_ad]⟩

theorem fine_hd (P : Coins H U r) {p : Plan} {i m} (ok : OK H U p r i m) {x} (a : m.act x) : Fine H U (p.hd r i x) := by
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  obtain ⟨n0, n1, o0, m1⟩ := m
  obtain ⟨h0, h1, h2, h3, r0, r1, x0, x1, d0, d1⟩ := ok
  have k0 := fun a => bad_own (nf := inNf a0 r i 0 i0) (i := i) (j := 0) P (h2 a)
  have k1 : (m1 = .seal ∨ m1 = .arr) ∨ m1 = .delo ∨ m1 = .delp → Bd H (Plan.k1 ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ r i) ∧
      Sub r (Plan.k1 ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ r i) := by
    intro e
    cases o1 with
    | own v t => rcases e with (rfl | rfl) | rfl | rfl; exact bad_own P h3; exact h3.elim; exact bad_own P h3.1; exact h3.elim
    | pay A v t kp =>
      refine ⟨?_, by simp [Plan.k1, kPay, kNote, Plan.ad1, Sub, in_ad]⟩
      rcases e with (rfl | rfl) | rfl | rfl
      · exact ⟨.inl ⟨bad_arg P h3.1 _ _, h3.2.1⟩, h3.2.2.2⟩
      · exact ⟨.inr (.inr (.inr h3.2.2.1)), h3.2.2.2⟩
      · exact h3.elim
      · exact ⟨.inl ⟨bad_arg P h3.1 _ _, h3.2.1⟩, h3.2.2.2⟩
  rcases x with f | _ | _ | _ | _ | _ | _ | g | g
  rotate_left 3
  · have := k0 (by cases a; simp); exact fine_rcm P this.1 this.2 (x0 a).1
  · exact fine_rcm P (k1 (.inr a)).1 (k1 (.inr a)).2 (x1 a)
  · have := k0 (by cases a; simp); exact fine_pk P this.1 this.2 (x0 a).2
  · have := k1 (.inr (.inl a))
    cases a
    cases o1 with
    | own v t => exact fine_pk P this.1 this.2 h3.2
    | pay A v t kp => exact h3.elim
  · exact fine_dm P (d0 a)
  · exact fine_dm P (d1 a)
  · cases f
    case nf0 => exact fine_nf P (h0 a)
    case nf1 => exact fine_nf P (h1 a)
    case N => exact fine_r P (by simp)
    case cm0 => have := k0 (by cases a; simp); exact (fine_note (ad := r) (t := r) P this.1 this.2).1 (r0 a)
    case hdr0 => have := bad_own (nf := inNf a0 r i 0 i0) (i := i) (j := 0) P (h2 a); exact (fine_note (ad := r) (t := r) P this.1 this.2).2.1
    case cm1 => exact (fine_note (ad := r) (t := r) P (k1 (.inl a)).1 (k1 (.inl a)).2).1 (r1 a)
    case hdr1 => exact (fine_note (ad := r) (t := r) P (k1 a).1 (k1 a).2).2.1
    case mem => exact (fine_note P (k1 a).1 (k1 a).2).2.2
    case c =>
      cases o1 with
      | own v t => exact fine_r P (by simp)
      | pay A v t kp =>
        rcases a with rfl | rfl | rfl | rfl | rfl
        · exact fine_c P ⟨bad_arg P h3.1 _ _, h3.2.1⟩ h3.2.2.1
        · exact fine_c P ⟨bad_arg P h3.1 _ _, h3.2.1⟩ h3.2.2.1
        · exact h3.elim
        · exact h3.elim
        · exact fine_c P ⟨bad_arg P h3.1 _ _, h3.2.1⟩ h3.2.2.1
    case out =>
      cases o1 with
      | own v t => exact fine_r P (by simp)
      | pay A v t kp => cases m1 <;> first | exact fine_out P h3.1 | exact h3.elim | exact (a rfl).elim
  · cases o1 with
    | own v t => rcases a with rfl | rfl <;> exact h3.elim
    | pay A v t kp =>
      have n : Sub r (Plan.mu1 ⟨a0, a1, i0, i1, b0, b1, v0, .pay A v t kp⟩ r i) := by simp [Plan.mu1, muOf, Plan.ad1, Sub, in_ad]
      rcases a with rfl | rfl
      · exact ⟨fun x => h3.2 x.2, bad_arg P h3.1 _ _, r, P.u, n⟩
      · exact ⟨fun x => h3.2.1 x.2, bad_arg P h3.1 _ _, r, P.u, n⟩
  · cases a
    cases o1 with
    | own v t => exact h3.elim
    | pay A v t kp =>
      exact ⟨fun x => h3.2.2.2 x.2, .inl ⟨bad_arg P h3.1 _ _, h3.2.1⟩, r, P.u,
        by simp [Plan.hd, Plan.k1, kPay, kNote, Plan.ad1, Sub, in_ad]⟩
end

def Hd.code : Hd → Nat × Nat
  | .f g => g.code | .mu => (7,1) | .k => (8,1) | .rcm0 => (9,0) | .rcm1 => (9,1) | .pk0 => (10,0) | .pk1 => (10,1)
  | .d0 .rho => (11,0) | .d0 .rcm => (12,0) | .d0 .bl => (13,0) | .d1 .rho => (11,1) | .d1 .rcm => (12,1) | .d1 .bl => (13,1)
def Hd.isNf : Hd → Prop | .f .nf0 | .f .nf1 => True | _ => False
theorem Hd.code_inj {x y : Hd} (e : x.code = y.code) : x = y := by
  rcases x with a | _ | _ | _ | _ | _ | _ | a | a <;> (try cases a) <;>
  rcases y with b | _ | _ | _ | _ | _ | _ | b | b <;> (try cases b) <;> first | rfl | cases e
theorem id_hd {H U p r i m x} (ok : OK H U p r i m) (a : m.act x) :
    idOf (p.hd r i x) = some (x.code.1, r, i, x.code.2) ∨ (x.isNf ∧ idOf (p.hd r i x) = none) := by
  rcases x with f | _ | _ | _ | _ | _ | _ | g | g
  · have := id_fld p r i f
    cases e : p.real f
    · left; rw [e] at this; exact this
    · right; refine ⟨?_, by rw [e] at this; exact this⟩; cases f <;> first | trivial | cases e
  all_goals
    obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
    obtain ⟨n0, n1, o0, m1⟩ := m
    have h3 := ok.o1
    try cases g
    all_goals cases o1 <;> first | exact .inl rfl | (rcases a with rfl | rfl <;> exact h3.elim) | (cases a; exact h3.elim)
theorem nf_head {p : Plan} {r i x} (a : x.isNf) : ∃ y, p.hd r i x = h .nf y := by
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  rcases x with f | _ | _ | _ | _ | _ | _ | g | g <;> try exact a.elim
  cases f <;> first | exact a.elim | (cases i0 <;> exact ⟨_, rfl⟩) | (cases i1 <;> exact ⟨_, rfl⟩)

/-- a family of builds and versions: session s has coins r s and cells i < m s; version w has Prove coins e w, states st w i -/
structure Fam (S W : Type) where
  r : S → Tm
  P : S → Nat → Plan
  inj : ∀ s t, r s = r t → s = t
  e : W → Tm
  st : W → Nat → Tm
  einj : ∀ v w, e v = e w → v = w
def Idx {S : Type} (m : S → Nat) (md : S → Nat → Mode) := {x : S × Nat × Hd // x.2.1 < m x.1 ∧ (md x.1 x.2.1).act x.2.2}
def Shown {S : Type} (m : S → Nat) (md : S → Nat → Mode) :=
  {x : S × Nat × Hd // x.2.1 < m x.1 ∧ ((∃ f, x.2.2 = .f f) ∨ (md x.1 x.2.1).act x.2.2)}
section
variable {S W : Type} {m : S → Nat} {md : S → Nat → Mode} {H U : Tm → Prop}
def Fam.hd (F : Fam S W) (x : Idx m md) : Tm := (F.P x.1.1 x.1.2.1).hd (F.r x.1.1) x.1.2.1 x.1.2.2
/-- s, then per link its salt if the link is opened (neighbour, prover), else the link -/
def Fam.xh (F : Fam S W) (op : W → Nat → Bool) : W × Nat → Tm
  | (w, 0) => saltOf (F.e w) 0
  | (w, i+1) => if op w i then saltOf (F.e w) (i+1) else linkOf (F.e w) (F.st w i) i
def Fam.bas (F : Fam S W) (op : W → Nat → Bool) : Idx m md ⊕ W × Nat → Tm
  | .inl x => F.hd x
  | .inr x => F.xh op x
/-- what the attacker gets: all ten fields of all cells, the objects owed by the mode (mu, k, witnesses), s, opened salts, all links -/
def Fam.frame (F : Fam S W) (op : W → Nat → Bool) : Shown m md ⊕ W × Nat ⊕ W × Nat → Tm
  | .inl x => (F.P x.1.1 x.1.2.1).hd (F.r x.1.1) x.1.2.1 x.1.2.2
  | .inr (.inl x) => F.xh op x
  | .inr (.inr x) => linkOf (F.e x.1) (F.st x.1 x.2) x.2
structure Fam.Ok (F : Fam S W) (H U : Tm → Prop) (m : S → Nat) (md : S → Nat → Mode) (op : W → Nat → Bool) : Prop where
  coins : ∀ s, Coins H U (F.r s)
  ok : ∀ s i, i < m s → OK H U (F.P s i) (F.r s) i (md s i)
  e : ∀ w, U (F.e w) ∧ Bd H (F.e w) ∧ ¬ H (saltOf (F.e w) 0) ∧ ∀ i, H (saltOf (F.e w) (i+1)) ↔ op w i = false
  lk : ∀ x, ¬ H (h .lk x)
theorem fine_bas {F : Fam S W} {op} (o : F.Ok H U m md op) : ∀ x, Fine H U (F.bas (m := m) (md := md) op x)
  | .inl x => fine_hd (o.coins _) (o.ok _ _ x.2.1) x.2.2
  | .inr (w, 0) => ⟨fun y => (o.e w).2.2.1 y.2, .inr (.inl (o.e w).2.1), _, (o.e w).1, by simp [Fam.bas, Fam.xh, saltOf, Sub]⟩
  | .inr (w, i+1) => by
    obtain ⟨a, b, _, d⟩ := o.e w
    have d := d i
    cases e : op w i <;> simp only [Fam.bas, Fam.xh, e] <;> simp only [e] at d
    · exact ⟨fun y => o.lk _ y.2, .inl ⟨.inr (.inl b), d.2 trivial⟩, _, a, by simp [linkOf, saltOf, Sub]⟩
    · exact ⟨fun y => by simpa using d.1 y.2, .inr (.inl b), _, a, by simp [saltOf, Sub]⟩
theorem side (hU : ∀ s, U s → ∃ g x, s = h g x ∧ Bd H x) {F : Fam S W} {op} (o : F.Ok H U m md op) :
    Side H (Com H U) (F.bas (m := m) (md := md) op) where
  cl := com_closed hU
  gc := fun _ c => c.1
  gl := fun x => (fine_bas o x).1
  opq := fun x => (fine_bas o x).2.1
  clean := fun x _ c n => by
    obtain ⟨s, u, y⟩ := (fine_bas o x).2.2
    exact c.2 s u (y.trans n)
theorem xh_inj (F : Fam S W) {op} {x y} (e : F.xh op x = F.xh op y) : x = y := by
  obtain ⟨v, i⟩ := x; obtain ⟨w, j⟩ := y
  have := F.einj v w
  cases i <;> cases j <;> simp only [Fam.xh] at e <;> (repeat' split at e) <;> simp [saltOf, linkOf] at e <;> grind
theorem xh_ne {F : Fam S W} {op} (o : F.Ok H U m md op) (x : Idx m md) (y) : F.hd x ≠ F.xh op y := by
  intro e
  have z : ∃ t, F.xh op y = h .salt t ∨ F.xh op y = h .lk t := by
    obtain ⟨w, j⟩ := y
    cases j
    · exact ⟨_, .inl rfl⟩
    · simp only [Fam.xh]; split
      · exact ⟨_, .inl rfl⟩
      · exact ⟨_, .inr rfl⟩
  obtain ⟨t, z⟩ := z
  rw [← e] at z
  unfold Fam.hd at z
  rcases id_hd (o.ok _ _ x.2.1) x.2.2 with u | u
  · rcases z with z | z <;> rw [z] at u <;> cases u
  · obtain ⟨_, v⟩ := nf_head (p := F.P x.1.1 x.1.2.1) (r := F.r x.1.1) (i := x.1.2.1) u.1
    rcases z with z | z <;> rw [z] at v <;> cases v
theorem hd_inj (F : Fam S W) (ok : ∀ s i, i < m s → OK H U (F.P s i) (F.r s) i (md s i)) (x y : Idx m md)
    (e : F.hd x = F.hd y) : x = y ∨ (x.1.2.2.isNf ∧ y.1.2.2.isNf) := by
  obtain ⟨⟨s, i, a⟩, hx⟩ := x
  obtain ⟨⟨t, j, b⟩, hy⟩ := y
  have e : (F.P s i).hd (F.r s) i a = (F.P t j).hd (F.r t) j b := e
  rcases id_hd (ok _ _ hx.1) hx.2 with u | u <;> rcases id_hd (ok _ _ hy.1) hy.2 with v | v
  · simp only [e] at u; rw [u] at v; simp at v
    obtain ⟨c, d, rfl, g⟩ := v
    cases F.inj _ _ d; cases Hd.code_inj (Prod.ext c g); exact .inl rfl
  · simp only [e] at u; rw [u] at v; simp at v
  · simp only [e] at u; rw [v] at u; simp at u
  · exact .inr ⟨u.1, v.1⟩

macro "rl" : tactic => `(tactic| repeat' first | assumption | (apply Rel.base; assumption) | apply Rel.pair | apply Rel.h | apply Rel.msk | apply Rel.siv | apply Rel.enc)

theorem Rel.ofEq {C : Tm → Prop} {I} {L R : I → Tm} {t u} (e : u = t ∧ C t) : Rel C L R t u := e.1.symm ▸ .base e.2
theorem rel_fld {C : Tm → Prop} {I} {L R : I → Tm} (n0 : ∀ n, C (num n)) {p q : Plan} {r s i} {m : Mode} (ag : Agree C (Rel C L R) p q m)
    (ch : ∀ x, m.act x → Rel C L R (p.hd r i x) (q.hd s i x)) (f : Fld) : Rel C L R (p.fld r i f) (q.fld s i f) := by
  have z0 := n0 0
  have z1 := n0 1
  have N : Rel C L R (nonce r i) (nonce s i) := ch (.f .N) trivial
  have nf : ∀ {A B x y md} j, AgN C (Rel C L R) A B x y md → md ≠ .hid →
      (md = .del → ∀ g, Rel C L R (dm A r i j g) (dm B s i j g)) → Rel C L R (inNf A r i j x) (inNf B s i j y) := by
    intro A B x y md j a ne dl
    have := n0 j
    cases md
    · exact (ne rfl).elim
    · obtain ⟨n, rfl, rfl, rfl, c⟩ := a; exact .base c
    · obtain ⟨rfl, rfl, rfl, c, d, e⟩ := a
      simp only [inNf, dumNf, nfOf, lamOf, cmRaw, pkOf]; rl
    · obtain ⟨n, n', rfl, rfl, rfl, _, _, _, _, _, _, _⟩ := a
      simp only [inNf, Real.nf, nfOf, lamOf, cmOf, cmRaw, rcmOf, pkOf]; rl
    · obtain ⟨rfl, rfl, rfl, c, d⟩ := a
      have u1 := dl rfl .rho
      have u2 := dl rfl .rcm
      have u3 := dl rfl .bl
      simp only [dm, DT.tag] at u1 u2 u3
      simp only [inNf, dumNf, nfOf, lamOf, cmRaw, pkOf]; rl
  have f0 : Rel C L R (p.nf0 r i) (q.nf0 s i) := by
    by_cases e : m.n0 = .hid; exact ch (.f .nf0) e; exact nf 0 ag.n0 e fun x g => ch (.d0 g) x
  have f1 : Rel C L R (p.nf1 r i) (q.nf1 s i) := by
    by_cases e : m.n1 = .hid; exact ch (.f .nf1) e; exact nf 1 ag.n1 e fun x g => ch (.d1 g) x
  have d0 : Rel C L R (p.ad0 r i) (q.ad0 s i) := by simp only [Plan.ad0, adOf]; rl
  have d1 : Rel C L R (p.ad1 r i) (q.ad1 s i) := by simp only [Plan.ad1, adOf]; rl
  by_cases a : m.act (.f f)
  · exact ch _ a
  have g1 := ag.o1
  have mu := ch .mu
  have k := ch .k
  have rc := ch .rcm1
  have pk := ch .pk1
  cases f
  case nf0 => exact f0
  case nf1 => exact f1
  case N => exact N
  case cm0 =>
    cases e : m.o0
    · exact (a e).elim
    · obtain ⟨e1, e2, c1, c2, c3⟩ := ag.o0 e
      simp only [Plan.fld, Plan.k0, Plan.pk0, e1, e2, cmOf, cmRaw, rcmOf, kOwn, pkOwn, pkOf, blOwn]; rl
    · exact .h _ (.pair (.ofEq (ag.x0 e)) (.pair f0 (.pair (ch .rcm0 e) (ch .pk0 e))))
  case hdr0 =>
    obtain ⟨e1, e2, c1, c2, c3⟩ := ag.o0 (by simpa [Mode.act] using a)
    simp only [Plan.fld, Plan.k0, Plan.pk0, e1, e2, cmOf, cmRaw, rcmOf, hdrOf, padOf, kOwn, pkOwn, pkOf, blOwn]; rl
  all_goals
    cases e : m.o1 <;> simp only [Mode.act, e] at a mu k rc pk <;> (try (simp at a; done)) <;> rw [e] at g1
  all_goals
    simp only [Ag1] at g1
    first
    | exact .h _ (.pair (.ofEq g1) (.pair f1 (.pair (rc (.inl trivial)) (pk trivial))))
    | (have rc := rc (.inr trivial)
       obtain ⟨_, _, _, _, _, _, _, e1, e2, e3, _, _⟩ := g1
       refine .h _ (.pair ?_ (.pair f1 (.pair rc ?_))) <;> simp only [Plan.v1, Plan.pk1, e1, e2, e3] <;> rl; done)
    | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, e1, e2, _, _, _⟩ := g1
       have mu := mu (.inr trivial)
       simp only [Plan.hd, Plan.mu1, e1, e2] at mu
       simp only [Plan.fld, e1, e2, encOf]; rl; done)
    | (have mu := mu (.inl trivial)
       obtain ⟨_, _, _, _, _, e1, e2, _, _, _, _, _, _⟩ := g1
       simp only [Plan.hd, Plan.mu1, e1, e2] at mu
       simp only [Plan.fld, Plan.cm1, Plan.k1, Plan.pk1, Plan.v1, Plan.text, e1, e2, encOf, kPay, kNote, cmOf, cmRaw, rcmOf, hdrOf, padOf, memOf]; rl; done)
    | (have k : Rel C L R (p.k1 r i) (q.k1 s i) := k trivial
       obtain ⟨_, _, _, _, _, _, e1, e2, e3, _, _, _⟩ := g1
       simp only [Plan.fld, Plan.cm1, Plan.pk1, Plan.v1, Plan.text, e1, e2, e3, cmOf, cmRaw, rcmOf, hdrOf, padOf, memOf]; rl; done)
    | (obtain ⟨_, _, _, e1, e2, e3, _, _, _, _, _, _, _⟩ := g1
       simp only [Plan.fld, Plan.cm1, Plan.k1, Plan.pk1, Plan.v1, Plan.text, e1, e2, e3, encOf, kPay, kNote, cmOf, cmRaw, rcmOf, hdrOf, padOf, memOf, muOf, opad, fsOf, Addr.adr, Addr.au, Addr.body]; rl; done)
    | (obtain ⟨_, _, e1, e2, e3, _, _, _, _⟩ := g1
       simp only [Plan.fld, Plan.cm1, Plan.k1, Plan.pk1, Plan.v1, Plan.text, e1, e2, e3, cmOf, cmRaw, rcmOf, hdrOf, padOf, memOf, kOwn, pkOwn, pkOf, blOwn]; rl; done)

/-- Two families of builds and versions (any number of sessions, accounts, cells) with the same cell counts, the same leakage
class per cell, agreement on opened objects and the same equality pattern of hidden nf are statically equivalent, for an
attacker who also knows every term of Com. -/
theorem equal_leakage (hU : ∀ s, U s → ∃ g x, s = h g x ∧ Bd H x) {F G : Fam S W} {op}
    (oF : F.Ok H U m md op) (oG : G.Ok H U m md op)
    (ag : ∀ s i, i < m s → Agree (Com H U) (Rel (Com H U) (F.bas (m := m) (md := md) op) (G.bas op)) (F.P s i) (G.P s i) (md s i))
    (st : ∀ w i, op w i = true → G.st w i = F.st w i ∧ Com H U (F.st w i))
    (pat : ∀ x y : Idx m md, x.1.2.2.isNf → y.1.2.2.isNf → (F.hd x = F.hd y ↔ G.hd x = G.hd y)) :
    SE (Com H U) (F.frame (m := m) (md := md) op) (G.frame op) := by
  refine static_equiv (side hU oF) (side hU oG) ?_ ?_
  · rintro (x | x) (y | y)
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rcases hd_inj F oF.ok x y e with rfl | ⟨a, b⟩; rfl; exact (pat x y a b).1 e
      · rcases hd_inj G oG.ok x y e with rfl | ⟨a, b⟩; rfl; exact (pat x y a b).2 e
    · exact ⟨fun e => (xh_ne oF x y e).elim, fun e => (xh_ne oG x y e).elim⟩
    · exact ⟨fun e => (xh_ne oF y x e.symm).elim, fun e => (xh_ne oG y x e.symm).elim⟩
    · exact ⟨fun e => xh_inj F e ▸ rfl, fun e => xh_inj G e ▸ rfl⟩
  · rintro (⟨⟨s, i, x⟩, l, ⟨f, e⟩ | a⟩ | x | ⟨w, i⟩)
    · cases e
      exact rel_fld (fun n => com_closed hU _ (.num n)) (ag s i l)
        (fun x a => .chal (Sum.inl (⟨(s, i, x), l, a⟩ : Idx m md))) f
    · exact .chal (Sum.inl (⟨(s, i, x), l, a⟩ : Idx m md))
    · exact .chal (Sum.inr x)
    · have := Rel.chal (C := Com H U) (L := F.bas (m := m) (md := md) op) (R := G.bas op) (Sum.inr (w, i+1))
      cases e : op w i <;> simp only [Fam.bas, Fam.xh, e] at this
      · exact this
      · exact .h _ (.pair this (.ofEq (st w i e)))
end
end WalletSymbolic
