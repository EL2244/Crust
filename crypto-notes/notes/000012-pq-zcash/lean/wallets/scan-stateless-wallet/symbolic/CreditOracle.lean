import StaticEquivalence
import Scan
/-! Credit oracle (symbolic CCA step of the privacy argument): on outputs the attacker makes by one recipe in both worlds, In and Own
answer alike, unless the output copies a challenge c or cm (whose label is the challenge's). -/
namespace WalletSymbolic
open Tm
set_option linter.unusedSectionVars false

def Cl (U : Tm → Prop) (t : Tm) : Prop := ∀ s, U s → ¬ Sub s t
/-- hypotheses on one side -/
structure CS (H U : Tm → Prop) {I : Type} (L : I → Tm) : Prop where
  side : Side H (Com H U) L
  has : ∀ i, ∃ s, U s ∧ Sub s (L i)
  tags : ∀ s, U s → ∃ g x, s = h g x ∧ (g = .hsalt ∨ g = .nf ∨ g = .salt)
  nobl : ∀ i x w y, L i ≠ h .bl x ∧ L i ≠ h .blo (h .bl x ⊗ w) ∧ L i ≠ pkOf y (h .blo (h .bl x ⊗ w))  -- no handle is bk, bl or pk of an address
structure ORel (Q : Tm → Tm → Prop) (o o' : Outp) : Prop where
  ad : Q o.ad o'.ad
  rho : Q o.rho o'.rho
  cm : Q o.cm o'.cm
  hdr : Q o.hdr o'.hdr
  c : Q o.c o'.c
  mint : o'.mint = o.mint
  kem : o'.kem = o.kem
  amt : o'.amt = o.amt
/-- every output of a chain item has rho inside its label -/
theorem rho_in_ad {it : Item} {o} (m : o ∈ it.outs) : Sub o.rho o.ad := by
  cases it <;> simp [Item.outs] at m
  · rcases m with rfl | rfl <;> simp [Cell.o0, Cell.o1, adOf, Sub]
  · subst m; simp [Mint.o]

theorem open_hdr {k pk o v} (e : Open k pk o = some v) (m : o.mint = false) : o.hdr = msk (num v) (padOf k o.cm) := by
  unfold Open at e
  simp only [m] at e
  split at e
  · rename_i x; cases x
  · split at e
    · split at e
      · rename_i q hc; cases e; rw [q, hc.1]
      · cases e
    · cases e
theorem open_move [Sc] {k pk o v k' pk'} {o' : Outp} (e : Open k pk o = some v) (m : o'.mint = o.mint) (a : o'.amt = o.amt)
    (c : o'.cm = cmOf k' pk' (num v) o'.rho) (d : o.mint = false → o'.hdr = msk (num v) (padOf k' o'.cm)) :
    Open k' pk' o' = some v := by
  obtain ⟨_, s2, s3⟩ := open_spec e
  cases hm : o.mint
  · simp [hm] at s3
    simp only [Open, m, hm, d hm, a]
    simp [s2, s3, ← c]
  · simp [hm] at s3; subst s3
    simp only [Open, m, hm]; simp [← c]

section
variable {H U : Tm → Prop} {I : Type} {L R : I → Tm}
theorem Cl.sub {a b} (c : Cl U b) (s : Sub a b) : Cl U a := fun u x y => c u x (y.trans s)
theorem CS.clean (S : CS H U L) {t u} (r : Rel (Com H U) L R t u) (c : Cl U t) : u = t ∧ Com H U t :=
  r.clean S.side fun i x => by obtain ⟨s, a, b⟩ := S.has i; exact c s a (b.trans x)
theorem CS.cl_num (S : CS H U L) n : Cl U (num n) := fun s u x => by
  obtain ⟨_, _, rfl, _⟩ := S.tags s u; simp [Sub] at x
theorem CS.cl_pair (S : CS H U L) {a b} (x : Cl U a) (y : Cl U b) : Cl U (a ⊗ b) ∧ Cl U (msk a b) ∧ Cl U (ek a b) := by
  refine ⟨fun s u => ?_, fun s u => ?_, fun s u => ?_⟩ <;>
  (have := x s u; have := y s u; obtain ⟨_, _, rfl, _⟩ := S.tags s u; simp_all [Sub])
theorem CS.cl_h (S : CS H U L) {g a} (x : Cl U a) (n : g ≠ .hsalt ∧ g ≠ .nf ∧ g ≠ .salt := by simp) : Cl U (h g a) := fun s u => by
  have := x s u; obtain ⟨_, _, rfl, t⟩ := S.tags s u
  simp only [Sub, not_or]; refine ⟨fun e => ?_, this⟩
  cases e; rcases t with t | t | t <;> simp [t] at n
theorem CS.cl_enc (S : CS H U L) {a b c d} (x : Cl U a) (y : Cl U b) (z : Cl U c) (w : Cl U d) : Cl U (enc a b c d) := fun s u => by
  have := x s u; have := y s u; have := z s u; have := w s u; obtain ⟨_, _, rfl, _⟩ := S.tags s u; simp_all [Sub]
theorem CS.cl_cm (S : CS H U L) {k pk v rho} (a : Cl U k) (b : Cl U pk) (c : Cl U rho) :
    Cl U (cmOf k pk (num v) rho) ∧ Cl U (msk (num v) (padOf k (cmOf k pk (num v) rho))) := by
  have n := S.cl_num v
  have x : Cl U (cmOf k pk (num v) rho) :=
    S.cl_h (S.cl_pair n (S.cl_pair c (S.cl_pair (S.cl_h (S.cl_pair a (S.cl_pair b (S.cl_pair n c).1).1).1) b).1).1).1
  exact ⟨x, (S.cl_pair n (S.cl_h (S.cl_pair a x).1)).2.1⟩
theorem CS.unpair (S : CS H U L) (pat : ∀ i j, L i = L j → R i = R j) {a b u} (r : Rel (Com H U) L R (a ⊗ b) u) :
    ∃ a' b', u = a' ⊗ b' ∧ Rel (Com H U) L R a a' ∧ Rel (Com H U) L R b b' := by
  obtain ⟨_, d, x⟩ := Rel.des S.side pat r r (.fst ..)
  obtain ⟨_, e, y⟩ := Rel.des S.side pat r r (.snd ..)
  generalize hk : u = k at d e
  generalize hq : k = q at d e
  have d' : ∀ {t k m}, Des .fst t k m → ∃ b, t = m ⊗ b := fun d => by cases d; exact ⟨_, rfl⟩
  have e' : ∀ {t k m}, Des .snd t k m → ∃ b, t = b ⊗ m := fun d => by cases d; exact ⟨_, rfl⟩
  obtain ⟨_, f⟩ := d' d; obtain ⟨_, g⟩ := e' e
  rw [f] at g; cases g
  exact ⟨_, _, f, x, y⟩
theorem unh {g a u} (r : Rel (Com H U) L R (h g a) u) :
    Cl U (h g a) ∨ (∃ i, h g a = L i) ∨ ∃ a', Rel (Com H U) L R a a' := by
  rcases r.inv with ⟨c, _⟩ | ⟨i, e, _⟩ | x
  · exact .inl c.2
  · exact .inr (.inl ⟨i, e⟩)
  · cases x; exact .inr (.inr ⟨_, ‹_›⟩)

variable [Sc]
/-- one direction; dtk, prv, chg, ovk, addresses may all be known; only dk (so ivk) is hidden -/
theorem in_move (S : CS H U L) (pat : ∀ i j, L i = L j → R i = R j) {ow iv o o' x}
    (cw : Cl U ow) (ci : Cl U iv) (dk : Bd H (dkOf iv ow)) (wf : Sub o.rho o.ad)
    (q : ORel (Rel (Com H U) L R) o o') (nc : ∀ i, o.c ≠ L i ∧ o.cm ≠ L i) (e : In ow iv o = some x) :
    ∃ x', In ow iv o' = some x' ∧ x'.d = x.d ∧ x'.v = x.v ∧ x'.pk = x.pk := by
  obtain ⟨hk, mu, hc, h1, h2, h3, ho⟩ := in_spec e
  obtain ⟨k, pk, bl, d, v⟩ := x
  simp only at hc h1 h2 h3 ho; subst h3 h2 h1
  have hcm := (open_spec ho).1
  have rcm := q.cm; rw [hcm] at rcm
  have cd : Cl U d := by
    rcases unh rcm with c | ⟨i, c⟩ | ⟨_, r⟩
    · exact c.sub (by simp [Sub, pkOf, blOf, bkOf])
    · exact absurd (hcm.trans c) (nc i).2
    · obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
      obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
      obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
      rcases unh r with c | ⟨i, c⟩ | ⟨_, r⟩
      · exact c.sub (by simp [Sub, blOf, bkOf])
      · exact absurd c.symm (S.nobl i _ _ _).2.2
      · obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
        rcases unh r with c | ⟨i, c⟩ | ⟨_, r⟩
        · exact c.sub (by simp [Sub, bkOf])
        · exact absurd c.symm (S.nobl i _ _ ow).2.1
        · obtain ⟨_, _, _, r, _⟩ := S.unpair pat r
          rcases unh r with c | ⟨i, c⟩ | ⟨_, r⟩
          · exact c.sub (by simp [Sub])
          · exact absurd c.symm (S.nobl i _ ow ow).1
          · exact absurd (.inl dk) (r.good S.side)
  have ci := (S.cl_pair ci cw).1
  have cpk : Cl U (pkOf ow (blOf iv ow d)) := S.cl_h (S.cl_pair cw (S.cl_h (S.cl_pair (S.cl_h (S.cl_pair (S.cl_h ci) cd).1) cw).1)).1
  have csg : Cl U (sgOf (dtOf iv ow) d) := S.cl_h (S.cl_pair (S.cl_h ci) cd).1
  have ce : Cl U (ekOf (dtOf iv ow) d) := (S.cl_pair (S.cl_h (S.cl_h ci))
    (by rcases Sc.ok (dtOf iv ow) d with e | ⟨n, e⟩ <;> rw [e]; exact (S.cl_pair cd csg).1; exact S.cl_num n)).2.2
  have fin : ∀ mu', o'.c = encOf (mkAddr ow iv d) mu' o'.ad →
      o'.cm = cmOf (kNote mu' o'.ad d (pkOf ow (blOf iv ow d))) (pkOf ow (blOf iv ow d)) (num v) o'.rho →
      (o.mint = false → o'.hdr = msk (num v) (padOf (kNote mu' o'.ad d (pkOf ow (blOf iv ow d))) o'.cm)) →
      ∃ x', In ow iv o' = some x' ∧ x'.d = d ∧ x'.v = v ∧ x'.pk = pkOf ow (blOf iv ow d) := fun mu' a b c =>
    ⟨_, delivery (q.kem.trans hk) a (open_move ho q.mint q.amt b c), rfl, rfl, rfl⟩
  have same : Cl U mu → Cl U o.ad → ∃ x', In ow iv o' = some x' ∧ x'.d = d ∧ x'.v = v ∧ x'.pk = pkOf ow (blOf iv ow d) := by
    intro cm ca
    have ck : Cl U (kNote mu o.ad d (pkOf ow (blOf iv ow d))) := S.cl_h (S.cl_pair cm (S.cl_pair ca (S.cl_pair cd cpk).1).1).1
    have cc := S.cl_cm (v := v) ck cpk (ca.sub wf)
    have e1 := (S.clean q.ad ca).1
    have e2 := (S.clean q.rho (ca.sub wf)).1
    have e3 := (S.clean rcm cc.1).1
    have e4 := (S.clean q.c (hc ▸ S.cl_enc ce cm cd (S.cl_pair csg ca).1)).1
    refine fin mu (by rw [e4, e1, hc]) (by rw [e3, e1, e2]) fun m => ?_
    have hh := open_hdr ho m; rw [hcm] at hh
    rw [(S.clean q.hdr (hh ▸ cc.2)).1, hh, e1, e3]
  rcases unh rcm with c | ⟨i, c⟩ | ⟨_, r⟩
  · exact same (c.sub (by simp [Sub, rcmOf, kNote])) (c.sub (by simp [Sub, rcmOf, kNote]))
  · exact absurd (hcm.trans c) (nc i).2
  obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
  obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
  obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
  have rpk : Rel (Com H U) L R _ _ := .base (S.clean r cpk).2
  rcases q.c.inv with ⟨c, _⟩ | ⟨i, c, _⟩ | x
  · rw [hc] at c
    exact same (Cl.sub c.2 (by simp [Sub, encOf])) (Cl.sub c.2 (by simp [Sub, encOf]))
  · exact absurd c (nc i).1
  rw [hc] at x
  generalize hc' : o'.c = c' at x
  cases x; rename_i e' mu' d' q' r1 r2 r3 r4
  obtain ⟨_, _, rfl, r5, r6⟩ := S.unpair pat r4
  have rd : Rel (Com H U) L R d d := .base (S.clean r3 cd).2
  have rn : Rel (Com H U) L R (num v) (num v) := .base (S.side.cl _ (.num v))
  have rk : Rel (Com H U) L R (kNote mu o.ad d _) (kNote mu' o'.ad d _) := .h _ (.pair r2 (.pair q.ad (.pair rd rpk)))
  have rc : Rel (Com H U) L R (cmOf _ _ (num v) o.rho) (cmOf _ _ (num v) o'.rho) :=
    .h _ (.pair rn (.pair q.rho (.pair (.h _ (.pair rk (.pair rpk (.pair rn q.rho)))) rpk)))
  refine fin mu' ?_ (Rel.func S.side pat _ _ _ rcm rc) fun m => ?_
  · rw [hc', (S.clean r1 ce).1, (S.clean r3 cd).1, (S.clean r5 csg).1, Rel.func S.side pat _ _ _ r6 q.ad]; rfl
  · have hh := q.hdr; rw [open_hdr ho m] at hh
    exact Rel.func S.side pat _ _ _ hh (.msk rn (.h _ (.pair rk q.cm)))

theorem ORel.symm {C o o'} (q : ORel (Rel C L R) o o') : ORel (Rel C R L) o' o :=
  ⟨q.ad.symm, q.rho.symm, q.cm.symm, q.hdr.symm, q.c.symm, q.mint.symm, q.kem.symm, q.amt.symm⟩
def ansIn (ow iv : Tm) (o : Outp) : Option (Tm × Nat) := (In ow iv o).map fun x => (x.d, x.v)
/-- The credit oracle of an account with hidden ivk gives the same answer (reject, or d and v) in both worlds. -/
theorem credit_in (S : CS H U L) (S' : CS H U R) (pat : ∀ i j, L i = L j ↔ R i = R j) {ow iv o o'}
    (cw : Cl U ow) (ci : Cl U iv) (dk : Bd H (dkOf iv ow)) (wf : Sub o.rho o.ad) (wf' : Sub o'.rho o'.ad)
    (q : ORel (Rel (Com H U) L R) o o') (nc : ∀ i, o.c ≠ L i ∧ o.cm ≠ L i) : ansIn ow iv o = ansIn ow iv o' := by
  have f := Rel.func S'.side fun i j => (pat i j).2
  have nc' : ∀ i, o'.c ≠ R i ∧ o'.cm ≠ R i := fun i =>
    ⟨fun e => (nc i).1 (f _ _ _ q.c.symm (e ▸ .chal i)), fun e => (nc i).2 (f _ _ _ q.cm.symm (e ▸ .chal i))⟩
  cases a : In ow iv o with
  | some x =>
    obtain ⟨_, b, c, d, _⟩ := in_move S (fun i j => (pat i j).1) cw ci dk wf q nc a
    simp [ansIn, a, b, c, d]
  | none =>
    cases b : In ow iv o' with
    | none => simp [ansIn, a, b]
    | some y =>
      obtain ⟨_, c, _⟩ := in_move S' (fun i j => (pat i j).2) cw ci dk wf' q.symm nc' b
      rw [a] at c; cases c

/-- the challenge terms under o's label that would let Own accept: cm, or a released rcm or k (delegation, disclosure) -/
def OwnExc (L : I → Tm) (chg : Tm) (o : Outp) : Prop :=
  ∃ i, L i = o.cm ∨ L i = kOwn chg o.ad ∨ ∃ pk v, L i = rcmOf (kOwn chg o.ad) pk v o.rho
/-- chg hidden: what Own accepts holds no challenge material and is the same output in both worlds -/
theorem own_move (S : CS H U L) (pat : ∀ i j, L i = L j → R i = R j) {chg ow o o' x}
    (cw : Cl U ow) (bc : Bd H chg) (wf : Sub o.rho o.ad)
    (q : ORel (Rel (Com H U) L R) o o') (nc : ¬ OwnExc L chg o) (e : Own chg ow o = some x) :
    Cl U o.cm ∧ o'.cm = o.cm ∧ Own chg ow o' = some x := by
  obtain ⟨h1, h2, h3, h4, ho⟩ := own_spec e
  have hm : o.mint = false := by cases m : o.mint; rfl; simp [Own, m] at e
  obtain ⟨k, pk, bl, d, v⟩ := x
  simp only at h1 h2 h3 h4 ho; subst h3 h2 h1 h4
  have hcm := (open_spec ho).1
  have rcm := q.cm; rw [hcm] at rcm
  have ck : Cl U (kOwn chg o.ad) := by
    rcases unh rcm with c | ⟨i, c⟩ | ⟨_, r⟩
    · exact c.sub (by simp [Sub, rcmOf])
    · exact absurd ⟨i, .inl (hcm.trans c).symm⟩ nc
    · obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
      obtain ⟨_, _, _, _, r⟩ := S.unpair pat r
      obtain ⟨_, _, _, r, _⟩ := S.unpair pat r
      rcases unh r with c | ⟨i, c⟩ | ⟨_, r⟩
      · exact c.sub (by simp [Sub])
      · exact absurd ⟨i, .inr (.inr ⟨_, _, c.symm⟩)⟩ nc
      · obtain ⟨_, _, _, r, _⟩ := S.unpair pat r
        rcases unh r with c | ⟨i, c⟩ | ⟨_, r⟩
        · exact c
        · exact absurd ⟨i, .inr (.inl c.symm)⟩ nc
        · exact absurd (.inl bc) (r.good S.side)
  have ca : Cl U o.ad := ck.sub (by simp [Sub, kOwn])
  have cpk : Cl U (pkOf ow (blOwn (kOwn chg o.ad) ow)) := S.cl_h (S.cl_pair cw (S.cl_h (S.cl_pair ck cw).1)).1
  have cc := S.cl_cm (v := v) ck cpk (ca.sub wf)
  have e1 := (S.clean q.ad ca).1
  have e2 := (S.clean q.rho (ca.sub wf)).1
  have e3 := (S.clean rcm cc.1).1
  refine ⟨hcm ▸ cc.1, e3.trans hcm.symm, ?_⟩
  have : Open (kOwn chg o.ad) (pkOwn chg ow o.ad) o' = some v := by
    refine open_move ho q.mint q.amt (by rw [e3, e2]; rfl) fun m => ?_
    have hh := open_hdr ho m; rw [hcm] at hh
    rw [(S.clean q.hdr (hh ▸ cc.2)).1, hh, e3]
  simp only [Own, q.mint, hm, e1, this]; rfl
theorem credit_own (S : CS H U L) (S' : CS H U R) (pat : ∀ i j, L i = L j ↔ R i = R j) {chg ow o o'}
    (cw : Cl U ow) (bc : Bd H chg) (wf : Sub o.rho o.ad) (wf' : Sub o'.rho o'.ad)
    (q : ORel (Rel (Com H U) L R) o o') (nc : ¬ OwnExc L chg o) (nc' : ¬ OwnExc R chg o') :
    Own chg ow o = Own chg ow o' := by
  cases a : Own chg ow o with
  | some x => exact (own_move S (fun i j => (pat i j).1) cw bc wf q nc a).2.2.symm
  | none =>
    cases b : Own chg ow o' with
    | none => rfl
    | some y => rw [(own_move S' (fun i j => (pat i j).2) cw bc wf' q.symm nc' b).2.2] at a; cases a
end

/-- the excepted outputs carry the label of the honest cell, so its nf and N -/
theorem exc_label_in [Sc] {ow iv o x} {p : Plan} {r i f} (e : In ow iv o = some x)
    (c : o.c = p.fld r i f ∨ o.cm = p.fld r i f) : o.ad = p.ad1 r i := by
  obtain ⟨_, mu, hc, h1, _, _, ho⟩ := in_spec e
  rw [hc, (open_spec ho).1, h1] at c
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  cases f
  case nf0 => cases i0 <;> simp [Plan.fld, Plan.nf0, inNf, dumNf, Real.nf, nfOf, encOf, cmOf, cmRaw] at c
  case nf1 => cases i1 <;> simp [Plan.fld, Plan.nf1, inNf, dumNf, Real.nf, nfOf, encOf, cmOf, cmRaw] at c
  all_goals (cases o1 <;> simp [Plan.fld, Plan.cm1, Plan.k0, Plan.k1, encOf, cmOf, cmRaw, rcmOf, kNote, kOwn, kPay, nonce, hdrOf, memOf] at c <;> grind)
theorem exc_label_own [Sc] {chg ow o x} {p : Plan} {r i f} (e : Own chg ow o = some x)
    (c : o.cm = p.fld r i f) : o.ad = p.ad0 r i ∨ o.ad = p.ad1 r i := by
  obtain ⟨h1, _, _, _, ho⟩ := own_spec e
  rw [(open_spec ho).1, h1] at c
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  cases f
  case nf0 => cases i0 <;> simp [Plan.fld, Plan.nf0, inNf, dumNf, Real.nf, nfOf, cmOf, cmRaw] at c
  case nf1 => cases i1 <;> simp [Plan.fld, Plan.nf1, inNf, dumNf, Real.nf, nfOf, cmOf, cmRaw] at c
  all_goals (cases o1 <;> simp [Plan.fld, Plan.cm1, Plan.k0, Plan.k1, encOf, cmOf, cmRaw, rcmOf, kNote, kOwn, kPay, nonce, hdrOf, memOf] at c <;> grind)

attribute [local instance] scMK
namespace CreditOracle
/-- negative: a copy of the challenge output under its own label is related by recipes and splits the worlds -/
def pL : Plan := ScanExecutable.p0 30 (ScanExecutable.bo.addr (num 5))
def pR : Plan := ScanExecutable.p0 30 (ScanExecutable.ca.addr (num 5))
theorem exception_needed (C : Tm → Prop) (n : C (num 1)) :
    ORel (Rel C (pL.fld (nm 0) 0) (pR.fld (nm 0) 0)) (cellOf pL (nm 0) 0 0).o1 (cellOf pR (nm 0) 0 0).o1 ∧
    ansIn ScanExecutable.bo.ow ScanExecutable.bo.iv (cellOf pL (nm 0) 0 0).o1 = some (num 5, 30) ∧
    ansIn ScanExecutable.bo.ow ScanExecutable.bo.iv (cellOf pR (nm 0) 0 0).o1 = none :=
  ⟨⟨.h _ (.pair (.chal Fld.nf1) (.pair (.chal Fld.N) (.base n))), .chal Fld.nf1, .chal Fld.cm1, .chal Fld.hdr1, .chal Fld.c,
    rfl, rfl, rfl⟩, by decide +kernel, by decide +kernel⟩
/-- sanity: the hypotheses hold together; the handle is a challenge nonce -/
def H0 : Tm → Prop
  | nm _ => True
  | h g _ => g = .hsalt ∨ g = .vs ∨ g = .iv ∨ g = .dk ∨ g = .chg
  | _ => False
def rr (n : Nat) : Tm := hedgedSalt (nm 0) (num 0) (num n)
def U0 (s : Tm) : Prop := ∃ n, s = rr n
theorem cs (n : Nat) : CS H0 U0 (fun _ : Unit => nonce (rr n) 0) where
  side := ⟨com_closed (by rintro _ ⟨n, rfl⟩; exact ⟨_, _, rfl, .inl trivial⟩), fun _ c => c.1, fun _ b => by simp [nonce, H0] at b,
    fun _ t c x => c.2 _ ⟨n, rfl⟩ (Sub.trans (by simp [nonce, Sub]) x), fun _ => .inl ⟨.inl trivial, .inl rfl⟩⟩
  has := fun _ => ⟨_, ⟨n, rfl⟩, by simp [nonce, Sub]⟩
  tags := by rintro _ ⟨n, rfl⟩; exact ⟨_, _, rfl, .inl rfl⟩
  nobl := by simp [nonce, pkOf]
theorem keys_ok : Cl U0 ScanExecutable.bo.ow ∧ Cl U0 ScanExecutable.bo.iv ∧ Bd H0 (dkOf ScanExecutable.bo.iv ScanExecutable.bo.ow) ∧ Bd H0 ScanExecutable.bo.chg ∧
    Com H0 U0 (ScanExecutable.bo.addr (num 5)).pk ∧ Com H0 U0 (dtOf ScanExecutable.bo.iv ScanExecutable.bo.ow) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals first | (rintro _ ⟨n, rfl⟩; simp [rr, hedgedSalt, Sub, ScanExecutable.bo, Acct.ow, Acct.iv, Acct.nk, Acct.vs, Acct.pol, Acct.l15, Acct.fill, Acct.Z, Acct.addr, mkAddr, pkOf, blOf, bkOf, dkOf, dtOf]; done) | simp [H0, ScanExecutable.bo, Acct.iv, Acct.chg, Acct.vs, Acct.Z, Acct.addr, mkAddr, pkOf, dkOf, dtOf]
end CreditOracle
end WalletSymbolic
