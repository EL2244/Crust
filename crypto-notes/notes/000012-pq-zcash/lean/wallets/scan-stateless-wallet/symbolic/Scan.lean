import SymbolicModel
/-! Scan as executable functions of keys and one chain item; completeness, order independence, one reading,
unique nullifier, Build as a function of (z, hk, V). -/
namespace WalletSymbolic
open Tm
set_option linter.unusedSectionVars false
section
variable [Sc]

/-! ## Chain items -/
/-- a cell as recorded on chain; amt is the consensus value of the leaf of action 0 (phi for cell 0, else 0) -/
structure Cell where
  (nf0 nf1 cm0 cm1 N hdr0 hdr1 c out mem : Tm)
  amt : Nat
  deriving DecidableEq
structure Mint where
  (pos prev : Tm)       -- (height, index); previous hash
  mu : Nat
  (N cm c out mem : Tm)
  deriving DecidableEq
inductive Item | cell (c : Cell) | mint (m : Mint)
  deriving DecidableEq
/-- one output with its label, as every client computes it -/
structure Outp where
  (ad rho cm hdr c out mem : Tm)
  (mint kem : Bool)
  amt : Nat
  pos : Tm
  deriving DecidableEq
def Cell.o0 (c : Cell) : Outp := ⟨adOf c.nf0 c.N 0, c.nf0, c.cm0, c.hdr0, num 0, num 0, num 0, false, false, c.amt, num 0⟩
def Cell.o1 (c : Cell) : Outp := ⟨adOf c.nf1 c.N 1, c.nf1, c.cm1, c.hdr1, c.c, c.out, c.mem, false, true, 0, num 0⟩
def Mint.ad (m : Mint) : Tm := adMint (m.pos ⊗ m.prev) m.mu m.N
def Mint.o (m : Mint) : Outp := ⟨m.ad, m.ad, m.cm, num 0, m.c, m.out, m.mem, true, true, m.mu, m.pos⟩
def Item.outs : Item → List Outp | .cell c => [c.o0, c.o1] | .mint m => [m.o]
def Item.nfs : Item → List Tm | .cell c => [c.nf0, c.nf1] | .mint _ => []
def Outp.w (o : Outp) : Tm := num (if o.mint then 1 else 0) ⊗ num o.amt ⊗ o.pos
def Outp.lam (o : Outp) : Tm := lamOf o.cm o.w
def vmax : Nat := 2251799813685248   -- 2^51

/-! ## Scan -/
def Open (k pk : Tm) (o : Outp) : Option Nat :=
  if o.mint then (if o.cm = cmOf k pk (num 0) o.rho then some 0 else none) else
  match o.hdr with
  | msk (num v) p => if p = padOf k o.cm ∧ v < vmax ∧ o.amt ≤ v ∧ o.cm = cmOf k pk (num v) o.rho then some v else none
  | _ => none
/-- Dec by re-encryption, from dtk alone -/
def Dec (dt c ad : Tm) : Option (Tm × Tm) :=
  match c with
  | enc e mu d q => if e = ekOf dt d ∧ q = sgOf dt d ⊗ ad then some (d, mu) else none
  | _ => none
def Lab (mu c ad : Tm) : Option Tm :=
  match c with
  | enc _ mu' d (_ ⊗ ad') => if mu' = mu ∧ ad' = ad then some d else none
  | _ => none
/-- a reading; x is bl for In and Own, au for Out; d is 0 for Own -/
structure Rd where
  (k pk x d : Tm)
  v : Nat
  deriving DecidableEq
def In (ow iv : Tm) (o : Outp) : Option Rd :=
  if o.kem then
    match Dec (dtOf iv ow) o.c o.ad with
    | some (d, mu) =>
      (Open (kNote mu o.ad d (pkOf ow (blOf iv ow d))) (pkOf ow (blOf iv ow d)) o).map
        fun v => ⟨kNote mu o.ad d (pkOf ow (blOf iv ow d)), pkOf ow (blOf iv ow d), blOf iv ow d, d, v⟩
    | none => none
  else none
def Own (chg ow : Tm) (o : Outp) : Option Rd :=
  if o.mint then none else
  (Open (kOwn chg o.ad) (pkOwn chg ow o.ad) o).map
    fun v => ⟨kOwn chg o.ad, pkOwn chg ow o.ad, blOwn (kOwn chg o.ad) ow, num 0, v⟩
def Out (ovk : Tm) (o : Outp) : Option Rd :=
  if o.kem then
    match o.out with
    | msk (pk ⊗ au) p =>
      if p = opad ovk o.ad o.cm (num 0) then
        match Lab (muOf ovk o.ad (pk ⊗ au) (num 0)) o.c o.ad with
        | some d => (Open (kNote (muOf ovk o.ad (pk ⊗ au) (num 0)) o.ad d pk) pk o).map
            fun v => ⟨kNote (muOf ovk o.ad (pk ⊗ au) (num 0)) o.ad d pk, pk, au, d, v⟩
        | none => none
      else none
    | _ => none
  else none
def Memo (k : Tm) (o : Outp) : Option Tm :=
  match o.mem with
  | siv k' (a ⊗ t) => if k' = h .mem k ∧ a = o.ad ⊗ o.cm then some t else none
  | _ => none

theorem open_spec {k pk o v} (e : Open k pk o = some v) :
    o.cm = cmOf k pk (num v) o.rho ∧ v < vmax ∧ (if o.mint then v = 0 else o.amt ≤ v) := by
  unfold Open at e
  split at e
  · split at e
    · cases e; simp_all [vmax]
    · cases e
  · split at e
    · split at e
      · rename_i hm _ _ _ _ hc; cases e; exact ⟨hc.2.2.2, hc.2.1, by simp [hm, hc.2.2.1]⟩
      · cases e
    · cases e
theorem dec_spec {dt c ad d mu} (e : Dec dt c ad = some (d, mu)) : c = enc (ekOf dt d) mu d (sgOf dt d ⊗ ad) := by
  unfold Dec at e
  split at e
  · split at e
    · rename_i hc; cases e; rw [hc.1, hc.2]
    · cases e
  · cases e
theorem in_spec {ow iv o x} (e : In ow iv o = some x) : o.kem = true ∧ ∃ mu, o.c = encOf (mkAddr ow iv x.d) mu o.ad ∧
    x.k = kNote mu o.ad x.d x.pk ∧ x.pk = pkOf ow x.x ∧ x.x = blOf iv ow x.d ∧ Open x.k x.pk o = some x.v := by
  unfold In at e
  split at e
  · rename_i hk
    split at e
    · rename_i d mu hd
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
      exact ⟨hk, mu, dec_spec hd, rfl, rfl, rfl, hv⟩
    · cases e
  · cases e
theorem own_spec {chg ow o x} (e : Own chg ow o = some x) :
    x.k = kOwn chg o.ad ∧ x.pk = pkOf ow x.x ∧ x.x = blOwn x.k ow ∧ x.d = num 0 ∧ Open x.k x.pk o = some x.v := by
  unfold Own at e
  split at e
  · cases e
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨rfl, rfl, rfl, rfl, hv⟩
theorem out_spec {ovk o x} (e : Out ovk o = some x) :
    x.k = kNote (muOf ovk o.ad (x.pk ⊗ x.x) (num 0)) o.ad x.d x.pk ∧ Open x.k x.pk o = some x.v := by
  unfold Out at e
  split at e
  · split at e
    · split at e
      · split at e
        · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp e
          exact ⟨rfl, hv⟩
        · cases e
      · cases e
    · cases e
  · cases e

/-! ## One reading per commitment (o, o' any two outputs with equal cm: covers copies) -/
theorem open_unique {k pk o v k' pk' o' v'} (e : Open k pk o = some v) (e' : Open k' pk' o' = some v') (c : o.cm = o'.cm) :
    k = k' ∧ pk = pk' ∧ v = v' ∧ o.rho = o'.rho := by
  have a := (open_spec e).1
  have b := (open_spec e').1
  rw [c, b] at a
  simp [cmOf, cmRaw, rcmOf] at a
  simp [a]
theorem in_in {ow iv ow' iv' o o' x x'} (e : In ow iv o = some x) (e' : In ow' iv' o' = some x') (c : o.cm = o'.cm) :
    x = x' ∧ ow = ow' ∧ iv = iv' ∧ o.ad = o'.ad ∧ o.rho = o'.rho ∧ o.c = o'.c := by
  obtain ⟨_, mu, a1, a2, a3, a4, a5⟩ := in_spec e
  obtain ⟨_, mu', b1, b2, b3, b4, b5⟩ := in_spec e'
  obtain ⟨u1, u2, u3, u4⟩ := open_unique a5 b5 c
  cases x; cases x'
  simp only at *
  subst a4 b4; subst a3 b3; subst a2 b2
  simp [kNote, pkOf, blOf, bkOf, dkOf] at u1 u2
  simp [a1, b1, u1, u3, u4]
theorem own_own {chg ow chg' ow' o o' x x'} (e : Own chg ow o = some x) (e' : Own chg' ow' o' = some x') (c : o.cm = o'.cm) :
    x = x' ∧ ow = ow' ∧ chg = chg' ∧ o.ad = o'.ad ∧ o.rho = o'.rho := by
  obtain ⟨a2, a3, a4, a6, a5⟩ := own_spec e
  obtain ⟨b2, b3, b4, b6, b5⟩ := own_spec e'
  obtain ⟨u1, u2, u3, u4⟩ := open_unique a5 b5 c
  cases x; cases x'
  simp only at *
  subst a2 b2; subst a4 b4; subst a3 b3
  simp [kOwn, pkOf] at u1 u2
  simp [u1, u2, u3, u4, a6, b6]
theorem out_out {ovk ovk' o o' x x'} (e : Out ovk o = some x) (e' : Out ovk' o' = some x') (c : o.cm = o'.cm) :
    x = x' ∧ ovk = ovk' ∧ o.ad = o'.ad ∧ o.rho = o'.rho := by
  obtain ⟨a2, a5⟩ := out_spec e
  obtain ⟨b2, b5⟩ := out_spec e'
  obtain ⟨u1, u2, u3, u4⟩ := open_unique a5 b5 c
  cases x; cases x'
  simp only at *
  subst a2 b2
  simp [kNote, muOf] at u1
  simp [u1, u3, u4]
theorem in_own {ow iv chg ow' o o' x x'} (e : In ow iv o = some x) (e' : Own chg ow' o' = some x') : o.cm ≠ o'.cm := by
  intro c
  obtain ⟨_, mu, _, a2, _, _, a5⟩ := in_spec e
  obtain ⟨b2, _, _, _, b5⟩ := own_spec e'
  have u := (open_unique a5 b5 c).1
  rw [a2, b2] at u; simp [kNote, kOwn] at u
theorem out_own {ovk chg ow' o o' x x'} (e : Out ovk o = some x) (e' : Own chg ow' o' = some x') : o.cm ≠ o'.cm := by
  intro c
  obtain ⟨a2, a5⟩ := out_spec e
  obtain ⟨b2, _, _, _, b5⟩ := own_spec e'
  have u := (open_unique a5 b5 c).1
  rw [a2, b2] at u; simp [kNote, kOwn] at u
/-- payee and payer views agree on key (so on the memo), pk, d and value -/
theorem in_out {ow iv ovk o x x'} (e : In ow iv o = some x) (e' : Out ovk o = some x') :
    x.k = x'.k ∧ x.pk = x'.pk ∧ x.d = x'.d ∧ x.v = x'.v ∧ Memo x.k o = Memo x'.k o := by
  obtain ⟨_, mu, _, a2, _, _, a5⟩ := in_spec e
  obtain ⟨b2, b5⟩ := out_spec e'
  obtain ⟨u1, u2, u3, _⟩ := open_unique a5 b5 rfl
  refine ⟨u1, u2, ?_, u3, by rw [u1]⟩
  rw [a2, b2] at u1; simp [kNote] at u1; exact u1.2.1
/-- a (pk, k) disclosure that passes Open is the reading of whoever is credited -/
theorem disclosure_unique {ow iv o x k pk v} (e : In ow iv o = some x) (d : Open k pk o = some v) :
    k = x.k ∧ pk = x.pk ∧ v = x.v := by
  obtain ⟨_, _, _, _, _, _, a5⟩ := in_spec e
  obtain ⟨u1, u2, u3, _⟩ := open_unique d a5 rfl
  exact ⟨u1, u2, u3⟩
theorem ow_inj {A B : Acct} (e : A.ow = B.ow) : A = B := by
  cases A; cases B
  simp [Acct.ow, Acct.nk, Acct.vs, Acct.Z] at e
  simp [e.1]
/-- (address, mu_s) proves delivery -/
theorem delivery {ow iv d mu o v} (hk : o.kem = true) (hc : o.c = encOf (mkAddr ow iv d) mu o.ad)
    (ho : Open (kNote mu o.ad d (mkAddr ow iv d).pk) (mkAddr ow iv d).pk o = some v) :
    In ow iv o = some ⟨kNote mu o.ad d (mkAddr ow iv d).pk, (mkAddr ow iv d).pk, blOf iv ow d, d, v⟩ := by
  simp only [mkAddr] at ho
  simp [In, hk, hc, encOf, mkAddr, Dec, ho]

/-! ## Credit, wallet state -/
def credit (A : Acct) (o : Outp) : Option (Real × Nat) :=
  ((In A.ow A.iv o).or (Own A.chg A.ow o)).map
    fun x => (⟨x.k, x.x, num x.v, o.rho, o.w⟩, if o.mint then o.amt else x.v - o.amt)
theorem credit_cases {A o n} (e : credit A o = some n) : ∃ x, (In A.ow A.iv o = some x ∨ Own A.chg A.ow o = some x) ∧
    n = (⟨x.k, x.x, num x.v, o.rho, o.w⟩, if o.mint then o.amt else x.v - o.amt) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp e
  refine ⟨x, ?_, rfl⟩
  cases hi : In A.ow A.iv o with
  | none => rw [hi] at hx; exact .inr (by simpa using hx)
  | some y => rw [hi] at hx; exact .inl (by simpa using hx)
theorem credit_spec {A o n} (e : credit A o = some n) :
    o.cm = cmOf n.1.k (pkOf A.ow n.1.bl) n.1.v n.1.rho ∧ n.1.rho = o.rho ∧ n.1.w = o.w ∧
    ∃ v, n.1.v = num v ∧ v < vmax ∧ (if o.mint then v = 0 ∧ n.2 = o.amt else o.amt ≤ v ∧ n.2 = v - o.amt) := by
  obtain ⟨x, hx, rfl⟩ := credit_cases e
  have : x.pk = pkOf A.ow x.x ∧ Open x.k x.pk o = some x.v := by
    rcases hx with hx | hx
    · obtain ⟨_, _, _, _, a3, _, a5⟩ := in_spec hx; exact ⟨a3, a5⟩
    · obtain ⟨_, a3, _, _, a5⟩ := own_spec hx; exact ⟨a3, a5⟩
  obtain ⟨s1, s2, s3⟩ := open_spec this.2
  refine ⟨by rw [← this.1]; exact s1, rfl, rfl, x.v, rfl, s2, ?_⟩
  cases hm : o.mint <;> simp [hm] at s3 ⊢ <;> exact s3
/-- a commitment is credited to one account, under one label -/
theorem credit_unique {A B o o' n n'} (e : credit A o = some n) (e' : credit B o' = some n') (c : o.cm = o'.cm) :
    A = B ∧ o.ad = o'.ad ∧ o.rho = o'.rho ∧ n.1.k = n'.1.k ∧ n.1.bl = n'.1.bl ∧ n.1.v = n'.1.v := by
  obtain ⟨x, hx, rfl⟩ := credit_cases e
  obtain ⟨y, hy, rfl⟩ := credit_cases e'
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨rfl, a, _, b, d, _⟩ := in_in hx hy c; exact ⟨ow_inj a, b, d, rfl, rfl, rfl⟩
  · exact absurd c (in_own hx hy)
  · exact absurd c.symm (in_own hy hx)
  · obtain ⟨rfl, a, _, b, d⟩ := own_own hx hy c; exact ⟨ow_inj a, b, d, rfl, rfl, rfl⟩
/-- a credited output copied under another nf or N (or the other action) is credited to nobody -/
theorem copy_rejected {A B : Acct} {c c' : Cell} {n} (e : credit A c.o1 = some n) :
    (c'.cm1 = c.cm1 → c'.nf1 ≠ c.nf1 ∨ c'.N ≠ c.N → credit B c'.o1 = none) ∧ (c'.cm0 = c.cm1 → credit B c'.o0 = none) := by
  constructor
  · intro hc hd
    cases h' : credit B c'.o1 with
    | none => rfl
    | some n' =>
      have := (credit_unique h' e hc).2.1
      simp [Cell.o1, adOf] at this; simp [this] at hd
  · intro hc
    cases h' : credit B c'.o0 with
    | none => rfl
    | some n' =>
      have := (credit_unique h' e hc).2.1
      simp [Cell.o1, Cell.o0, adOf] at this

/-- witness of the spend statement -/
structure Wit where
  (nk pol bl v rho rcm w : Tm)
def Wit.lam (x : Wit) : Tm := lamOf (cmRaw x.v x.rho x.rcm (pkOf (h .ow (x.nk ⊗ x.pol)) x.bl)) x.w
def Wit.nf (x : Wit) : Tm := nfOf x.nk x.rcm x.lam x.bl
theorem wit_unique {x y : Wit} (e : x.lam = y.lam) : x = y := by
  cases x; cases y
  simp [Wit.lam, lamOf, cmRaw, pkOf] at e
  simp [e]
def witOf (A : Acct) (n : Real) : Wit := ⟨A.nk, A.pol, n.bl, n.v, n.rho, rcmOf n.k (pkOf A.ow n.bl) n.v n.rho, n.w⟩
/-- a credited note opens its leaf under the spend statement -/
theorem spendable {A o n} (e : credit A o = some n) : (witOf A n.1).lam = o.lam ∧ (witOf A n.1).nf = n.1.nf A := by
  obtain ⟨a, _, c, _⟩ := credit_spec e
  refine ⟨?_, rfl⟩
  rw [Outp.lam, a, ← c]; rfl
/-- Spent is complete and sound: a spend witness opens the leaf iff it shows the wallet's nf; it then has the account's policy -/
theorem spent_exact {A o n} (e : credit A o = some n) (x : Wit) :
    (x.lam = o.lam ↔ x.nf = n.1.nf A) ∧ (x.lam = o.lam → x.pol = A.pol ∧ x.v = n.1.v) := by
  obtain ⟨a, b⟩ := spendable e
  refine ⟨⟨fun l => ?_, fun l => ?_⟩, fun l => ?_⟩
  · rw [wit_unique (l.trans a.symm)]; exact b
  · rw [← b] at l; simp only [Wit.nf, nfOf, Tm.h.injEq, Tm.pair.injEq] at l; exact l.2.2.2.1.trans a
  · rw [wit_unique (l.trans a.symm)]; exact ⟨rfl, rfl⟩
/-- what consensus keeps distinct: the nf beside a proved output, (height, index) of a mint -/
def Outp.slot (o : Outp) : Bool × Tm := (o.mint, if o.mint then o.pos else o.rho)
theorem nf_slot {A B o o' n n'} (e : credit A o = some n) (e' : credit B o' = some n') (q : n.1.nf A = n'.1.nf B) :
    A = B ∧ o.slot = o'.slot := by
  have l := ((spent_exact e' (witOf A n.1)).1.mpr q).symm.trans (spendable e).1
  simp only [Outp.lam, lamOf, Outp.w, Tm.h.injEq, Tm.pair.injEq, Tm.num.injEq] at l
  obtain ⟨a, _, r, _⟩ := credit_unique e e' l.2.1.symm
  refine ⟨a, ?_⟩
  have m := l.2.2.1
  have p := l.2.2.2.2
  cases hm : o.mint <;> cases hm' : o'.mint <;> simp [Outp.slot, hm, hm', r, p] at m ⊢

def outs (C : List Item) : List Outp := C.flatMap Item.outs
def nfs (C : List Item) : List Tm := C.flatMap Item.nfs
def notes (A : Acct) (C : List Item) : List (Real × Nat) := (outs C).filterMap (credit A)
def sent (ovk : Tm) (C : List Item) : List Rd := (outs C).filterMap (Out ovk)
def recv (ow iv : Tm) (C : List Item) : List Rd := (outs C).filterMap (In ow iv)
def unspent (A : Acct) (C : List Item) : List (Real × Nat) := (notes A C).filter fun n => decide (n.1.nf A ∉ nfs C)
def balance (A : Acct) (C : List Item) : Nat := ((unspent A C).map (·.2)).sum
def Valid (C : List Item) : Prop := (outs C).Pairwise fun o o' => o.slot ≠ o'.slot
instance (C) : Decidable (Valid C) := by unfold Valid; infer_instance
theorem credited_nf_distinct (A : Acct) {C} (v : Valid C) : (notes A C).Pairwise fun n n' => n.1.nf A ≠ n'.1.nf A :=
  List.Pairwise.filterMap (credit A) (fun _ _ r _ e _ e' q => r (nf_slot e e' q).2) v
theorem any_order (A : Acct) {C C'} (p : C.Perm C') :
    (notes A C).Perm (notes A C') ∧ (sent A.ovk C).Perm (sent A.ovk C') ∧ (recv A.ow A.iv C).Perm (recv A.ow A.iv C') ∧
    (unspent A C).Perm (unspent A C') ∧ balance A C = balance A C' := by
  have po : (outs C).Perm (outs C') := p.flatMap_right _
  have pn : (nfs C).Perm (nfs C') := p.flatMap_right _
  have pu : (unspent A C).Perm (unspent A C') := by
    unfold unspent
    simp only [pn.mem_iff]
    exact (po.filterMap _).filter _
  exact ⟨po.filterMap _, po.filterMap _, po.filterMap _, pu, (pu.map _).sum_nat⟩
/-- the cache value f(keys, chain) and its one-item update -/
def st (A : Acct) (C : List Item) := (notes A C, sent A.ovk C, nfs C)
def stStep (A : Acct) (s : List (Real × Nat) × List Rd × List Tm) (i : Item) :=
  (s.1 ++ i.outs.filterMap (credit A), s.2.1 ++ i.outs.filterMap (Out A.ovk), s.2.2 ++ i.nfs)
theorem fold_batch (A : Acct) (C C' : List Item) : C'.foldl (stStep A) (st A C) = st A (C ++ C') := by
  induction C' generalizing C with
  | nil => simp
  | cons i t ih =>
    have : stStep A (st A C) i = st A (C ++ [i]) := by simp [stStep, st, notes, sent, nfs, outs]
    rw [List.foldl_cons, this, ih]; simp

/-! ## Build -/
def cellOf (p : Plan) (r : Tm) (i amt : Nat) : Cell :=
  ⟨p.fld r i .nf0, p.fld r i .nf1, p.fld r i .cm0, p.fld r i .cm1, p.fld r i .N, p.fld r i .hdr0, p.fld r i .hdr1,
   p.fld r i .c, p.fld r i .out, p.fld r i .mem, amt⟩
def cR : Option Real → Tm | none => num 0 | some n => n.k ⊗ n.bl ⊗ n.v ⊗ n.rho ⊗ n.w
def cO : Out1 → Tm
  | .own v t => num 0 ⊗ v ⊗ t
  | .pay A v t kp => num (if kp then 1 else 2) ⊗ v ⊗ t ⊗ A.pk ⊗ A.body
def cP (p : Plan) : Tm := p.a0.Z ⊗ p.a1.Z ⊗ cR p.i0 ⊗ cR p.i1 ⊗ p.b0.Z ⊗ p.b1.Z ⊗ p.v0 ⊗ cO p.o1
def cL : List Plan → Tm | [] => num 0 | p :: t => cP p ⊗ cL t
/-- x = branch id, parameter text and scopes -/
def VOf (x : Tm) (ps : List Plan) : Tm := h .vv (x ⊗ cL ps)
theorem Z_inj {A B : Acct} (e : A.Z = B.Z) : A = B := by cases A; cases B; simp [Acct.Z] at e; simp [e]
theorem cR_inj {a b} (e : cR a = cR b) : a = b := by
  rcases a with _ | ⟨_, _, _, _, _⟩ <;> rcases b with _ | ⟨_, _, _, _, _⟩ <;> simp [cR] at e ⊢; exact e
theorem cO_inj {a b} (e : cO a = cO b) : a = b := by
  rcases a with _ | ⟨⟨_, _, _, _⟩, _, _, _ | _⟩ <;> rcases b with _ | ⟨⟨_, _, _, _⟩, _, _, _ | _⟩ <;>
    simp [cO, Addr.body] at e ⊢ <;> simp [e]
theorem cP_inj {a b} (e : cP a = cP b) : a = b := by
  cases a; cases b
  simp only [cP, Tm.pair.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  rw [Z_inj e1, Z_inj e2, cR_inj e3, cR_inj e4, Z_inj e5, Z_inj e6, e7, cO_inj e8]
theorem cL_inj {a b} (e : cL a = cL b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cL] at e ⊢
  | cons p t ih =>
    cases b with
    | nil => simp [cL] at e
    | cons q u => simp only [cL, Tm.pair.injEq] at e; rw [cP_inj e.1, ih e.2]
theorem V_inj {x y a b} (e : VOf x a = VOf y b) : x = y ∧ a = b := by
  simp only [VOf, Tm.h.injEq, Tm.pair.injEq] at e; exact ⟨e.2.1, cL_inj e.2.2⟩
def coin (z hk x : Tm) (ps : List Plan) : Tm := hedgedSalt z hk (VOf x ps)
/-- the recorded cells of a build, phi being the fee at the anchor of the mined version -/
def Build (z hk x : Tm) (ps : List Plan) (phi : Nat) : List Item :=
  ps.mapIdx fun i p => .cell (cellOf p (coin z hk x ps) i (if i = 0 then phi else 0))
theorem coin_iff {z hk x ps z' hk' x' ps'} :
    coin z hk x ps = coin z' hk' x' ps' ↔ z = z' ∧ hk = hk' ∧ VOf x ps = VOf x' ps' := by simp [coin, hedgedSalt]
/-- equal (hk, z, V) give equal released terms -/
theorem build_equal {z hk x ps z' hk' x' ps' phi} (a : z = z') (b : hk = hk') (c : VOf x ps = VOf x' ps') :
    Build z hk x ps phi = Build z' hk' x' ps' phi := by
  obtain ⟨rfl, rfl⟩ := V_inj c; rw [a, b]
theorem own0 (p : Plan) (r i amt v) (hv : p.v0 = num v) (l : v < vmax) (a : amt ≤ v) :
    Own p.b0.chg p.b0.ow (cellOf p r i amt).o0 = some ⟨p.k0 r i, p.pk0 r i, blOwn (p.k0 r i) p.b0.ow, num 0, v⟩ := by
  simp [Own, Open, cellOf, Cell.o0, Plan.fld, hdrOf, hv, l, a, Plan.k0, Plan.pk0, Plan.ad0]
theorem own1 (p : Plan) (r i amt v t) (ho : p.o1 = .own (num v) t) (l : v < vmax) :
    Own p.b1.chg p.b1.ow (cellOf p r i amt).o1 = some ⟨p.k1 r i, p.pk1 r i, blOwn (p.k1 r i) p.b1.ow, num 0, v⟩ := by
  simp [Own, Open, cellOf, Cell.o1, Plan.fld, hdrOf, ho, l, Plan.k1, Plan.pk1, Plan.ad1, Plan.cm1, Plan.v1]
theorem in1 (p : Plan) (r i amt v t kp ow iv d) (ho : p.o1 = .pay (mkAddr ow iv d) (num v) t kp) (l : v < vmax) :
    In ow iv (cellOf p r i amt).o1 = some ⟨p.k1 r i, p.pk1 r i, blOf iv ow d, d, v⟩ := by
  simp [In, Dec, Open, cellOf, Cell.o1, Plan.fld, hdrOf, ho, l, Plan.k1, Plan.pk1, Plan.ad1, Plan.cm1, Plan.v1,
    encOf, kPay, mkAddr]
theorem out1 (p : Plan) (r i amt v t A) (ho : p.o1 = .pay A (num v) t true) (l : v < vmax) :
    Out p.b1.ovk (cellOf p r i amt).o1 = some ⟨p.k1 r i, A.pk, A.au, A.d, v⟩ := by
  simp [Out, Lab, Open, cellOf, Cell.o1, Plan.fld, hdrOf, ho, l, Plan.k1, Plan.pk1, Plan.ad1, Plan.cm1, Plan.v1,
    encOf, kPay, Addr.adr, fsOf]
theorem memo1 (p : Plan) (r i amt) : Memo (p.k1 r i) (cellOf p r i amt).o1 = some p.text := by
  simp [Memo, cellOf, Cell.o1, Plan.fld, memOf, Plan.ad1]
def mkMint (ovk : Tm) (A : Addr) (pos prev : Tm) (mu : Nat) (N text fs : Tm) : Mint :=
  let ad := adMint (pos ⊗ prev) mu N
  let cm := cmOf (kPay ovk A ad fs) A.pk (num 0) ad
  ⟨pos, prev, mu, N, cm, encOf A (muOf ovk ad A.adr fs) ad, msk A.adr (opad ovk ad cm fs), memOf (kPay ovk A ad fs) ad cm text⟩
theorem mint_in (ovk pos prev mu N t fs) (B : Acct) (d) :
    ∃ n, credit B (mkMint ovk (B.addr d) pos prev mu N t fs).o = some (n, mu) ∧
      Memo n.k (mkMint ovk (B.addr d) pos prev mu N t fs).o = some t := by
  simp [credit, In, Dec, Open, Memo, mkMint, Mint.o, Mint.ad, encOf, kPay, Acct.addr, mkAddr, memOf]
theorem credit_of_own {A : Acct} {o x} (e : Own A.chg A.ow o = some x) :
    credit A o = some (⟨x.k, x.x, num x.v, o.rho, o.w⟩, if o.mint then o.amt else x.v - o.amt) := by
  cases hi : In A.ow A.iv o with
  | none => simp [credit, hi, e]
  | some y => exact absurd rfl (in_own hi e)

/-- Completeness from key and chain: C is ANY list of items (any order, any junk) holding the build's cells. -/
theorem complete {z hk x ps phi C i p} (hC : ∀ it ∈ Build z hk x ps phi, it ∈ C) (hp : ps[i]? = some p) :
    let r := coin z hk x ps
    let amt := if i = 0 then phi else 0
    (∀ v, p.v0 = num v → v < vmax → amt ≤ v → ∃ n, (n, v - amt) ∈ notes p.b0 C ∧ n.k = p.k0 r i) ∧
    (∀ v t, p.o1 = .own (num v) t → v < vmax → ∃ n, (n, v) ∈ notes p.b1 C ∧ n.k = p.k1 r i) ∧
    (∀ (B : Acct) d v t kp, p.o1 = .pay (B.addr d) (num v) t kp → v < vmax →
      (∃ n, (n, v) ∈ notes B C ∧ n.k = p.k1 r i) ∧ ⟨p.k1 r i, p.pk1 r i, blOf B.iv B.ow d, d, v⟩ ∈ recv B.ow B.iv C) ∧
    (∀ A v t, p.o1 = .pay A (num v) t true → v < vmax → ⟨p.k1 r i, A.pk, A.au, A.d, v⟩ ∈ sent p.b1.ovk C) ∧
    (∀ n v, p.i0 = some n → (n, v) ∉ unspent p.a0 C) ∧ (∀ n v, p.i1 = some n → (n, v) ∉ unspent p.a1 C) := by
  intro r amt
  have hm : Item.cell (cellOf p r i amt) ∈ C := by
    apply hC
    apply List.mem_of_getElem? (i := i)
    simp [Build, List.getElem?_mapIdx, hp, r, amt]
  have h0 : (cellOf p r i amt).o0 ∈ outs C := List.mem_flatMap.mpr ⟨_, hm, by simp [Item.outs]⟩
  have h1 : (cellOf p r i amt).o1 ∈ outs C := List.mem_flatMap.mpr ⟨_, hm, by simp [Item.outs]⟩
  have n0 : p.nf0 r i ∈ nfs C := List.mem_flatMap.mpr ⟨_, hm, by simp [Item.nfs, cellOf, Plan.fld]⟩
  have n1 : p.nf1 r i ∈ nfs C := List.mem_flatMap.mpr ⟨_, hm, by simp [Item.nfs, cellOf, Plan.fld]⟩
  refine ⟨fun v a b c => ⟨_, List.mem_filterMap.mpr ⟨_, h0, credit_of_own (own0 p r i amt v a b c)⟩, rfl⟩,
    fun v t a b => ⟨_, List.mem_filterMap.mpr ⟨_, h1, credit_of_own (own1 p r i amt v t a b)⟩, rfl⟩,
    fun B d v t kp a b => ?_, fun A v t a b => List.mem_filterMap.mpr ⟨_, h1, out1 p r i amt v t A a b⟩,
    fun n v a => ?_, fun n v a => ?_⟩
  · have e := in1 p r i amt v t kp B.ow B.iv d a b
    refine ⟨⟨⟨p.k1 r i, blOf B.iv B.ow d, num v, (cellOf p r i amt).o1.rho, (cellOf p r i amt).o1.w⟩,
      List.mem_filterMap.mpr ⟨_, h1, ?_⟩, rfl⟩, List.mem_filterMap.mpr ⟨_, h1, e⟩⟩
    simp only [credit, e]; rfl
  · simp only [Plan.nf0, a, inNf] at n0; simp [unspent, n0]
  · simp only [Plan.nf1, a, inNf] at n1; simp [unspent, n1]

def poss (C : List Item) : List Tm := C.flatMap fun | .cell _ => [] | .mint m => [m.pos]
/-- No nf twice and distinct (height, rank) of mints give Valid -/
theorem valid_of_nodup {C} (a : (nfs C).Nodup) (b : (poss C).Nodup) : Valid C := by
  have ea : nfs C = ((outs C).filter fun o => !o.mint).map (·.rho) := by
    clear a b; induction C with
    | nil => rfl
    | cons i t ih => cases i <;> simp_all [nfs, outs, Item.nfs, Item.outs, Cell.o0, Cell.o1, Mint.o]
  have eb : poss C = ((outs C).filter fun o => o.mint).map (·.pos) := by
    clear a b ea; induction C with
    | nil => rfl
    | cons i t ih => cases i <;> simp_all [poss, outs, Item.outs, Cell.o0, Cell.o1, Mint.o]
  rw [ea, List.Nodup, List.pairwise_map, List.pairwise_filter] at a
  rw [eb, List.Nodup, List.pairwise_map, List.pairwise_filter] at b
  refine (a.and b).imp ?_
  intro o o' q
  cases hm : o.mint <;> cases hm' : o'.mint <;> simp [Outp.slot, hm, hm'] at q ⊢ <;> exact q
/-! ## Prove: e = G(prove; z', hk, sh, anchor data, states/signatures/carry); s is index 0, salt_i is index i + 1 -/
def eOf (z hk sh anc all : Tm) : Tm := h .salt (num 0 ⊗ z ⊗ hk ⊗ sh ⊗ anc ⊗ all)
def saltOf (e : Tm) (i : Nat) : Tm := h .salt (num 1 ⊗ e ⊗ num i)
def linkOf (e stt : Tm) (i : Nat) : Tm := h .lk (saltOf e (i + 1) ⊗ stt)
/-! ## Probes, mints, memos and records -/
/-- the ek of any address beside (pk, d, sg) of address d: credited iff the two ek are equal (visible already; under MK = same
account and scope), and then as a payment to d -/
theorem probe_scope (p : Plan) (r i amt v t kp) (B : Acct) (e d) (ho : p.o1 = .pay { B.addr d with e := e } (num v) t kp)
    (l : v < vmax) : ((In B.ow B.iv (cellOf p r i amt).o1).isSome ↔ e = (B.addr d).e) ∧
    ∀ x, In B.ow B.iv (cellOf p r i amt).o1 = some x → x.d = d := by
  have a : ∀ x, In B.ow B.iv (cellOf p r i amt).o1 = some x → e = (B.addr d).e ∧ x.d = d := fun x hx => by
    obtain ⟨_, mu, c, _⟩ := in_spec hx
    simp [cellOf, Cell.o1, Plan.fld, ho, encOf, Acct.addr, mkAddr] at c
    obtain ⟨c1, _, c3, _⟩ := c
    subst c3; exact ⟨c1, rfl⟩
  refine ⟨⟨fun s => ?_, fun s => ?_⟩, fun x hx => (a x hx).2⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 s; exact (a x hx).1
  · subst s; rw [in1 p r i amt v t kp B.ow B.iv d ho l]; rfl
def Mint.flds (m : Mint) : List Tm := [m.cm, m.c, m.out, m.mem]
theorem memo_spec {k o t} : Memo k o = some t ↔ o.mem = memOf k o.ad o.cm t := by
  refine ⟨fun e => ?_, fun e => by simp [Memo, e, memOf]⟩
  unfold Memo at e
  split at e
  · split at e
    · rename_i q hc; cases e; rw [q, hc.1, hc.2]; rfl
    · cases e
  · cases e
/-- one mem field is read under one key, one label and one cm, to one text (no memo transplant) -/
theorem memo_unique {k k' o o' t t'} (e : Memo k o = some t) (e' : Memo k' o' = some t') (m : o.mem = o'.mem) :
    k = k' ∧ o.ad = o'.ad ∧ o.cm = o'.cm ∧ t = t' := by
  rw [memo_spec.1 e, memo_spec.1 e'] at m; simp [memOf] at m; simp [m]
def dumWit (A : Acct) (N : Tm) (j : Nat) : Wit :=
  ⟨A.nk, A.pol, h .dbl (A.chg ⊗ A.ow ⊗ N ⊗ num j), num 0, h .drho (A.chg ⊗ A.ow ⊗ N ⊗ num j), h .drcm (A.chg ⊗ A.ow ⊗ N ⊗ num j), num 0⟩
/-- a record is the account's own only if nf_1 is a held note's or the dummy of (N, 1) -/
def Mine (A : Acct) (C : List Item) (c : Cell) : Prop := (∃ n ∈ notes A C, c.nf1 = n.1.nf A) ∨ c.nf1 = (dumWit A c.N 1).nf
theorem mine_complete (p : Plan) (r i amt C) (hi : ∀ n, p.i1 = some n → ∃ v, (n, v) ∈ notes p.a1 C) :
    Mine p.a1 C (cellOf p r i amt) := by
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  cases i1 with
  | none => exact .inr rfl
  | some n => obtain ⟨v, m⟩ := hi n rfl; exact .inl ⟨_, m, rfl⟩
/-- then every spend witness of that action has the account's policy -/
theorem mine_sound {A C c} (m : Mine A C c) (x : Wit) (e : x.nf = c.nf1) : x.nk = A.nk ∧ x.pol = A.pol := by
  have u : ∀ y : Wit, x.nf = y.nf → x = y := fun y q =>
    wit_unique (by simp only [Wit.nf, nfOf, Tm.h.injEq, Tm.pair.injEq] at q; exact q.2.2.2.1)
  rcases m with ⟨n, _, m⟩ | m
  · rw [u (witOf A n.1) (e.trans m)]; exact ⟨rfl, rfl⟩
  · rw [u _ (e.trans m)]; exact ⟨rfl, rfl⟩
/-- a holder of ovk forges a record in a cell of its own account: Out accepts, Mine refuses -/
theorem ovk_forges (p : Plan) (r i amt v t A C) (ho : p.o1 = .pay A (num v) t true) (l : v < vmax) (ne : p.a1 ≠ p.b1) :
    (Out p.b1.ovk (cellOf p r i amt).o1).isSome ∧ ¬ Mine p.b1 C (cellOf p r i amt) := by
  refine ⟨by rw [out1 p r i amt v t A ho l]; rfl, fun m => ne (ow_inj ?_)⟩
  obtain ⟨a0, a1, i0, i1, b0, b1, v0, o1⟩ := p
  have : a1.nk = b1.nk ∧ a1.pol = b1.pol := by
    cases i1 with
    | none => exact mine_sound m (dumWit a1 (nonce r i) 1) rfl
    | some n => exact mine_sound m (witOf a1 n) rfl
  simp only [Acct.ow, this.1, this.2]

/-! ## Sanity: mint to Alice; Alice pays Bob 30 (keep) and Carol 20 (no record), fee 2 -/
end
attribute [local instance] scMK
namespace ScanExecutable
def al : Acct := ⟨nm 1, nm 2, nm 3⟩
def bo : Acct := ⟨nm 4, nm 5, nm 6⟩
def ca : Acct := ⟨nm 7, nm 8, nm 9⟩
def m0 : Mint := mkMint (nm 20) (al.addr (nm 21)) (num 1) (num 2) 100 (nm 22) (nm 23) (num 0)
def n0 : Option Real := (credit al m0.o).map (·.1)
def p0 (v : Nat) (A : Addr) : Plan := ⟨al, al, none, n0, al, al, num 50, .pay A (num v) (nm 30) true⟩
def p1 : Plan := ⟨al, al, none, none, al, al, num 0, .pay (ca.addr (nm 32)) (num 20) (nm 33) false⟩
def tx : List Item := Build (nm 40) (nm 41) (num 7) [p0 30 (bo.addr (nm 31)), p1] 2
def ch : List Item := .mint m0 :: tx
theorem sane : Valid ch ∧ balance al [.mint m0] = 100 ∧ balance al ch = 48 ∧ balance bo ch = 30 ∧ balance ca ch = 20 ∧
    balance al ch.reverse = 48 ∧ (sent al.ovk ch).map (·.v) = [30] ∧ sent bo.ovk ch = [] ∧ (notes al ch).length = 3 := by
  decide +kernel
end ScanExecutable

/-! ## Negative examples: a deleted rule breaks the matching theorem -/
namespace ScanNegatives
/-- label without N: a retry on one real input repeats c under different coins; the real label does not -/
def cNoN (p : Plan) (A : Addr) (r : Tm) (i : Nat) : Tm :=
  encOf A (muOf p.b1.ovk (adOf (p.nf1 r i) (num 0) 1) A.adr (num 0)) (adOf (p.nf1 r i) (num 0) 1)
theorem noN (p : Plan) (A v t n r r' i) (hi : p.i1 = some n) (ho : p.o1 = .pay A v t true) (hr : r ≠ r') :
    cNoN p A r i = cNoN p A r' i ∧ p.fld r i .c ≠ p.fld r' i .c := by
  simp [cNoN, Plan.nf1, hi, inNf, Plan.fld, ho, encOf, Plan.ad1, adOf, nonce, hr]
/-- V without the value: replayed z gives two builds with the same N and c (same payee shown) and different cm -/
def noVal (p : Plan) : Plan := match p.o1 with | .pay A _ t k => { p with o1 := .pay A (num 0) t k } | _ => p
theorem V_without_value (z hk x : Tm) (A : Addr) :
    let p := ScanExecutable.p0 30 A; let q := ScanExecutable.p0 31 A
    let r := coin z hk x [noVal p]; let r' := coin z hk x [noVal q]
    p.fld r 0 .N = q.fld r' 0 .N ∧ p.fld r 0 .c = q.fld r' 0 .c ∧ p.fld r 0 .cm1 ≠ q.fld r' 0 .cm1 :=
  ⟨rfl, rfl, by simp [Plan.fld, Plan.cm1, cmOf, cmRaw, Plan.v1, ScanExecutable.p0]⟩
/-- V with the body only (no pk): equal V, equal N and cm0, different c -/
def noPk (p : Plan) : Plan := match p.o1 with | .pay A v t k => { p with o1 := .pay { A with pk := num 0 } v t k } | _ => p
theorem V_without_pk (z hk x : Tm) (A : Addr) (pk' : Tm) (hp : A.pk ≠ pk') :
    let p := ScanExecutable.p0 30 A; let q := ScanExecutable.p0 30 { A with pk := pk' }
    let r := coin z hk x [noPk p]; let r' := coin z hk x [noPk q]
    p.fld r 0 .N = q.fld r' 0 .N ∧ p.fld r 0 .cm0 = q.fld r' 0 .cm0 ∧ p.fld r 0 .c ≠ q.fld r' 0 .c :=
  ⟨rfl, rfl, by simp [Plan.fld, ScanExecutable.p0, encOf, muOf, Addr.adr, hp]⟩
/-- An illustration, true by definition: if cm ignored rho, two notes that differ only in rho would share one nullifier -/
def nfNoRho (x : Wit) : Tm := Wit.nf { x with rho := num 0 }
theorem cm_without_rho (x : Wit) (rho' : Tm) : nfNoRho x = nfNoRho { x with rho := rho' } := rfl
/-- Dec without re-encryption: a different ek (address d1; under MK another scope) with label and pk of address d2 is credited iff both are one account's -/
def In' (ow iv : Tm) (o : Outp) : Option Nat :=
  match o.c with
  | enc (ek s _) mu d _ => if s = sdOf (dtOf iv ow) then
      Open (kNote mu o.ad d (pkOf ow (blOf iv ow d))) (pkOf ow (blOf iv ow d)) o else none
  | _ => none
def mix (A1 A2 : Addr) : Addr := { A2 with e := A1.e }
theorem no_reencryption (B B' : Acct) (d1 d2 r : Tm) (hd : (B'.addr d1).e ≠ (B.addr d2).e) :
    let o := (cellOf (ScanExecutable.p0 30 (mix (B'.addr d1) (B.addr d2))) r 0 0).o1
    (In' B.ow B.iv o = some 30 ↔ B'.iv = B.iv ∧ B'.ow = B.ow) ∧ In B.ow B.iv o = none := by
  refine ⟨?_, Option.not_isSome_iff_eq_none.1 fun x => hd ((probe_scope _ r 0 0 30 _ _ B _ d2 rfl (by decide)).1.1 x)⟩
  simp [In', Open, cellOf, Cell.o1, Plan.fld, hdrOf, Plan.k1, Plan.pk1, Plan.ad1, Plan.cm1, Plan.v1, ScanExecutable.p0,
    encOf, kPay, mkAddr, mix, Acct.addr, ekOf, sdOf, dtOf, vmax]
/-- the test amt <= v in Open is needed: Own refuses an output 0 below the fee (no spend witness value exists) -/
theorem below_fee : credit ScanExecutable.al (cellOf ScanExecutable.p1 (nm 0) 0 1).o0 = none := by decide +kernel
/-- limits of the model: Out and a bare (pk, k) opening accept although In rejects (false ek in c),
so neither proves delivery; the test of a (d, pk, k) disclosure, Open, does not read d -/
theorem out_is_not_delivery : let o := (cellOf (ScanExecutable.p0 30 { ScanExecutable.bo.addr (nm 31) with e := num 0 }) (nm 0) 0 0).o1
    ((Out ScanExecutable.al.ovk o).map fun x => (x.pk, x.d, x.v)) = some ((ScanExecutable.bo.addr (nm 31)).pk, nm 31, 30) ∧
    In ScanExecutable.bo.ow ScanExecutable.bo.iv o = none := by decide +kernel
/-- a wallet that drops the nf list and deletes spent notes on the fly is order dependent -/
def prune (A : Acct) (s : List (Real × Nat)) (i : Item) :=
  (s.filter fun n => decide (n.1.nf A ∉ i.nfs)) ++ i.outs.filterMap (credit A)
theorem prune_order : ((ScanExecutable.ch.foldl (prune ScanExecutable.al) []).map (·.2)).sum = 48 ∧
    ((ScanExecutable.ch.reverse.foldl (prune ScanExecutable.al) []).map (·.2)).sum = 148 := by decide +kernel
/-- without the no-repeat rule (Valid) a replayed cell is credited twice under one nf -/
theorem replay : ¬ Valid (ScanExecutable.tx ++ ScanExecutable.tx) ∧ balance ScanExecutable.bo (ScanExecutable.tx ++ ScanExecutable.tx) = 60 := by decide +kernel
/-- MK: addresses of one scope share ek, others do not; a diversified DK shares none -/
theorem scope_shared : (ScanExecutable.bo.addr (nm 1)).e = (ScanExecutable.bo.addr (nm 9)).e ∧ (ScanExecutable.bo.addr (nm 1)).e ≠ (ScanExecutable.bo.addr (nm 2)).e ∧
    (@Acct.addr scDiv ScanExecutable.bo (nm 1)).e ≠ (@Acct.addr scDiv ScanExecutable.bo (nm 9)).e := by decide +kernel
end ScanNegatives
end WalletSymbolic
