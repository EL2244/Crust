/-! Theorem 1: valid witnesses for a part give an approval, a forgery or a collision.
A collision is excluded by asking that the hash be injective on a set S that holds every input hashed by the
witnesses, the target and the devices. A forgery is a pair (message, signature) decoded from a witness, and T holds these. -/
namespace HiddenSigRelation

/-- The opening of an effect commitment. -/
structure Eff (D X : Type) where
  lo : Nat
  hi : Nat
  pol : D
  theta : X
  pins : List D
deriving DecidableEq
/-- Effecting data: effect commitments, the expiry epoch, and everything else. -/
structure Tx (D X : Type) where
  us : List D
  eexp : Nat
  rest : X
deriving DecidableEq
/-- The statement of a part. rk serves the detached form, and alg, mu1, mu2 the digest form. -/
structure Stmt (D X : Type) where
  i : Nat
  u : D
  sh : D
  eexp : Nat
  e : Nat
  ids : List D
  rk : D
  alg : Nat
  mu1 : X
  mu2 : X
deriving DecidableEq
/-- Pairs (domain, input). X holds strings with no structure here. chain is the type of a key. -/
inductive In (D X : Type)
  | ak (alg : Nat) (chain : Bool) (xk : X)
  | leaf (alg frm untl : Nat) (a1 a2 : D)
  | fill (z : X)
  | node (level : Nat) (l r : D)
  | note (pol : D) (nu : X)
  | id (lam : D) (phi : X)
  | dum (z : X)
  | eff (o : Eff D X)
  | sh (tx : Tx D X)
  | msg (sh : D) (lo hi : Nat)
  | cert (sub pol : D) (untl : Nat)
  | au (alg lo hi : Nat) (pol : D)
  | auEarly (alg lo hi : Nat) (a1 a2 pol : D)
  | rk (salt : X) (au : D)
  | st (x : Stmt D X)
  | inner (d rk sh : D) (eexp e : Nat)
  | innerEarly (d rk sh : D) (eexp : Nat)
deriving DecidableEq
/-- A message (use, digest, salt). -/
abbrev Msg (D X : Type) := Nat × D × Option X
structure Key (X : Type) where
  alg : Nat
  chain : Bool
  pk : X

/-- The fixed functions, all arbitrary, and the sets S, Smu, Str and T. -/
structure Sys (D X : Type) where
  H : In D X → D
  S : In D X → Prop
  Ver : Nat → X → Msg D X → X → Prop
  exp : Nat → X → X
  R : Nat → X → Msg D X → X → Prop
  dec : Nat → X → Msg D X → X → X
  T : Msg D X → X → Prop
  digestForm : Nat → Prop
  Hmu : X × Msg D X → X
  Smu : X × Msg D X → Prop
  Str : X → Prop
  R0 : Nat → X → X → X → Prop
  dec0 : Nat → X → X → X → X

variable {D X : Type} (Y : Sys D X)
/-- d is the digest of the input a, which lies in S. -/
def Op (a : In D X) (d : D) : Prop := Y.S a ∧ Y.H a = d
def NoCollision : Prop :=
  (∀ a b, Y.S a → Y.S b → Y.H a = Y.H b → a = b) ∧
  (∀ a b, Y.Smu a → Y.Smu b → Y.Hmu a = Y.Hmu b → a = b) ∧
  (∀ alg p p', Y.digestForm alg → Y.Str p → Y.Str p' → Y.exp alg p = Y.exp alg p' → p = p')
def handle (k : Key X) : D := Y.H (.ak k.alg k.chain (Y.exp k.alg k.pk))

/-! ### Relations -/
def Row (alg : Nat) (a : D) (chain : Bool) (m : Msg D X) : Prop :=
  ∃ xk w, Op Y (.ak alg chain xk) a ∧ Y.R alg xk m w ∧ Y.T m (Y.dec alg xk m w)
/-- (C1) and (C2). -/
def C12 (x : Stmt D X) (lo hi : Nat) (pol : D) : Prop :=
  ∃ o : Eff D X, Op Y (.eff o) x.u ∧ o.lo = lo ∧ o.hi = hi ∧ o.pol = pol ∧ lo ≤ x.i ∧ x.i ≤ hi ∧
    ∀ (l : Nat) idl, x.ids[l]? = some idl →
      (∃ nu phi lam, Op Y (.note pol nu) lam ∧ o.pins[l]? = some lam ∧ Op Y (.id lam phi) idl) ∨ ∃ z, Op Y (.dum z) idl
inductive Path (x : D) : Nat → D → Prop
  | here : Path x 0 x
  | left {l y s r} : Path x l y → Op Y (.node l y s) r → Path x (l + 1) r
  | right {l y s r} : Path x l y → Op Y (.node l s y) r → Path x (l + 1) r
def C3 (alg : Nat) (a1 a2 pol : D) (eexp e : Nat) : Prop :=
  ∃ frm untl x, Op Y (.leaf alg frm untl a1 a2) x ∧ Path Y x 3 pol ∧ frm ≤ e ∧ eexp < untl
def Pair (alg : Nat) (a1 a2 _pol m : D) (_eexp : Nat) : Prop := Row Y alg a1 false (0, m, none) ∧ Row Y alg a2 false (0, m, none)
def Single (alg : Nat) (a1 a2 _pol m : D) (_eexp : Nat) : Prop := a1 = a2 ∧ Row Y alg a1 false (0, m, none)
def Chain (alg : Nat) (a1 a2 pol m : D) (eexp : Nat) : Prop := a1 = a2 ∧ ∃ sub untl c, Op Y (.cert sub pol untl) c ∧ eexp < untl ∧
  Row Y alg a1 true (1, c, none) ∧ Row Y alg sub false (0, m, none)
def Auth (alg lo hi : Nat) (a1 a2 pol sh : D) (eexp : Nat) : Prop := ∃ m, Op Y (.msg sh lo hi) m ∧
  (Pair Y alg a1 a2 pol m eexp ∨ Single Y alg a1 a2 pol m eexp ∨ Chain Y alg a1 a2 pol m eexp)
def RK (alg lo hi : Nat) (pol rk : D) : Prop := ∃ salt a, Op Y (.au alg lo hi pol) a ∧ Op Y (.rk salt a) rk
def AuthPlus (alg lo hi : Nat) (pol sh : D) (eexp e : Nat) : Prop :=
  ∃ a1 a2, C3 Y alg a1 a2 pol eexp e ∧ Auth Y alg lo hi a1 a2 pol sh eexp

def Inline (x : Stmt D X) : Prop :=
  ∃ alg lo hi pol, C12 Y x lo hi pol ∧ AuthPlus Y alg lo hi pol x.sh x.eexp x.e
def Detached (x : Stmt D X) : Prop :=
  (∃ alg lo hi pol, C12 Y x lo hi pol ∧ RK Y alg lo hi pol x.rk) ∧
  (∃ alg lo hi pol, RK Y alg lo hi pol x.rk ∧ AuthPlus Y alg lo hi pol x.sh x.eexp x.e)
def Wrapped (x : Stmt D X) : Prop := ∃ d X0, Op Y (.st x) d ∧
  (∃ x' alg lo hi pol d' rk, C12 Y x' lo hi pol ∧ Op Y (.st x') d' ∧ RK Y alg lo hi pol rk ∧
    Op Y (.inner d' rk x'.sh x'.eexp x'.e) X0) ∧
  (∃ alg lo hi pol rk sh eexp e, RK Y alg lo hi pol rk ∧ Op Y (.inner d rk sh eexp e) X0 ∧
    AuthPlus Y alg lo hi pol sh eexp e)
/-- The early-leaf variant of the detached form. -/
def Early (x : Stmt D X) : Prop :=
  (∃ alg lo hi a1 a2 pol salt a, C12 Y x lo hi pol ∧ C3 Y alg a1 a2 pol x.eexp x.e ∧
    Op Y (.auEarly alg lo hi a1 a2 pol) a ∧ Op Y (.rk salt a) x.rk) ∧
  (∃ alg lo hi a1 a2 pol salt a, Op Y (.auEarly alg lo hi a1 a2 pol) a ∧ Op Y (.rk salt a) x.rk ∧
    Auth Y alg lo hi a1 a2 pol x.sh x.eexp)
/-- The early-leaf variant of the wrapped form. -/
def WrappedEarly (x : Stmt D X) : Prop := ∃ d X0, Op Y (.st x) d ∧
  (∃ x' alg lo hi a1 a2 pol salt a d' rk, C12 Y x' lo hi pol ∧ C3 Y alg a1 a2 pol x'.eexp x'.e ∧ Op Y (.st x') d' ∧
    Op Y (.auEarly alg lo hi a1 a2 pol) a ∧ Op Y (.rk salt a) rk ∧ Op Y (.innerEarly d' rk x'.sh x'.eexp) X0) ∧
  (∃ alg lo hi a1 a2 pol salt a rk sh eexp, Op Y (.auEarly alg lo hi a1 a2 pol) a ∧ Op Y (.rk salt a) rk ∧
    Op Y (.innerEarly d rk sh eexp) X0 ∧ Auth Y alg lo hi a1 a2 pol sh eexp)
/-- The first statement's conditions on one handle in the digest form. -/
def Opens (alg : Nat) (a m : D) (mu : X) : Prop :=
  ∃ tr salt, Op Y (.ak alg false tr) a ∧ Y.Smu (tr, 0, m, salt) ∧ Y.Hmu (tr, 0, m, salt) = mu
/-- The statement (alg, mu). -/
def SignedDigest (alg : Nat) (mu : X) : Prop :=
  ∃ pk M w, Y.Str pk ∧ Y.Smu (Y.exp alg pk, M) ∧ Y.Hmu (Y.exp alg pk, M) = mu ∧ Y.R0 alg pk mu w ∧ Y.T M (Y.dec0 alg pk mu w)
def Digest (x : Stmt D X) : Prop := Y.digestForm x.alg ∧
  (∃ lo hi a1 a2 pol m, C12 Y x lo hi pol ∧ C3 Y x.alg a1 a2 pol x.eexp x.e ∧ Op Y (.msg x.sh lo hi) m ∧
    Opens Y x.alg a1 m x.mu1 ∧ Opens Y x.alg a2 m x.mu2) ∧
  SignedDigest Y x.alg x.mu1 ∧ SignedDigest Y x.alg x.mu2
def Evidence (x : Stmt D X) : Prop :=
  Inline Y x ∨ Digest Y x ∨ Detached Y x ∨ Wrapped Y x ∨ Early Y x ∨ WrappedEarly Y x

/-! ### Devices and their log -/
structure Log where
  honest : Key X → Prop
  Signed : Key X → Msg D X → Prop
  App : Key X → Tx D X → Nat → Nat → (Nat → Eff D X) → Prop
  Cert : Key X → D → D → Nat → Prop
  held : ∀ k, honest k → Y.S (.ak k.alg k.chain (Y.exp k.alg k.pk)) ∧ Y.Str k.pk
  /-- (KF), for honest keys -/
  kf : ∀ k m w, honest k → Y.R k.alg (Y.exp k.alg k.pk) m w → Y.Ver k.alg k.pk m (Y.dec k.alg (Y.exp k.alg k.pk) m w)
  kf0 : ∀ k m w, honest k → Y.digestForm k.alg → Y.R0 k.alg k.pk (Y.Hmu (Y.exp k.alg k.pk, m)) w →
    Y.Ver k.alg k.pk m (Y.dec0 k.alg k.pk (Y.Hmu (Y.exp k.alg k.pk, m)) w)
  /-- only Approve signs use 0, after opening the effect commitments of its range -/
  approve : ∀ k d salt, honest k → Signed k (0, d, salt) → ∃ tx lo hi op s, App k tx lo hi op ∧ Op Y (.sh tx) s ∧
    Op Y (.msg s lo hi) d ∧ ∀ j, lo ≤ j → j ≤ hi → ∃ u, tx.us[j]? = some u ∧ Op Y (.eff (op j)) u
  /-- only Certify signs use 1 -/
  certify : ∀ k d salt, honest k → Signed k (1, d, salt) → ∃ sub pol untl, Cert k sub pol untl ∧ Op Y (.cert sub pol untl) d
variable {Y}
def Forgery (L : Log Y) : Prop := ∃ k m s, L.honest k ∧ Y.T m s ∧ Y.Ver k.alg k.pk m s ∧ ¬ L.Signed k m

variable (Y)
/-- The tree over eight leaf preimages. -/
def val (pre : Nat → In D X) : Nat → Nat → D
  | 0, i => Y.H (pre i)
  | l + 1, i => Y.H (.node l (val pre l (2 * i)) (val pre l (2 * i + 1)))
def Enrolled (pre : Nat → In D X) : Prop :=
  (∀ j, j < 8 → Y.S (pre j)) ∧
  ∀ l i, (i + 1) * 2 ^ (l + 1) ≤ 8 → Y.S (.node l (val Y pre l (2 * i)) (val Y pre l (2 * i + 1)))
inductive Target (D X : Type)
  | note (nu phi : X) (l : Nat)
  | eff (o : Eff D X)
def Target.Valid (x : Stmt D X) (pol : D) : Target D X → Prop
  | .note nu phi l => ∃ lam idl, Op Y (.note pol nu) lam ∧ Op Y (.id lam phi) idl ∧ x.ids[l]? = some idl
  | .eff o => Op Y (.eff o) x.u ∧ o.pol = pol
def Target.Agrees (pol : D) (o' : Eff D X) : Target D X → Prop
  | .note nu _ l => o'.pins[l]? = some (Y.H (.note pol nu))
  | .eff o => o' = o
variable {Y}
def Live (pre : Nat → In D X) (x : Stmt D X) (a1 a2 : D) : Prop :=
  ∃ j alg frm untl, j < 8 ∧ pre j = .leaf alg frm untl a1 a2 ∧ frm ≤ x.e ∧ x.eexp < untl
def InLeaf (L : Log Y) (k : Key X) (a1 a2 : D) : Prop := L.honest k ∧ (handle Y k = a1 ∨ handle Y k = a2)
def HonestEnrollment (L : Log Y) (pre : Nat → In D X) (x : Stmt D X) : Prop :=
  (∀ a1 a2, Live pre x a1 a2 → ∃ k, InLeaf L k a1 a2) ∧
  ∀ k sub untl, L.honest k → L.Cert k sub (val Y pre 3 0) untl → x.eexp < untl → ∃ k', L.honest k' ∧ handle Y k' = sub
def Matches (L : Log Y) (tx : Tx D X) (i : Nat) (pol : D) (t : Target D X) (k : Key X) : Prop :=
  k.chain = false ∧ ∃ lo hi op, L.App k tx lo hi op ∧ lo ≤ i ∧ i ≤ hi ∧ (op i).pol = pol ∧ t.Agrees Y pol (op i)
def Consents (L : Log Y) (tx : Tx D X) (x : Stmt D X) (pol : D) (t : Target D X) (k : Key X) : Prop :=
  Matches L tx x.i pol t k ∨ (k.chain = true ∧ ∃ sub untl k', L.Cert k sub pol untl ∧ x.eexp < untl ∧
    L.honest k' ∧ handle Y k' = sub ∧ Matches L tx x.i pol t k')
def Approved (L : Log Y) (pre : Nat → In D X) (tx : Tx D X) (x : Stmt D X) (t : Target D X) : Prop :=
  ∃ a1 a2, Live pre x a1 a2 ∧ (∃ k, InLeaf L k a1 a2) ∧ ∀ k, InLeaf L k a1 a2 → Consents L tx x (val Y pre 3 0) t k
/-- x has the i, u_i and sh of tx. -/
def OfTx (Y : Sys D X) (tx : Tx D X) (x : Stmt D X) : Prop :=
  tx.us[x.i]? = some x.u ∧ Op Y (.sh tx) x.sh ∧ x.eexp = tx.eexp

/-! ### The proof -/
theorem same (N : NoCollision Y) {a b d} (h : Op Y a d) (h' : Op Y b d) : a = b :=
  N.1 a b h.1 h'.1 (h.2.trans h'.2.symm)

/-- Lemma 2. -/
theorem row (N : NoCollision Y) (L : Log Y) {k alg chain m} (hk : L.honest k) (h : Row Y alg (handle Y k) chain m) :
    alg = k.alg ∧ chain = k.chain ∧ ∃ s, Y.T m s ∧ Y.Ver k.alg k.pk m s := by
  obtain ⟨xk, w, o, r, t⟩ := h
  have e := same N o ⟨(L.held k hk).1, rfl⟩
  injection e with e1 e2 e3
  subst e1 e2 e3
  exact ⟨rfl, rfl, _, t, L.kf k m w hk r⟩

/-- Step 1. -/
theorem rk_eq (N : NoCollision Y) {alg lo hi pol alg' lo' hi' pol' rk} (h : RK Y alg lo hi pol rk)
    (h' : RK Y alg' lo' hi' pol' rk) : lo = lo' ∧ hi = hi' ∧ pol = pol' := by
  obtain ⟨_, a, o, p⟩ := h
  obtain ⟨_, a', o', p'⟩ := h'
  have e := same N p p'
  injection e with _ e
  subst e
  have e := same N o o'
  injection e with _ e1 e2 e3
  exact ⟨e1, e2, e3⟩
theorem to_inline (N : NoCollision Y) {x} (h : Detached Y x ∨ Wrapped Y x ∨ Early Y x ∨ WrappedEarly Y x) :
    Inline Y x := by
  rcases h with ⟨⟨_, lo, hi, pol, c, r⟩, alg, _, _, _, r', a⟩ |
    ⟨d, X0, s, ⟨x', _, lo, hi, pol, d', rk, c, s', r, o⟩, alg, _, _, _, rk', sh, ee, e, r', o', a⟩ |
    ⟨⟨alg, lo, hi, a1, a2, pol, _, u, c, c3, o, p⟩, _, _, _, _, _, _, _, u', o', p', a⟩ |
    ⟨d, X0, s, ⟨x', alg, lo, hi, a1, a2, pol, _, u, d', rk, c, c3, s', o, p, n⟩, _, _, _, _, _, _, _, u', rk', sh, ee, o', p', n', a⟩
  · obtain ⟨rfl, rfl, rfl⟩ := rk_eq N r r'
    exact ⟨alg, lo, hi, pol, c, a⟩
  · have e := same N o o'
    injection e with e1 e2 e3 e4 e5
    subst e1 e2 e3 e4 e5
    have e := same N s s'
    injection e with e
    subst e
    obtain ⟨rfl, rfl, rfl⟩ := rk_eq N r r'
    exact ⟨alg, lo, hi, pol, c, a⟩
  · have e := same N p p'
    injection e with _ e
    subst e
    have e := same N o o'
    injection e with e1 e2 e3 e4 e5 e6
    subst e1 e2 e3 e4 e5 e6
    exact ⟨alg, lo, hi, pol, c, a1, a2, c3, a⟩
  · have e := same N n n'
    injection e with e1 e2 e3 e4
    subst e1 e2 e3 e4
    have e := same N s s'
    injection e with e
    subst e
    have e := same N p p'
    injection e with _ e
    subst e
    have e := same N o o'
    injection e with e1 e2 e3 e4 e5 e6
    subst e1 e2 e3 e4 e5 e6
    exact ⟨alg, lo, hi, pol, c, a1, a2, c3, a⟩

/-- Step 2: the witness's opening has the victim's policy and agrees with the target. -/
theorem policy (N : NoCollision Y) {x lo hi pol pol0} {t : Target D X} (c : C12 Y x lo hi pol) (v : t.Valid Y x pol0) :
    pol = pol0 ∧ lo ≤ x.i ∧ x.i ≤ hi ∧ ∃ o, Op Y (.eff o) x.u ∧ o.pol = pol0 ∧ t.Agrees Y pol0 o := by
  obtain ⟨o, oo, _, _, hp, h1, h2, sl⟩ := c
  cases t with
  | note nu phi l =>
    obtain ⟨lam, idl, n, i, g⟩ := v
    rcases sl l idl g with ⟨nu', phi', lam', n', pin, i'⟩ | ⟨z, d⟩
    · have e := same N i i'
      injection e with e _
      subst e
      have e := same N n n'
      injection e with e _
      subst e
      exact ⟨rfl, h1, h2, o, oo, hp, by simp only [Target.Agrees]; rw [pin, n.2]⟩
    · cases same N i d
  | eff o' =>
    have e := same N oo v.1
    injection e with e
    subst e
    exact ⟨hp.symm.trans v.2, h1, h2, o, oo, v.2, rfl⟩

/-- Step 3. -/
theorem path_leaf (N : NoCollision Y) {pre} (E : Enrolled Y pre) {x l r} (p : Path Y x l r) :
    ∀ i, (i + 1) * 2 ^ l ≤ 8 → r = val Y pre l i → ∃ j, j < 8 ∧ x = Y.H (pre j) := by
  induction p with
  | here => intro i h e; exact ⟨i, by omega, e⟩
  | left _ o ih =>
    intro i h e
    have q := same N o ⟨E.2 _ i h, e.symm⟩
    injection q with _ q _
    exact ih (2 * i) (by rw [Nat.pow_succ] at h; rw [Nat.add_mul] at *; rw [Nat.mul_assoc, Nat.mul_comm 2]; rw [← Nat.mul_assoc] at h; omega) q
  | right _ o ih =>
    intro i h e
    have q := same N o ⟨E.2 _ i h, e.symm⟩
    injection q with _ _ q
    exact ih (2 * i + 1) (by rw [Nat.pow_succ] at h; rw [Nat.add_mul, Nat.add_mul] at *; rw [Nat.mul_assoc, Nat.mul_comm 2]; rw [← Nat.mul_assoc] at h; omega) q
theorem live (N : NoCollision Y) {pre} (E : Enrolled Y pre) {x : Stmt D X} {alg a1 a2}
    (c : C3 Y alg a1 a2 (val Y pre 3 0) x.eexp x.e) : Live pre x a1 a2 := by
  obtain ⟨frm, untl, y, o, p, h1, h2⟩ := c
  obtain ⟨j, hj, e⟩ := path_leaf N E p 0 (by decide) rfl
  exact ⟨j, alg, frm, untl, hj, (same N o ⟨E.1 j hj, e.symm⟩).symm, h1, h2⟩

/-- Step 4. -/
theorem consent (N : NoCollision Y) (L : Log Y) (nf : ¬ Forgery L) {tx x lo hi m salt k s pol o} {t : Target D X}
    (hx : OfTx Y tx x) (hm : Op Y (.msg x.sh lo hi) m) (h1 : lo ≤ x.i) (h2 : x.i ≤ hi)
    (ho : Op Y (.eff o) x.u) (hp : o.pol = pol) (ha : t.Agrees Y pol o)
    (hk : L.honest k) (hc : k.chain = false) (ht : Y.T (0, m, salt) s) (hv : Y.Ver k.alg k.pk (0, m, salt) s) :
    Matches L tx x.i pol t k := by
  have sg : L.Signed k (0, m, salt) := Classical.byContradiction fun n => nf ⟨k, _, s, hk, ht, hv, n⟩
  obtain ⟨tx', lo', hi', op, s', app, os, om, ou⟩ := L.approve k m salt hk sg
  have e := same N hm om
  injection e with e1 e2 e3
  subst e1 e2 e3
  have e := same N hx.2.1 os
  injection e with e
  subst e
  obtain ⟨u, g, oe⟩ := ou x.i h1 h2
  rw [hx.1] at g
  injection g with g
  subst g
  have e := same N oe ho
  injection e with e
  exact ⟨hc, lo, hi, op, app, h1, h2, e ▸ hp, e ▸ ha⟩

theorem digest_sig (N : NoCollision Y) (L : Log Y) {alg m mu k} (df : Y.digestForm alg) (hk : L.honest k)
    (o : Opens Y alg (handle Y k) m mu) (s : SignedDigest Y alg mu) :
    k.chain = false ∧ ∃ salt s, Y.T (0, m, salt) s ∧ Y.Ver k.alg k.pk (0, m, salt) s := by
  obtain ⟨tr, salt, a, m1, m2⟩ := o
  obtain ⟨pk, M, w, t1, m3, m4, r, t⟩ := s
  have e := same N a ⟨(L.held k hk).1, rfl⟩
  injection e with e1 e2 e3
  subst e1 e3
  have e := N.2.1 _ _ m1 m3 (m2.trans m4.symm)
  have e' := N.2.2 _ _ _ df (L.held k hk).2 t1 (congrArg Prod.fst e)
  obtain rfl : (0, m, salt) = M := congrArg Prod.snd e
  subst e' m2
  exact ⟨e2.symm, salt, _, t, L.kf0 k _ w hk df r⟩

/-- Theorem 1, for all forms: with no collision among the inputs held and no forgery among the decoded
pairs, valid witnesses for a part of an honest enrollment imply that the part is approved. -/
theorem theft (N : NoCollision Y) (L : Log Y) (nf : ¬ Forgery L) {pre tx x} {t : Target D X}
    (E : Enrolled Y pre) (hon : HonestEnrollment L pre x) (hx : OfTx Y tx x)
    (v : t.Valid Y x (val Y pre 3 0)) (ev : Evidence Y x) : Approved L pre tx x t := by
  have ev' : Inline Y x ∨ Digest Y x := ev.elim .inl fun h => h.elim .inr fun h => .inl (to_inline N h)
  rcases ev' with ⟨alg, lo, hi, pol, c, a1, a2, c3, m, hm, modes⟩ | ⟨df, ⟨lo, hi, a1, a2, pol, m, c, c3, hm, o1, o2⟩, s1, s2⟩
  · obtain ⟨rfl, h1, h2, o, ho, hp, ha⟩ := policy N c v
    have lv := live N E c3
    have direct : ∀ k, L.honest k → Row Y alg (handle Y k) false (0, m, none) → Matches L tx x.i _ t k := fun k hk r =>
      have ⟨_, e, _, ht, hv⟩ := row N L hk r
      consent N L nf hx hm h1 h2 ho hp ha hk e.symm ht hv
    refine ⟨a1, a2, lv, hon.1 _ _ lv, fun k ⟨hk, hin⟩ => ?_⟩
    rcases modes with ⟨r1, r2⟩ | ⟨e, r⟩ | ⟨e, sub, untl, cd, oc, lt, r1, r2⟩
    · rcases hin with rfl | rfl
      · exact .inl (direct k hk r1)
      · exact .inl (direct k hk r2)
    · have : handle Y k = a1 := hin.elim id (·.trans e.symm)
      exact .inl (direct k hk (this ▸ r))
    · have : handle Y k = a1 := hin.elim id (·.trans e.symm)
      obtain ⟨_, ch, s, ht, hv⟩ := row N L hk (this ▸ r1)
      have sg : L.Signed k (1, cd, none) := Classical.byContradiction fun n => nf ⟨k, _, s, hk, ht, hv, n⟩
      obtain ⟨sub', pol', untl', ce, oc'⟩ := L.certify k cd none hk sg
      have q := same N oc oc'
      injection q with q1 q2 q3
      subst q1 q2 q3
      obtain ⟨k', hk', e'⟩ := hon.2 k sub untl hk ce lt
      exact .inr ⟨ch.symm, sub, untl, k', ce, lt, hk', e', direct k' hk' (e' ▸ r2)⟩
  · obtain ⟨rfl, h1, h2, o, ho, hp, ha⟩ := policy N c v
    have lv := live N E c3
    refine ⟨a1, a2, lv, hon.1 _ _ lv, fun k ⟨hk, hin⟩ => .inl ?_⟩
    obtain ⟨hc, salt, s, ht, hv⟩ : k.chain = false ∧ ∃ salt s, Y.T (0, m, salt) s ∧ Y.Ver k.alg k.pk (0, m, salt) s := by
      rcases hin with rfl | rfl
      · exact digest_sig N L df hk o1 s1
      · exact digest_sig N L df hk o2 s2
    exact consent N L nf hx hm h1 h2 ho hp ha hk hc ht hv
end HiddenSigRelation
#print axioms HiddenSigRelation.row
#print axioms HiddenSigRelation.theft
