import SymbolicModel
/-! Non-derivability and derivability per revealed key level. Maximal-knowledge frames. -/
namespace WalletSymbolic
open Tm
set_option linter.unusedSectionVars false
inductive Lvl | seed | fvk | hk | ivk | ovk | dtk | prv | chg
  deriving DecidableEq
/-- R: revealed levels; S: withheld values of soft hashes; SN: secret names -/
structure Pol where
  w : PadLeak
  R : Nat → Lvl → Prop
  S : Tag → Tm → Prop
  SN : Nat → Prop
def soft : Tag → Bool
  | .dv | .bl | .pk | .rcm | .pad | .own | .blo | .mu | .note | .out | .nf | .vv | .hsalt | .drho | .drcm | .dbl | .fs | .salt | .mem => true
  | _ => false
def free : Tag → Bool
  | .ak | .uw | .vsd | .l15 | .fill | .kr | .pol | .sg | .au | .ad | .adm | .cm | .leaf | .non | .flc | .flo | .lk => true
  | _ => false
def prvOf (A : Acct) : Tm := A.nk ⊗ A.ros ⊗ A.uw ⊗ A.l15 ⊗ A.fill
def key (a : Nat) : Lvl → Tm
  | .seed => seed a
  | .fvk => (acct a).Z
  | .hk => hkOf a
  | .ivk => (acct a).ow ⊗ (acct a).iv
  | .ovk => (acct a).ovk
  | .dtk => dtOf (acct a).iv (acct a).ow
  | .prv => prvOf (acct a)
  | .chg => (acct a).chg ⊗ (acct a).ow
namespace Pol
variable (P : Pol)
def HT : Tag → Tm → Prop
  | .sk, _ | .vs, _ | .nk0, _ | .dk, _ | .sd, _ => True
  | .vb, x => ¬ ∃ a, x = seed a ∧ P.R a .fvk
  | .hk, x => ¬ ∃ a, x = seed a ∧ P.R a .hk
  | .nk, x => ¬ ∃ a, h .nk x = (acct a).nk ∧ P.R a .prv
  | .ow, x => ¬ ∃ a, h .ow x = (acct a).ow ∧ (P.R a .ivk ∨ P.R a .chg)
  | .iv, x => ¬ ∃ a, x = (acct a).vs ∧ P.R a .ivk
  | .chg, x => ¬ ∃ a, x = (acct a).vs ∧ P.R a .chg
  | .ovk, x => ¬ ∃ a, x = (acct a).vs ∧ P.R a .ovk
  | .dt, x => ¬ ∃ a, x = (acct a).iv ⊗ (acct a).ow ∧ P.R a .dtk
  | t, x => soft t = true ∧ P.S t x
def H : Tm → Prop
  | nm n => P.SN n
  | seed a => ¬ P.R a .seed
  | h t x => P.HT t x
  | _ => False
abbrev bad (t : Tm) : Prop := Bad P.w P.H t
/-- a diversifier the attacker is given -/
def OpenD (d : Tm) : Prop := (∃ n, d = num n) ∨ (∃ n, d = nm n ∧ ¬ P.SN n) ∨ (∃ x, d = h .dv x ∧ ¬ P.S .dv x)
/-- what the attacker is given outright -/
inductive Giv [Sc] : Tm → Prop
  | key {a l} : P.R a l → Giv (key a l)
  | nm {n} : ¬ P.SN n → Giv (nm n)
  | free {t} x : free t = true → Giv (h t x)
  | soft {t x} : soft t = true → ¬ P.S t x → Giv (h t x)
  | ek a {d} : P.OpenD d → Giv (ekOf (dtOf (acct a).iv (acct a).ow) d)
  | ekn a n : Giv (ek (sdOf (dtOf (acct a).iv (acct a).ow)) (num n))   -- every scope key of MK
def gSeed a := P.R a .seed
def gZ a := P.R a .fvk ∨ P.gSeed a
def gHk a := P.R a .hk ∨ P.gSeed a
def gNk a := P.R a .prv ∨ P.gZ a
def gOw a := P.R a .ivk ∨ P.R a .chg ∨ P.gNk a
def gIv a := P.R a .ivk ∨ P.gZ a
def gChg a := P.R a .chg ∨ P.gZ a
def gOvk a := P.R a .ovk ∨ P.gZ a
def gDt a := P.R a .dtk ∨ P.gIv a
end Pol

@[simp] theorem vs_inj {a b} : (acct a).vs = (acct b).vs ↔ a = b := by simp [acct, Acct.vs, Acct.Z, skOf]
@[simp] theorem iv_inj {a b} : (acct a).iv = (acct b).iv ↔ a = b := by simp [Acct.iv]
@[simp] theorem aovk_inj {a b} : (acct a).ovk = (acct b).ovk ↔ a = b := by simp [Acct.ovk]
@[simp] theorem chg_inj {a b} : (acct a).chg = (acct b).chg ↔ a = b := by simp [Acct.chg]
@[simp] theorem nk_inj {a b} : (acct a).nk = (acct b).nk ↔ a = b :=
  ⟨fun e => by simp [Acct.nk] at e; exact e.1, fun e => e ▸ rfl⟩
@[simp] theorem aow_inj {a b} : (acct a).ow = (acct b).ow ↔ a = b :=
  ⟨fun e => by simp [Acct.ow] at e; exact e.1, fun e => e ▸ rfl⟩

namespace Pol
variable {P : Pol}
theorem H_free {t x} (f : free t = true) : ¬ P.H (h t x) := by
  cases t <;> simp [free] at f <;> simp [H, HT, soft]
theorem H_soft {t x} (f : soft t = true) : P.H (h t x) ↔ P.S t x := by
  cases t <;> simp [soft] at f <;> simp [H, HT, soft]
theorem good_free {t x} (f : free t = true) : ¬ P.bad (h t x) := fun b => H_free f b.2
theorem bad_soft {t x} (f : soft t = true) : P.bad (h t x) ↔ (P.bad x ∧ P.S t x) := by
  simp only [bad, bad_h, H_soft f]
theorem b_seed {a} : P.bad (seed a) ↔ ¬ P.gSeed a := Iff.rfl
theorem b_sk {a} : P.bad (skOf a) ↔ ¬ P.gSeed a := by simp [skOf, H, HT, gSeed]
theorem b_hk {a} : P.bad (hkOf a) ↔ ¬ P.gHk a := by simp [hkOf, H, HT, gSeed, gHk]; exact and_comm
theorem b_Z {a} : P.bad (acct a).Z ↔ ¬ P.gZ a := by simp [acct, Acct.Z, H, HT, gSeed, gZ, soft]; exact and_comm
theorem b_vs {a} : P.bad (acct a).vs ↔ ¬ P.gZ a := by rw [← b_Z]; simp [Acct.vs, H, HT]
theorem b_iv {a} : P.bad (acct a).iv ↔ ¬ P.gIv a := by
  have := @b_vs P a; simp [Acct.iv, H, HT, gIv, this]; exact and_comm
theorem b_chg {a} : P.bad (acct a).chg ↔ ¬ P.gChg a := by
  have := @b_vs P a; simp [Acct.chg, H, HT, gChg, this]; exact and_comm
theorem b_ovk {a} : P.bad (acct a).ovk ↔ ¬ P.gOvk a := by
  have := @b_vs P a; simp [Acct.ovk, H, HT, gOvk, this]; exact and_comm
theorem g_pol {A : Acct} : ¬ P.bad A.pol := good_free rfl
theorem b_nk {a} : P.bad (acct a).nk ↔ ¬ P.gNk a := by
  have h1 := @b_vs P a; have h2 := @g_pol P (acct a)
  have e : P.bad (acct a).nk ↔ (((P.bad (acct a).vs ∧ True) ∨ P.bad (acct a).pol) ∧
    ¬ ∃ b, (acct a).nk = (acct b).nk ∧ P.R b .prv) := Iff.rfl
  rw [e]; simp [h1, h2, gNk]; exact and_comm
theorem b_ow {a} : P.bad (acct a).ow ↔ ¬ P.gOw a := by
  have h1 := @b_nk P a; have h2 := @g_pol P (acct a)
  have e : P.bad (acct a).ow ↔ ((P.bad (acct a).nk ∨ P.bad (acct a).pol) ∧
    ¬ ∃ b, (acct a).ow = (acct b).ow ∧ (P.R b .ivk ∨ P.R b .chg)) := Iff.rfl
  rw [e]; simp [h1, h2, gOw]; grind
theorem b_dk {a} : P.bad (dkOf (acct a).iv (acct a).ow) ↔ ¬ P.gIv a := by
  have := @b_iv P a; have h2 := @b_ow P a; simp [dkOf, H, HT, this, h2]; grind [gOw, gIv, gNk]
theorem b_dt {a} : P.bad (dtOf (acct a).iv (acct a).ow) ↔ ¬ P.gDt a := by
  have := @b_iv P a; have h2 := @b_ow P a; simp [dtOf, H, HT, gDt, this, h2]; grind [gOw, gIv, gNk]
theorem b_sd {a} : P.bad (sdOf (dtOf (acct a).iv (acct a).ow)) ↔ ¬ P.gDt a := by
  have := @b_dt P a; simp [sdOf, H, HT, this]
theorem g_open {d} (o : P.OpenD d) : ¬ P.bad d := by
  rcases o with ⟨n, rfl⟩ | ⟨n, rfl, x⟩ | ⟨y, rfl, x⟩
  · simp
  · exact x
  · exact fun b => x ((bad_soft rfl).1 b).2
variable [Sc]
theorem giv_good {t} (g : P.Giv t) : ¬ P.bad t := by
  cases g with
  | nm x => exact x
  | free x f => exact good_free f
  | soft f x => exact fun b => x ((bad_soft f).1 b).2
  | ek a o => exact id
  | ekn a n => exact id
  | @key a l r =>
    cases l
    · exact fun b => b r
    · exact fun b => b_Z.1 b (.inl r)
    · exact fun b => b_hk.1 b (.inl r)
    · rintro (b | b); exact b_ow.1 b (.inl r); exact b_iv.1 b (.inl r)
    · exact fun b => b_ovk.1 b (.inl r)
    · exact fun b => b_dt.1 b (.inl r)
    · rintro (b | b | b | b | b)
      exact b_nk.1 b (.inl r); exact good_free (t := .ak) rfl b; exact good_free (t := .uw) rfl b; exact good_free (t := .l15) rfl b; exact good_free (t := .fill) rfl b
    · rintro (b | b); exact b_chg.1 b (.inl r); exact b_ow.1 b (.inr (.inl r))
/-- attacker knowledge: the givens and a frame F -/
abbrev Kn (P : Pol) (F : Tm → Prop) (t : Tm) : Prop := D P.w (fun s => P.Giv s ∨ F s) t
theorem sound {F} (hF : ∀ t, F t → ¬ P.bad t) {t} (b : P.bad t) : ¬ P.Kn F t :=
  fun d => closed (fun s k => k.elim giv_good (hF s)) d b
end Pol

/-! ## The chain downwards (any knowledge K) -/
section down
variable {w : PadLeak} {K : Tm → Prop} {A : Acct}
theorem seed_Z {a} (s : D w K (seed a)) : D w K (acct a).Z := .pair (.h _ (.h _ s)) (.pair (.h _ s) (.h _ s))
theorem Z_prv (z : D w K A.Z) : D w K (prvOf A) :=
  have vs : D w K A.vs := .h _ z
  have tr : D w K (A.ros ⊗ A.uw ⊗ A.l15 ⊗ A.fill) := .pair z.fst (.pair z.snd.fst (.pair (.h _ (.h _ vs)) (.h _ vs)))
  .pair (.h _ (.pair (.h _ vs) (.h _ (.h _ tr)))) tr
theorem prv_ow (p : D w K (prvOf A)) : D w K A.ow := .h _ (.pair p.fst (.h _ (.h _ p.snd)))
theorem Z_iv (z : D w K A.Z) : D w K A.iv := .h _ (.h _ z)
theorem Z_chg (z : D w K A.Z) : D w K A.chg := .h _ (.h _ z)
theorem Z_ovk (z : D w K A.Z) : D w K A.ovk := .h _ (.h _ z)
/-- ivk issues the address of any d -/
theorem ivk_addr [Sc] {ow iv d} (o : D w K ow) (i : D w K iv) (x : D w K d) :
    D w K (blOf iv ow d) ∧ D w K ((mkAddr ow iv d).pk ⊗ (mkAddr ow iv d).body) :=
  have i := D.pair i o
  have bl : D w K (blOf iv ow d) := .h _ (.pair (.h _ (.pair (.h _ i) x)) o)
  have sg : D w K (sgOf (dtOf iv ow) d) := .h _ (.pair (.h _ i) x)
  have rr : D w K (Sc.rr (dtOf iv ow) d) := by
    rcases Sc.ok (dtOf iv ow) d with e | ⟨n, e⟩ <;> rw [e]
    · exact .pair x sg
    · exact .num n
  ⟨bl, .pair (.h _ (.pair o bl)) (.pair x (.pair sg (.ek (.h _ (.h _ i)) rr)))⟩
end down
variable [Sc]

/-- Exact key table, for every reveal map R, whether or not masks yield their pads, every S, SN (S = SN = empty: the attacker holds every address,
bl, pk, mu, note key, rcm, pad, nf, r, value) and every good frame. -/
theorem keys_exact (P : Pol) {F} (hF : ∀ t, F t → ¬ P.bad t) (a : Nat) :
    (P.Kn F (seed a) ↔ P.gSeed a) ∧ (P.Kn F (skOf a) ↔ P.gSeed a) ∧ (P.Kn F (hkOf a) ↔ P.gHk a) ∧
    (P.Kn F (acct a).Z ↔ P.gZ a) ∧ (P.Kn F (acct a).vs ↔ P.gZ a) ∧ (P.Kn F (acct a).nk ↔ P.gNk a) ∧
    (P.Kn F (acct a).ow ↔ P.gOw a) ∧ (P.Kn F (acct a).iv ↔ P.gIv a) ∧ (P.Kn F (dkOf (acct a).iv (acct a).ow) ↔ P.gIv a) ∧
    (P.Kn F (acct a).chg ↔ P.gChg a) ∧ (P.Kn F (acct a).ovk ↔ P.gOvk a) ∧
    (P.Kn F (dtOf (acct a).iv (acct a).ow) ↔ P.gDt a) ∧ (P.Kn F (sdOf (dtOf (acct a).iv (acct a).ow)) ↔ P.gDt a) := by
  have up : ∀ {t} {g : Prop}, (P.bad t ↔ ¬ g) → P.Kn F t → g :=
    fun e d => Classical.byContradiction fun n => Pol.sound hF (e.2 n) d
  have k : ∀ l, P.R a l → P.Kn F (key a l) := fun l r => .ax (.inl (.key r))
  have s : P.gSeed a → P.Kn F (seed a) := k .seed
  have z : P.gZ a → P.Kn F (acct a).Z := fun g => g.elim (k .fvk) fun g => seed_Z (s g)
  have pk : P.gNk a → P.Kn F (prvOf (acct a)) := fun g => g.elim (k .prv) fun g => Z_prv (z g)
  have iv : P.gIv a → P.Kn F (acct a).iv := fun g => g.elim (fun r => (k .ivk r).snd) fun g => Z_iv (z g)
  have io : P.gIv a → P.Kn F ((acct a).iv ⊗ (acct a).ow) :=
    fun g => .pair (iv g) (g.elim (fun r => (k .ivk r).fst) fun g => prv_ow (Z_prv (z g)))
  have dt : P.gDt a → P.Kn F (dtOf (acct a).iv (acct a).ow) := fun g => g.elim (k .dtk) fun g => .h _ (io g)
  refine ⟨⟨up Pol.b_seed, s⟩, ⟨up Pol.b_sk, fun g => .h _ (s g)⟩, ⟨up Pol.b_hk, fun g => g.elim (k .hk) fun g => .h _ (s g)⟩,
    ⟨up Pol.b_Z, z⟩, ⟨up Pol.b_vs, fun g => .h _ (z g)⟩, ⟨up Pol.b_nk, fun g => (pk g).fst⟩,
    ⟨up Pol.b_ow, fun g => g.elim (fun r => (k .ivk r).fst) fun g => g.elim (fun r => (k .chg r).snd) fun g => prv_ow (pk g)⟩,
    ⟨up Pol.b_iv, iv⟩, ⟨up Pol.b_dk, fun g => .h _ (io g)⟩,
    ⟨up Pol.b_chg, fun g => g.elim (fun r => (k .chg r).fst) fun g => Z_chg (z g)⟩,
    ⟨up Pol.b_ovk, fun g => g.elim (k .ovk) fun g => Z_ovk (z g)⟩, ⟨up Pol.b_dt, dt⟩,
    ⟨up Pol.b_sd, fun g => .h _ (dt g)⟩⟩

/-! ## Target outputs -/
structure Pay where
  a : Nat  -- sender (ovk)
  b : Nat  -- payee
  d : Tm
  ad : Tm
  rho : Tm
  fs : Tm
  v : Tm
  tx : Tm
namespace Pay
variable (o : Pay)
def A : Addr := (acct o.b).addr o.d
def mu := muOf (acct o.a).ovk o.ad o.A.adr o.fs
def k := kPay (acct o.a).ovk o.A o.ad o.fs
def rcm := rcmOf o.k o.A.pk o.v o.rho
def cm := cmOf o.k o.A.pk o.v o.rho
def op := opad (acct o.a).ovk o.ad o.cm o.fs
def hdr := hdrOf o.k o.A.pk o.v o.rho
def c := encOf o.A o.mu o.ad
def out := msk o.A.adr o.op
def mem := memOf o.k o.ad o.cm o.tx
end Pay
structure OwnO where
  a : Nat
  ad : Tm
  rho : Tm
  v : Tm
  tx : Tm
namespace OwnO
variable (o : OwnO)
def k := kOwn (acct o.a).chg o.ad
def pk := pkOwn (acct o.a).chg (acct o.a).ow o.ad
def rcm := rcmOf o.k o.pk o.v o.rho
def cm := cmOf o.k o.pk o.v o.rho
def hdr := hdrOf o.k o.pk o.v o.rho
def mem := memOf o.k o.ad o.cm o.tx
end OwnO
/-- A scenario: hidden payments Hp and own outputs Ho (their fields are released), addresses Un whose pk and bl are withheld,
addresses Ub whose bl is withheld, hidden Build coins Hr, unshown nullifiers Hn, withheld derived diversifiers Hd,
X = witness terms (rcm, own bl, own pk, dummy openings) handed to a delegated prover. Everything else is given. -/
structure Scn where
  w : PadLeak
  R : Nat → Lvl → Prop
  SN : Nat → Prop
  Hp : Pay → Prop
  Ho : OwnO → Prop
  Un : Nat → Tm → Prop
  Ub : Nat → Tm → Prop
  Hr : Tm → Prop
  Hn : Tm → Prop
  Hd : Tm → Prop
  X : Tm → Prop
namespace Scn
variable (W : Scn)
def P0 : Pol := ⟨W.w, W.R, fun _ _ => False, W.SN⟩
def sec (v : Tm) : Prop := ∃ n, v = nm n ∧ W.SN n
def S : Tag → Tm → Prop
  | .mu, x => ∃ o, W.Hp o ∧ ¬ W.P0.gDt o.b ∧ h .mu x = o.mu
  | .note, x => ∃ o, W.Hp o ∧ h .note x = o.k
  | .own, x => ∃ o, W.Ho o ∧ h .own x = o.k
  | .rcm, x => ¬ W.X (h .rcm x) ∧ ((∃ o, W.Hp o ∧ h .rcm x = o.rcm) ∨ ∃ o, W.Ho o ∧ h .rcm x = o.rcm)
  | .pad, x => (∃ o, W.Hp o ∧ W.sec o.v ∧ x = o.k ⊗ o.cm) ∨ ∃ o, W.Ho o ∧ W.sec o.v ∧ x = o.k ⊗ o.cm
  | .blo, x => (¬ W.X (h .blo x) ∧ ∃ o, W.Ho o ∧ x = o.k ⊗ (acct o.a).ow) ∨
      ∃ b d, (W.Un b d ∨ W.Ub b d) ∧ h .blo x = blOf (acct b).iv (acct b).ow d
  | .pk, x => (∃ b d, W.Un b d ∧ h .pk x = ((acct b).addr d).pk) ∨ (¬ W.X (h .pk x) ∧ ∃ o, W.Ho o ∧ h .pk x = o.pk)
  | .bl, x => ∃ b d, (W.Un b d ∨ W.Ub b d) ∧ h .bl x = bkOf (acct b).iv (acct b).ow d
  | .out, x => ∃ o, W.Hp o ∧ W.Un o.b o.d ∧ h .out x = o.op
  | .mem, x => (∃ o, W.Hp o ∧ x = o.k) ∨ ∃ o, W.Ho o ∧ x = o.k
  | .nf, x => W.Hn (h .nf x)
  | .dv, x => W.Hd (h .dv x)
  | .hsalt, x => W.Hr (h .hsalt x)
  | .fs, x => ∃ r y, W.Hr r ∧ x = r ⊗ y
  | .drho, x => ¬ W.X (h .drho x) ∧ ∃ a y, ¬ W.P0.gChg a ∧ x = (acct a).chg ⊗ y
  | .drcm, x => ¬ W.X (h .drcm x) ∧ ∃ a y, ¬ W.P0.gChg a ∧ x = (acct a).chg ⊗ y
  | .dbl, x => ¬ W.X (h .dbl x) ∧ ∃ a y, ¬ W.P0.gChg a ∧ x = (acct a).chg ⊗ y
  | _, _ => False
def P : Pol := ⟨W.w, W.R, W.S, W.SN⟩
def F (t : Tm) : Prop :=
  (∃ o, W.Hp o ∧ (t = o.hdr ∨ t = o.c ∨ t = o.out ∨ t = o.mem)) ∨ ∃ o, W.Ho o ∧ (t = o.hdr ∨ t = o.mem)
abbrev Kn (t : Tm) : Prop := W.P.Kn W.F t
def Val (v : Tm) : Prop := ∃ n, v = nm n ∨ v = num n
def Lab (ad : Tm) : Prop := ∃ x, ad = h .ad x ∨ ad = h .adm x
structure OK : Prop where
  /-- z fresh or the hedge key (hk, or F(vs; hedge) on a device without it) hidden -/
  r : ∀ r, W.Hr r → ∃ z k V, r = hedgedSalt z k V ∧
    (W.sec z ∨ (∃ c, k = hkOf c ∧ ¬ W.P.gHk c) ∨ ∃ c, k = h .hk (acct c).vs ∧ ¬ W.P.gZ c)
  un : ∀ b d, W.Un b d ∨ W.Ub b d → ¬ W.P.gIv b
  own : ∀ o, W.Ho o → ¬ W.P.gChg o.a ∧ Val o.v
  /-- sender side: ovk hidden, or no record -/
  snd : ∀ o, W.Hp o → ¬ W.P.gOvk o.a ∨ ∃ r i, W.Hr r ∧ o.fs = fsOf r i false
  /-- payee side: dt hidden, or pk of the address hidden (then d is conceded) -/
  rcv : ∀ o, W.Hp o → ¬ W.P.gDt o.b ∨ (W.Un o.b o.d ∧ W.P.OpenD o.d)
  val : ∀ o, W.Hp o → Val o.v ∧ Lab o.ad
variable {W}
theorem b_val {v} (x : Val v) : W.P.bad v ↔ W.sec v := by
  rcases x with ⟨n, rfl | rfl⟩ <;> simp [sec, Pol.H, P]
theorem b_r (ok : W.OK) {r} (x : W.Hr r) : W.P.bad r := by
  obtain ⟨z, c, V, rfl, y⟩ := ok.r r x
  refine (Pol.bad_soft rfl).2 ⟨?_, x⟩
  rcases y with ⟨n, rfl, y⟩ | ⟨c, rfl, y⟩ | ⟨c, rfl, y⟩
  · exact .inl y
  · exact .inr (.inl (Pol.b_hk.2 y))
  · exact .inr (.inl ⟨Pol.b_vs.2 y, by simp [Pol.H, Pol.HT, Acct.vs]⟩)
theorem b_fs (ok : W.OK) {r i} (x : W.Hr r) : W.P.bad (fsOf r i false) :=
  (Pol.bad_soft rfl).2 ⟨.inl (b_r ok x), r, _, x, rfl⟩
theorem b_bl (ok : W.OK) {b d} (x : W.Un b d ∨ W.Ub b d) : W.P.bad (blOf (acct b).iv (acct b).ow d) :=
  (Pol.bad_soft rfl).2 ⟨.inl ((Pol.bad_soft rfl).2 ⟨.inl (Pol.b_dk.2 (ok.un _ _ x)), b, d, x, rfl⟩), .inr ⟨b, d, x, rfl⟩⟩
theorem pk_inj {b d b' d'} (e : ((acct b).addr d).pk = ((acct b').addr d').pk) : b = b' ∧ d = d' := by
  simp [Acct.addr, mkAddr, pkOf, blOf, bkOf, dkOf] at e; grind
theorem b_pk (ok : W.OK) {b d} : W.P.bad ((acct b).addr d).pk ↔ W.Un b d := by
  constructor
  · intro x
    rcases ((Pol.bad_soft rfl).1 x).2 with ⟨b', d', u, e⟩ | ⟨_, o, _, e⟩
    · obtain ⟨rfl, rfl⟩ := pk_inj e; exact u
    · simp [OwnO.pk, pkOwn, pkOf, blOwn, blOf, bkOf, kOwn] at e
  · exact fun u => (Pol.bad_soft rfl).2 ⟨.inr (b_bl ok (.inl u)), .inl ⟨b, d, u, rfl⟩⟩
theorem b_snd (ok : W.OK) {o} (x : W.Hp o) (s t : Tm) : W.P.bad ((acct o.a).ovk ⊗ s ⊗ t ⊗ o.fs) := by
  rcases ok.snd o x with y | ⟨r, i, y, e⟩
  · exact .inl (Pol.b_ovk.2 y)
  · exact .inr (.inr (.inr (e ▸ b_fs ok y)))
theorem b_mu (ok : W.OK) {o} (x : W.Hp o) : W.P.bad o.mu ↔ ¬ W.P.gDt o.b := by
  constructor
  · intro y
    obtain ⟨o', _, g, e⟩ := ((Pol.bad_soft rfl).1 y).2
    simp only [Pay.mu, muOf, Addr.adr, Tm.h.injEq, Tm.pair.injEq] at e
    rw [(pk_inj e.2.2.2.1.1).1]; exact g
  · exact fun g => (Pol.bad_soft rfl).2 ⟨b_snd ok x _ _, o, x, g, rfl⟩
theorem b_k (ok : W.OK) {o} (x : W.Hp o) : W.P.bad o.k := by
  refine (Pol.bad_soft rfl).2 ⟨?_, o, x, rfl⟩
  rcases ok.rcv o x with g | ⟨u, _⟩
  · exact .inl ((b_mu ok x).2 g)
  · exact .inr (.inr (.inr ((b_pk ok).2 u)))
theorem b_ko (ok : W.OK) {o} (x : W.Ho o) : W.P.bad o.k :=
  (Pol.bad_soft rfl).2 ⟨.inl (Pol.b_chg.2 (ok.own o x).1), o, x, rfl⟩
theorem g_msk {m p} (e : W.P.bad m ↔ W.P.bad p) : ¬ W.P.bad (msk m p) := by
  rintro (⟨a, b⟩ | ⟨_, a, b⟩); exact b (e.1 a); exact b (e.2 a)
theorem pad_sec {k pk v rho} (x : W.P.bad (padOf k (cmOf k pk v rho))) : W.sec v := by
  rcases ((Pol.bad_soft rfl).1 x).2 with ⟨o, _, s, e⟩ | ⟨o, _, s, e⟩
  · simp only [Pay.cm, cmOf, cmRaw, Tm.h.injEq, Tm.pair.injEq] at e; rw [e.2.2.1]; exact s
  · simp only [OwnO.cm, cmOf, cmRaw, Tm.h.injEq, Tm.pair.injEq] at e; rw [e.2.2.1]; exact s
theorem frame_good (ok : W.OK) (t) (f : W.F t) : ¬ W.P.bad t := by
  rcases f with ⟨o, x, rfl | rfl | rfl | rfl⟩ | ⟨o, x, rfl | rfl⟩
  · have v := b_val (W := W) (ok.val o x).1
    exact g_msk ⟨fun b => (Pol.bad_soft rfl).2 ⟨.inl (b_k ok x), .inl ⟨o, x, v.1 b, rfl⟩⟩, fun b => v.2 (pad_sec b)⟩
  · have m := b_mu ok x
    have gd : W.P.gDt o.b → ¬ W.P.bad o.d := fun g => (ok.rcv o x).elim (fun n => (n g).elim) fun u => Pol.g_open u.2
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact a (m.2 fun g => gd g b)
    · exact b (Pol.b_sd.2 (m.1 a))
  · refine g_msk ⟨?_, fun b => .inl ((b_pk ok).2 ?_)⟩
    · rintro (b | b)
      · exact (Pol.bad_soft rfl).2 ⟨b_snd ok x _ _, o, x, (b_pk ok).1 b, rfl⟩
      · exact (Pol.good_free (t := .au) rfl b).elim
    · obtain ⟨o', _, u, e⟩ := ((Pol.bad_soft rfl).1 b).2
      simp only [Pay.op, opad, Pay.cm, cmOf, cmRaw, Tm.h.injEq, Tm.pair.injEq] at e
      obtain ⟨e1, e2⟩ := pk_inj e.2.2.2.1.2.2.2.2
      rw [e1, e2]; exact u
  · exact fun b => b.1 ((Pol.bad_soft rfl).2 ⟨b_k ok x, .inl ⟨o, x, rfl⟩⟩)
  · have v := b_val (W := W) (ok.own o x).2
    exact g_msk ⟨fun b => (Pol.bad_soft rfl).2 ⟨.inl (b_ko ok x), .inr ⟨o, x, v.1 b, rfl⟩⟩, fun b => v.2 (pad_sec b)⟩
  · exact fun b => b.1 ((Pol.bad_soft rfl).2 ⟨b_ko ok x, .inr ⟨o, x, rfl⟩⟩)
theorem hid (ok : W.OK) {t} (b : W.P.bad t) : ¬ W.Kn t := Pol.sound (frame_good ok) b

/-- values, texts, random diversifiers, coins z: no secret name is derivable -/
theorem names_hidden (ok : W.OK) {n} (s : W.SN n) : ¬ W.Kn (nm n) := hid ok s
theorem b_rcm (ok : W.OK) {o} (x : W.Hp o) (nx : ¬ W.X o.rcm) : W.P.bad o.rcm :=
  (Pol.bad_soft rfl).2 ⟨.inl (b_k ok x), nx, .inl ⟨o, x, rfl⟩⟩
theorem b_rcmo (ok : W.OK) {o} (x : W.Ho o) (nx : ¬ W.X o.rcm) : W.P.bad o.rcm :=
  (Pol.bad_soft rfl).2 ⟨.inl (b_ko ok x), nx, .inr ⟨o, x, rfl⟩⟩
theorem b_blo (ok : W.OK) {o} (x : W.Ho o) (nx : ¬ W.X (blOwn o.k (acct o.a).ow)) : W.P.bad (blOwn o.k (acct o.a).ow) :=
  (Pol.bad_soft rfl).2 ⟨.inl (b_ko ok x), .inl ⟨nx, o, x, rfl⟩⟩
theorem pay_hidden (ok : W.OK) {o} (x : W.Hp o) :
    ¬ W.Kn o.k ∧ (¬ W.X o.rcm → ¬ W.Kn o.rcm) ∧ (¬ W.P.gDt o.b → ¬ W.Kn o.mu) :=
  ⟨hid ok (b_k ok x), fun n => hid ok (b_rcm ok x n), fun g => hid ok ((b_mu ok x).2 g)⟩
theorem addr_hidden (ok : W.OK) {b d} :
    (W.Un b d → ¬ W.Kn ((acct b).addr d).pk) ∧ (W.Un b d ∨ W.Ub b d → ¬ W.Kn (blOf (acct b).iv (acct b).ow d)) :=
  ⟨fun u => hid ok ((b_pk ok).2 u), fun u => hid ok (b_bl ok u)⟩
theorem own_hidden (ok : W.OK) {o} (x : W.Ho o) :
    ¬ W.Kn o.k ∧ (¬ W.X o.rcm → ¬ W.Kn o.rcm) ∧ (¬ W.X (blOwn o.k (acct o.a).ow) → ¬ W.Kn (blOwn o.k (acct o.a).ow) ∧ (¬ W.X o.pk → ¬ W.Kn o.pk)) :=
  ⟨hid ok (b_ko ok x), fun n => hid ok (b_rcmo ok x n), fun n => ⟨hid ok (b_blo ok x n),
    fun m => hid ok ((Pol.bad_soft rfl).2 ⟨.inr (b_blo ok x n), .inr ⟨m, o, x, rfl⟩⟩)⟩⟩
/-- an unshown nullifier needs nk AND rcm AND bl -/
theorem nf_hidden (ok : W.OK) {a rcm lam bl} (x : W.Hn (nfOf (acct a).nk rcm lam bl))
    (y : ¬ W.P.gNk a ∨ (∃ b d, (W.Un b d ∨ W.Ub b d) ∧ bl = blOf (acct b).iv (acct b).ow d) ∨ (∃ o, W.Hp o ∧ ¬ W.X o.rcm ∧ rcm = o.rcm) ∨
      (∃ o, W.Ho o ∧ ((¬ W.X o.rcm ∧ rcm = o.rcm) ∨ (¬ W.X (blOwn o.k (acct o.a).ow) ∧ bl = blOwn o.k (acct o.a).ow))) ∨
      (∃ c y, ¬ W.P.gChg c ∧ rcm = h .drcm ((acct c).chg ⊗ y) ∧ ¬ W.X rcm)) :
    ¬ W.Kn (nfOf (acct a).nk rcm lam bl) := by
  refine hid ok ((Pol.bad_soft rfl).2 ⟨?_, x⟩)
  rcases y with y | ⟨b, d, u, rfl⟩ | ⟨o, p, n, rfl⟩ | ⟨o, p, ⟨n, rfl⟩ | ⟨n, rfl⟩⟩ | ⟨r, y, p, rfl, n⟩
  · exact .inl (Pol.b_nk.2 y)
  · exact .inr (.inr (.inr (b_bl ok u)))
  · exact .inr (.inl (b_rcm ok p n))
  · exact .inr (.inl (b_rcmo ok p n))
  · exact .inr (.inr (.inr (b_blo ok p n)))
  · exact .inr (.inl ((Pol.bad_soft rfl).2 ⟨.inl (Pol.b_chg.2 p), n, r, y, p, rfl⟩))
/-- z fresh or the hedge key hidden, even with V, N and filler given -/
theorem coins_hidden (ok : W.OK) {r} (x : W.Hr r) (i) : ¬ W.Kn r ∧ ¬ W.Kn (fsOf r i false) :=
  ⟨hid ok (b_r ok x), hid ok (b_fs ok x)⟩
/-- dummy openings need chg -/
theorem dummy_hidden (ok : W.OK) {c y t} (g : ¬ W.P.gChg c) (ht : t = .drho ∨ t = .drcm ∨ t = .dbl)
    (n : ¬ W.X (h t ((acct c).chg ⊗ y))) : ¬ W.Kn (h t ((acct c).chg ⊗ y)) := by
  rcases ht with rfl | rfl | rfl <;> exact hid ok ((Pol.bad_soft rfl).2 ⟨.inl (Pol.b_chg.2 g), n, c, y, g, rfl⟩)
/-- two rows of the key table (nk, sk) also hold beside the hidden outputs -/
theorem keys (ok : W.OK) (a) : (W.Kn (acct a).nk ↔ W.P.gNk a) ∧ (W.Kn (skOf a) ↔ W.R a .seed) :=
  have k := keys_exact W.P (frame_good ok) a; ⟨k.2.2.2.2.2.1, k.2.1⟩

/-! every other output (any sender key, any address, honest or malformed, that the attacker can name, under a label no hidden
output has) is already derivable, so the frame loses nothing by listing only the hidden outputs -/
theorem other_pay {ovk ad rho fs v tx} {A : Addr} (l : Lab ad) (ne : ∀ o, W.Hp o → o.ad ≠ ad)
    (x : W.Kn (A.pk ⊗ A.body)) (hv : W.Kn v) (ht : W.Kn tx) :
    let k := kPay ovk A ad fs; let cm := cmOf k A.pk v rho
    W.Kn cm ∧ W.Kn (hdrOf k A.pk v rho) ∧ W.Kn (encOf A (muOf ovk ad A.adr fs) ad) ∧
    W.Kn (msk A.adr (opad ovk ad cm fs)) ∧ W.Kn (memOf k ad cm tx) := by
  intro k cm
  have a : W.Kn ad := by rcases l with ⟨y, rfl | rfl⟩ <;> exact .ax (.inl (.free _ rfl))
  have c : W.Kn cm := .ax (.inl (.free _ rfl))
  have m : W.Kn (muOf ovk ad A.adr fs) := .ax (.inl (.soft rfl (by
    rintro ⟨o, p, _, e⟩; simp [Pay.mu, muOf] at e; exact ne o p e.2.1.symm)))
  have q : W.Kn (opad ovk ad cm fs) := .ax (.inl (.soft rfl (by
    rintro ⟨o, p, _, e⟩; simp [Pay.op, opad] at e; exact ne o p e.2.1.symm)))
  have hk : W.Kn k := .h _ (.pair m (.pair a (.pair x.snd.fst x.fst)))
  exact ⟨c, .msk hv (.h _ (.pair hk c)), .enc x.snd.snd.snd m x.snd.fst (.pair x.snd.snd.fst a),
    .msk (.pair x.fst (.h _ x)) q, .siv (.h _ hk) (.pair (.pair a c) ht)⟩
theorem other_own {chg pk ad rho v tx} (l : Lab ad) (ne : ∀ o, W.Ho o → o.ad ≠ ad) (hv : W.Kn v) (ht : W.Kn tx) :
    let k := kOwn chg ad; let cm := cmOf k pk v rho
    W.Kn cm ∧ W.Kn (hdrOf k pk v rho) ∧ W.Kn (memOf k ad cm tx) := by
  intro k cm
  have a : W.Kn ad := by rcases l with ⟨y, rfl | rfl⟩ <;> exact .ax (.inl (.free _ rfl))
  have c : W.Kn cm := .ax (.inl (.free _ rfl))
  have hk : W.Kn k := .ax (.inl (.soft rfl (by
    rintro ⟨o, p, e⟩; simp [OwnO.k, kOwn] at e; exact ne o p e.2.symm)))
  exact ⟨c, .msk hv (.h _ (.pair hk c)), .siv (.h _ hk) (.pair (.pair a c) ht)⟩
/-- every address outside Un with an open d is given in long form -/
theorem addr_given {b d} (o : W.P.OpenD d) (u : ¬ W.Un b d) : W.Kn (((acct b).addr d).pk ⊗ ((acct b).addr d).body) := by
  have hd : W.Kn d := by
    rcases o with ⟨n, rfl⟩ | ⟨n, rfl, x⟩ | ⟨y, rfl, x⟩
    exact .num n; exact .ax (.inl (.nm x)); exact .ax (.inl (.soft rfl x))
  refine .pair (.ax (.inl (.soft rfl ?_))) (.pair hd (.pair (.ax (.inl (.free _ rfl))) (.ax (.inl (.ek b o)))))
  rintro (⟨b', d', u', e⟩ | ⟨_, o, _, e⟩)
  · obtain ⟨rfl, rfl⟩ := pk_inj e; exact u u'
  · simp [OwnO.pk, pkOwn, pkOf, blOwn, blOf, bkOf, kOwn] at e
end Scn

/-! ## Link to Build: the fields of a built cell are target fields, free terms or nullifiers -/
def Plan.own0 (p : Plan) (r : Tm) (i a : Nat) (tx : Tm) : OwnO := ⟨a, p.ad0 r i, p.nf0 r i, p.v0, tx⟩
def Plan.own1 (p : Plan) (r : Tm) (i a : Nat) : OwnO := ⟨a, p.ad1 r i, p.nf1 r i, p.v1, p.text⟩
def Plan.pay1 (p : Plan) (r : Tm) (i a b : Nat) (d : Tm) (kp : Bool) : Pay := ⟨a, b, d, p.ad1 r i, p.nf1 r i, fsOf r i kp, p.v1, p.text⟩
theorem inNf_h (A r i j o) : ∃ x, inNf A r i j o = h .nf x := by cases o <;> exact ⟨_, rfl⟩
/-- all ten fields of a built cell whose outputs are hidden targets are in the attacker's knowledge -/
theorem cell_released (W : Scn) (p : Plan) (r i a0 a1 tx) (e0 : p.b0 = acct a0) (e1 : p.b1 = acct a1)
    (n0 : ¬ W.Hn (p.nf0 r i)) (n1 : ¬ W.Hn (p.nf1 r i)) (h0 : W.Ho (p.own0 r i a0 tx))
    (h1 : (∃ v t, p.o1 = .own v t ∧ W.Ho (p.own1 r i a1)) ∨
      ∃ b d v t kp, p.o1 = .pay ((acct b).addr d) v t kp ∧ W.Hp (p.pay1 r i a1 b d kp)) (f : Fld) :
    W.P.Giv (p.fld r i f) ∨ W.F (p.fld r i f) := by
  obtain ⟨x0, x1, i0, i1, b0, b1, v0, o1⟩ := p
  simp only at e0 e1 h1; subst e0 e1
  have nf : ∀ A j o, ¬ W.Hn (inNf A r i j o) → W.P.Giv (inNf A r i j o) := fun A j o n => by
    obtain ⟨x, e⟩ := inNf_h A r i j o; rw [e] at n ⊢; exact .soft rfl n
  rcases h1 with ⟨v, t, rfl, h1⟩ | ⟨b, d, v, t, kp, rfl, h1⟩ <;> cases f <;>
    first
    | exact .inl (nf _ _ _ n0) | exact .inl (nf _ _ _ n1) | exact .inl (.free _ rfl)
    | exact .inr (.inr ⟨_, h0, .inl rfl⟩) | exact .inr (.inr ⟨_, h1, .inl rfl⟩) | exact .inr (.inr ⟨_, h1, .inr rfl⟩)
    | exact .inr (.inl ⟨_, h1, .inl rfl⟩) | exact .inr (.inl ⟨_, h1, .inr (.inl rfl)⟩)
    | exact .inr (.inl ⟨_, h1, .inr (.inr (.inl rfl))⟩) | exact .inr (.inl ⟨_, h1, .inr (.inr (.inr rfl))⟩)

/-! ## What each level opens (any knowledge K that holds the released fields) -/
section pos
variable {w : PadLeak} {K : Tm → Prop}
structure SeenP (w K) (o : Pay) : Prop where
  ad : D w K o.ad
  rho : D w K o.rho
  cm : D w K o.cm
  hdr : D w K o.hdr
  c : D w K o.c
  out : D w K o.out
  mem : D w K o.mem
structure SeenO (w K) (o : OwnO) : Prop where
  ad : D w K o.ad
  rho : D w K o.rho
  cm : D w K o.cm
  hdr : D w K o.hdr
  mem : D w K o.mem
def OpensP (w : PadLeak) (K : Tm → Prop) (o : Pay) : Prop := D w K o.k ∧ D w K o.v ∧ D w K o.tx ∧ D w K o.rcm ∧ D w K o.A.pk ∧ D w K o.d
/-- disclosure (d, pk, k) -/
theorem disclose {o : Pay} (s : SeenP w K o) (d : D w K o.d) (p : D w K o.A.pk) (k : D w K o.k) : OpensP w K o :=
  have v : D w K o.v := .unm s.hdr (.h _ (.pair k s.cm))
  ⟨k, v, (D.uns s.mem (.h _ k)).snd, .h _ (.pair k (.pair p (.pair v s.rho))), p, d⟩
theorem mu_pk {o : Pay} (s : SeenP w K o) (m : D w K o.mu) (p : D w K o.A.pk) : OpensP w K o :=
  have d : D w K o.d := .lab s.c m
  disclose s d p (.h _ (.pair m (.pair s.ad (.pair d p))))
theorem row_dtk {o : Pay} (s : SeenP w K o) (t : D w K (key o.b .dtk)) : D w K o.mu ∧ D w K o.d :=
  have m : D w K o.mu := .dec s.c (.h _ t); ⟨m, .lab s.c m⟩
theorem row_dtk_pk {o : Pay} (s : SeenP w K o) (t : D w K (key o.b .dtk)) (p : D w K o.A.pk) : OpensP w K o :=
  mu_pk s (row_dtk s t).1 p
theorem row_ivk {o : Pay} (s : SeenP w K o) (i : D w K (key o.b .ivk)) : OpensP w K o ∧ D w K (blOf (acct o.b).iv (acct o.b).ow o.d) :=
  have x := row_dtk s (.h _ (.pair i.snd i.fst))
  have y := ivk_addr i.fst i.snd x.2
  ⟨mu_pk s x.1 y.2.fst, y.1⟩
theorem ovk_fs {o : Pay} (s : SeenP w K o) (k : D w K (key o.a .ovk)) (f : D w K o.fs) : OpensP w K o ∧ D w K o.A.adr :=
  have adr : D w K o.A.adr := .unm s.out (.h _ (.pair k (.pair s.ad (.pair s.cm f))))
  ⟨mu_pk s (.h _ (.pair k (.pair s.ad (.pair adr f)))) adr.fst, adr⟩
theorem row_ovk {o : Pay} (s : SeenP w K o) (k : D w K (key o.a .ovk)) (f : o.fs = num 0) : OpensP w K o ∧ D w K o.A.adr :=
  ovk_fs s k (f ▸ .num 0)
theorem row_chg {o : OwnO} (s : SeenO w K o) (c : D w K (key o.a .chg)) :
    D w K o.k ∧ D w K o.v ∧ D w K o.tx ∧ D w K o.rcm ∧ D w K (blOwn o.k (acct o.a).ow) :=
  have k : D w K o.k := .h _ (.pair c.fst s.ad)
  have v : D w K o.v := .unm s.hdr (.h _ (.pair k s.cm))
  ⟨k, v, (D.uns s.mem (.h _ k)).snd, .h _ (.pair k (.pair (.h _ (.pair c.snd (.h _ (.pair k c.snd)))) (.pair v s.rho))), .h _ (.pair k c.snd)⟩
theorem row_prv {a rcm cm l bl} (p : D w K (key a .prv)) (r : D w K rcm) (c : D w K cm) (x : D w K l) (b : D w K bl) :
    D w K (nfOf (acct a).nk rcm (lamOf cm l) bl) := .h _ (.pair p.fst (.pair r (.pair (.h _ (.pair c x)) b)))
theorem row_prv_chg {o : OwnO} {l} (s : SeenO w K o) (p : D w K (key o.a .prv)) (c : D w K (key o.a .chg)) (x : D w K l) :
    D w K (nfOf (acct o.a).nk o.rcm (lamOf o.cm l) (blOwn o.k (acct o.a).ow)) :=
  row_prv p (row_chg s c).2.2.2.1 s.cm x (row_chg s c).2.2.2.2
theorem row_prv_ivk {o : Pay} {l} (s : SeenP w K o) (p : D w K (key o.b .prv)) (i : D w K (key o.b .ivk)) (x : D w K l) :
    D w K (nfOf (acct o.b).nk o.rcm (lamOf o.cm l) (blOf (acct o.b).iv (acct o.b).ow o.d)) :=
  row_prv p (row_ivk s i).1.2.2.2.1 s.cm x (row_ivk s i).2
theorem row_hk {z hk V i} (a : D w K z) (b : D w K hk) (c : D w K V) :
    D w K (hedgedSalt z hk V) ∧ D w K (nonce (hedgedSalt z hk V) i) ∧ D w K (fsOf (hedgedSalt z hk V) i false) ∧ D w K (h .flc (hedgedSalt z hk V ⊗ num i)) :=
  have r : D w K (hedgedSalt z hk V) := .h _ (.pair a (.pair b c))
  ⟨r, .h _ (.pair r (.num i)), .h _ (.pair r (.num i)), .h _ (.pair r (.num i))⟩
/-- chg + prv recompute a dummy nullifier from N, so they tell dummies from real inputs -/
theorem row_dummy {a r i j} (p : D w K (key a .prv)) (c : D w K (key a .chg)) (n : D w K (nonce r i)) : D w K (dumNf (acct a) r i j) :=
  have x : D w K ((acct a).chg ⊗ (acct a).ow ⊗ nonce r i ⊗ num j) := .pair c.fst (.pair c.snd (.pair n (.num j)))
  row_prv p (.h _ x) (.h _ (.pair (.num 0) (.pair (.h _ x) (.pair (.h _ x) (.h _ (.pair c.snd (.h _ x))))))) (.num 0) (.h _ x)

/-! ## Design variants (each derivation below is impossible in the model by the theorem named) -/
/-- k without pk: dtk alone opens the value (against pay_hidden, names_hidden) -/
theorem neg_k_no_pk {o : Pay} {cm} (t : D w K (key o.b .dtk)) (c : D w K o.c) (a : D w K o.ad) (x : D w K cm)
    (hdr : D w K (msk o.v (padOf (h .note (o.mu ⊗ o.ad ⊗ o.d)) cm))) : D w K o.v :=
  have m : D w K o.mu := .dec c (.h _ t)
  .unm hdr (.h _ (.pair (.h _ (.pair m (.pair a (.lab c m)))) x))
/-- bl = d: prv plus d gives pk and, with the payer's rcm, nf (against addr_hidden, nf_hidden) -/
theorem neg_bl_d {a d rcm lam} (p : D w K (key a .prv)) (x : D w K d) (r : D w K rcm) (l : D w K lam) :
    D w K (pkOf (acct a).ow d) ∧ D w K (nfOf (acct a).nk rcm lam d) :=
  ⟨.h _ (.pair (prv_ow p) x), .h _ (.pair p.fst (.pair r (.pair l x)))⟩
/-- no ow layer: ivk' = ((nk, pol), iv) sees spends (against keys_exact) -/
theorem neg_no_ow {A : Acct} (i : D w K ((A.nk ⊗ A.pol) ⊗ A.iv)) : D w K A.nk := i.fst.fst
/-- nf without nk: ivk sees spends (against nf_hidden) -/
theorem neg_nf_no_nk {o : Pay} {l} (s : SeenP w K o) (i : D w K (key o.b .ivk)) (x : D w K l) :
    D w K (h .nf (o.rcm ⊗ lamOf o.cm l ⊗ blOf (acct o.b).iv (acct o.b).ow o.d)) :=
  .h _ (.pair (row_ivk s i).1.2.2.2.1 (.pair (.h _ (.pair s.cm x)) (row_ivk s i).2))
/-- fs always 0: fvk opens the "no record" payment (against pay_hidden) -/
theorem neg_fs0 {o : Pay} (s : SeenP w K o) (z : D w K (key o.a .fvk)) (f : o.fs = num 0) : OpensP w K o :=
  (row_ovk s (Z_ovk z) f).1
/-- hedge key from vs, constant z, V known (guessed): fvk opens the "no record" payment (against coins_hidden) -/
theorem neg_hk_vs {o : Pay} {V i} (s : SeenP w K o) (z : D w K (key o.a .fvk)) (v : D w K V)
    (f : o.fs = fsOf (hedgedSalt (num 0) (h .hk (acct o.a).vs) V) i false) : OpensP w K o :=
  (ovk_fs s (Z_ovk z) (f ▸ (row_hk (.num 0) (.h _ (.h _ z)) v).2.2.1)).1
end pos

/-! ## Exactness per output: with every address and all else given, one payment is hidden iff the table says so -/
def one (w : PadLeak) (R : Nat → Lvl → Prop) (o : Pay) (n : Nat) (un : Prop) (Hr : Tm → Prop) (SZ : Nat → Prop) : Scn :=
  ⟨w, R, fun m => m = n ∨ SZ m, (· = o), fun _ => False, fun b d => un ∧ b = o.b ∧ d = o.d, fun _ _ => False, Hr,
   fun _ => False, fun _ => False, fun _ => False⟩
/-- d public, or derived (F(dk; x), any x); it is conceded to the attacker -/
def DForm (d : Tm) : Prop := (∃ n, d = num n) ∨ ∃ x, d = h .dv x
theorem one_open {w R o n un Hr SZ d} (x : DForm d) : (one w R o n un Hr SZ).P.OpenD d :=
  x.elim .inl fun ⟨y, e⟩ => .inr (.inr ⟨y, e, id⟩)
theorem seen {W : Scn} {o} (x : W.Hp o) (l : Scn.Lab o.ad) (r : W.Kn o.rho) : SeenP W.w (fun s => W.P.Giv s ∨ W.F s) o :=
  ⟨by rcases l with ⟨y, e | e⟩ <;> rw [e] <;> exact .ax (.inl (.free _ rfl)), r, .ax (.inl (.free _ rfl)),
   .ax (.inr (.inl ⟨o, x, .inl rfl⟩)), .ax (.inr (.inl ⟨o, x, .inr (.inl rfl)⟩)),
   .ax (.inr (.inl ⟨o, x, .inr (.inr (.inl rfl))⟩)), .ax (.inr (.inl ⟨o, x, .inr (.inr (.inr rfl))⟩))⟩
/-- recorded payment of secret value n from a to address (b, d); un = "its pk was never shown" -/
theorem pay_exact (w R a b d x y tx n) (un : Prop) (hd : DForm d) :
    let o : Pay := ⟨a, b, d, h .ad x, h .nf y, num 0, nm n, tx⟩
    let W := one w R o n un (fun _ => False) (fun _ => False)
    W.Kn (nm n) ↔ (W.P.gOvk a ∨ W.P.gIv b ∨ (W.P.gDt b ∧ ¬ un)) := by
  intro o W
  have ke := keys_exact W.P (F := fun _ => False) (fun _ f => f.elim)
  have up : ∀ {t}, W.P.Kn (fun _ => False) t → W.Kn t := fun d => d.cut fun s k => .ax (k.elim .inl False.elim)
  have s := seen (W := W) (o := o) rfl ⟨x, .inl rfl⟩ (.ax (.inl (.soft rfl id)))
  constructor
  · intro k
    refine Classical.byContradiction fun ng => Scn.names_hidden (W := W) ⟨fun _ f => f.elim, ?_, fun _ f => f.elim, ?_, ?_, ?_⟩ (.inl rfl) k
    · rintro _ _ (⟨_, rfl, _⟩ | f); exact fun g => ng (.inr (.inl g)); exact f.elim
    · rintro _ rfl; exact .inl fun g => ng (.inl g)
    · rintro _ rfl
      by_cases u : un
      · exact .inr ⟨⟨u, rfl, rfl⟩, one_open hd⟩
      · exact .inl fun g => ng (.inr (.inr ⟨g, u⟩))
    · rintro _ rfl; exact ⟨⟨n, .inl rfl⟩, x, .inl rfl⟩
  · rintro (g | g | ⟨g, u⟩)
    · exact (row_ovk s (up ((ke a).2.2.2.2.2.2.2.2.2.2.1.2 g)) rfl).1.2.1
    · have ow : W.P.gOw b := g.elim .inl fun z => .inr (.inr (.inr z))
      exact (row_ivk s (.pair (up ((ke b).2.2.2.2.2.2.1.2 ow)) (up ((ke b).2.2.2.2.2.2.2.1.2 g)))).1.2.1
    · exact (mu_pk s (.dec s.c (up ((ke b).2.2.2.2.2.2.2.2.2.2.2.2.2 g)))
        (Scn.addr_given (W := W) (one_open hd) fun q => u q.1).fst).2.1

/-- unrecorded payment built on the host of seed c with V given; fresh = "z = nm m is secret" -/
theorem pay_exact_norecord (w R a b c d x y tx n m V i) (un fresh : Prop) (mn : m ≠ n) (hd : DForm d) :
    let r := hedgedSalt (nm m) (hkOf c) (h .vv V)
    let o : Pay := ⟨a, b, d, h .ad x, h .nf y, fsOf r i false, nm n, tx⟩
    let W := one w R o n un (· = r) (fun k => k = m ∧ fresh)
    W.Kn (nm n) ↔ ((W.P.gOvk a ∧ W.P.gHk c ∧ ¬ fresh) ∨ W.P.gIv b ∨ (W.P.gDt b ∧ ¬ un)) := by
  intro r o W
  have ke := keys_exact W.P (F := fun _ => False) (fun _ f => f.elim)
  have up : ∀ {t}, W.P.Kn (fun _ => False) t → W.Kn t := fun d => d.cut fun s k => .ax (k.elim .inl False.elim)
  have s := seen (W := W) (o := o) rfl ⟨x, .inl rfl⟩ (.ax (.inl (.soft rfl id)))
  constructor
  · intro k
    refine Classical.byContradiction fun ng => ?_
    -- enlarge the attacker's knowledge: concede r when ovk is hidden
    let W' := one w R o n un (fun t => t = r ∧ W.P.gOvk a) (fun k => k = m ∧ fresh)
    have k' : W'.Kn (nm n) := k.cut fun t q0 => .ax <| q0.elim (fun g => .inl (by
      cases g with
      | key r => exact .key r
      | nm q => exact .nm q
      | free x f => exact .free x f
      | ek a q => exact .ek a q
      | ekn a q => exact .ekn a q
      | @soft t x f q =>
        refine .soft f fun q' => q ?_
        cases t <;> first | exact q' | exact q'.1 | (obtain ⟨r, y, p, e⟩ := q'; exact ⟨r, y, p.1, e⟩))) .inr
    refine Scn.names_hidden (W := W') ⟨?_, ?_, fun _ f => f.elim, ?_, ?_, ?_⟩ (.inl rfl) k'
    · rintro _ ⟨rfl, g⟩
      refine ⟨_, _, _, rfl, ?_⟩
      by_cases f : fresh
      · exact .inl ⟨m, rfl, .inr ⟨rfl, f⟩⟩
      · exact .inr (.inl ⟨c, rfl, fun q => ng (.inl ⟨g, q, f⟩)⟩)
    · rintro _ _ (⟨_, rfl, _⟩ | f); exact fun g => ng (.inr (.inl g)); exact f.elim
    · rintro _ rfl
      by_cases g : W.P.gOvk a
      · exact .inr ⟨r, i, ⟨rfl, g⟩, rfl⟩
      · exact .inl g
    · rintro _ rfl
      by_cases u : un
      · exact .inr ⟨⟨u, rfl, rfl⟩, one_open hd⟩
      · exact .inl fun g => ng (.inr (.inr ⟨g, u⟩))
    · rintro _ rfl; exact ⟨⟨n, .inl rfl⟩, x, .inl rfl⟩
  · rintro (⟨g, q, f⟩ | g | ⟨g, u⟩)
    · have z : W.Kn (nm m) := .ax (.inl (.nm fun e => e.elim mn fun e => f e.2))
      exact (ovk_fs s (up ((ke a).2.2.2.2.2.2.2.2.2.2.1.2 g))
        (row_hk z (up ((ke c).2.2.1.2 q)) (.ax (.inl (.soft rfl id)))).2.2.1).1.2.1
    · have ow : W.P.gOw b := g.elim .inl fun z => .inr (.inr (.inr z))
      exact (row_ivk s (.pair (up ((ke b).2.2.2.2.2.2.1.2 ow)) (up ((ke b).2.2.2.2.2.2.2.1.2 g)))).1.2.1
    · exact (mu_pk s (.dec s.c (up ((ke b).2.2.2.2.2.2.2.2.2.2.2.2.2 g)))
        (Scn.addr_given (W := W) (one_open hd) fun q => u q.1).fst).2.1
def Tm.size : Tm → Nat
  | pair a b | msk a b | siv a b | ek a b => a.size + b.size + 1
  | h _ x => x.size + 1
  | enc a b c d => a.size + b.size + c.size + d.size + 1
  | _ => 1
/-- an own output of a cell, whose rho is the nullifier beside it and whose leaf word is that of a cell's output, opens iff chg is known; its unshown nullifier is derivable if chg and nk are known, and hidden if chg is not -/
theorem own_exact (w R a x y tx n amt) :
    let o : OwnO := ⟨a, h .ad x, h .nf y, nm n, tx⟩
    let nf := nfOf (acct a).nk o.rcm (lamOf o.cm (num 0 ⊗ num amt ⊗ num 0)) (blOwn o.k (acct o.a).ow)
    let W : Scn := ⟨w, R, (· = n), fun _ => False, (· = o), fun _ _ => False, fun _ _ => False, fun _ => False, (· = nf),
      fun _ => False, fun _ => False⟩
    (W.Kn (nm n) ↔ W.P.gChg a) ∧ (W.P.gChg a ∧ W.P.gNk a → W.Kn nf) ∧ (¬ W.P.gChg a → ¬ W.Kn nf) := by
  intro o nf W
  have ke := keys_exact W.P (F := fun _ => False) (fun _ f => f.elim) a
  have up : ∀ {t}, W.P.Kn (fun _ => False) t → W.Kn t := fun d => d.cut fun s k => .ax (k.elim .inl False.elim)
  have ne : ¬ h .nf y = nf := fun e => by
    have := congrArg Tm.size e
    simp [nf, o, nfOf, OwnO.rcm, rcmOf, Tm.size] at this; omega
  have s : SeenO W.w (fun s => W.P.Giv s ∨ W.F s) o := ⟨.ax (.inl (.free _ rfl)), .ax (.inl (.soft rfl ne)), .ax (.inl (.free _ rfl)),
    .ax (.inr (.inr ⟨o, rfl, .inl rfl⟩)), .ax (.inr (.inr ⟨o, rfl, .inr rfl⟩))⟩
  have ok : ¬ W.P.gChg a → W.OK := fun g => ⟨fun _ f => f.elim, fun _ _ f => f.elim False.elim False.elim,
    (by rintro _ rfl; exact ⟨g, n, .inl rfl⟩), fun _ f => f.elim, fun _ f => f.elim, fun _ f => f.elim⟩
  have c : W.P.gChg a → W.Kn (key a .chg) := fun g => .pair (up (ke.2.2.2.2.2.2.2.2.2.1.2 g))
    (up (ke.2.2.2.2.2.2.1.2 (g.elim (fun r => .inr (.inl r)) fun z => .inr (.inr (.inr z)))))
  refine ⟨⟨fun k => Classical.byContradiction fun g => Scn.names_hidden (ok g) rfl k, fun g => (row_chg s (c g)).2.1⟩, fun g => ?_,
    fun g => Scn.nf_hidden (ok g) rfl (.inr (.inr (.inr (.inl ⟨o, rfl, .inl ⟨id, rfl⟩⟩))))⟩
  have q := row_chg s (c g.1)
  exact .h _ (.pair (up (ke.2.2.2.2.2.1.2 g.2)) (.pair q.2.2.2.1 (.pair (.h _ (.pair s.cm (.pair (.num 0) (.pair (.num amt) (.num 0))))) q.2.2.2.2)))
/-- the own outputs that Build makes, with a hidden value, have the shape in own_exact -/
theorem own_built (p : Plan) (r i a tx n) :
    (p.v0 = nm n → ∃ x y, p.own0 r i a tx = ⟨a, h .ad x, h .nf y, nm n, tx⟩) ∧
    (p.v1 = nm n → ∃ x y, p.own1 r i a = ⟨a, h .ad x, h .nf y, nm n, p.text⟩) := by
  obtain ⟨y0, e0⟩ := inNf_h p.a0 r i 0 p.i0
  obtain ⟨y1, e1⟩ := inNf_h p.a1 r i 1 p.i1
  exact ⟨fun v => ⟨_, y0, by rw [← v, ← e0]; rfl⟩, fun v => ⟨_, y1, by rw [← v, ← e1]; rfl⟩⟩
/-- nullifier of a receipt at (b, d), the payer corrupt (rcm, lam given), bl never delegated: hidden without ivk; bl delegated: derivable iff nk -/
theorem nf_exact (w R b d x y) :
    let nf := nfOf (acct b).nk (h .rcm x) (h .leaf y) (blOf (acct b).iv (acct b).ow d)
    let W : (Nat → Tm → Prop) → Scn := fun U => ⟨w, R, fun _ => False, fun _ => False, fun _ => False, fun _ _ => False, U, fun _ => False,
      (· = nf), fun _ => False, fun _ => False⟩
    ((W fun _ _ => False).Kn nf ↔ (W fun _ _ => False).P.gNk b) ∧   -- bl delegated
    (¬ (W fun _ _ => False).P.gIv b → ¬ (W fun b' _ => b' = b).Kn nf) := by
  intro nf W
  have ok : ∀ U : Nat → Tm → Prop, (∀ b d, U b d → ¬ (W U).P.gIv b) → (W U).OK := fun U u => ⟨fun _ f => f.elim,
    fun b d f => f.elim False.elim (u b d), fun _ f => f.elim, fun _ f => f.elim, fun _ f => f.elim, fun _ f => f.elim⟩
  have o1 := ok (fun _ _ => False) fun _ _ f => f.elim
  refine ⟨⟨fun k => Classical.byContradiction fun g => Scn.nf_hidden o1 rfl (.inl g) k, fun g => ?_⟩,
    fun g => Scn.nf_hidden (ok _ (by rintro _ _ rfl; exact g)) rfl (.inr (.inl ⟨b, _, .inr rfl, rfl⟩))⟩
  refine .h _ (.pair ((Scn.keys o1 b).1.2 g) (.pair (.ax (.inl (.soft rfl ?_))) (.pair (.ax (.inl (.free _ rfl))) (.ax (.inl (.soft rfl ?_))))))
  · rintro ⟨_, ⟨_, f, _⟩ | ⟨_, f, _⟩⟩ <;> exact f
  · rintro (⟨_, _, f, _⟩ | ⟨_, _, f | f, _⟩) <;> exact f

/-! ## Sanity: OK is satisfiable with heavy reveals -/
/-- sender's SEED revealed, payee's dtk, prv, chg, ovk, hk revealed, every other seed revealed; unrecorded payment with fresh z = nm 7
to an unshown address: value nm 1 stays hidden -/
def ex1o : Pay := ⟨0, 1, num 5, h .ad (num 0), num 0, fsOf (hedgedSalt (nm 7) (hkOf 0) (num 0)) 0 false, nm 1, nm 1⟩
def ex1 : Scn := one True (fun a l => a ≠ 1 ∨ (l ≠ .seed ∧ l ≠ .fvk ∧ l ≠ .ivk)) ex1o 1 True (· = hedgedSalt (nm 7) (hkOf 0) (num 0)) (· = 7)
theorem ex1_ok : ex1.OK := by
  refine ⟨?_, ?_, fun _ f => f.elim, ?_, ?_, ?_⟩
  · rintro _ rfl; exact ⟨_, _, _, rfl, .inl ⟨7, rfl, .inr rfl⟩⟩
  · rintro _ _ (⟨_, rfl, _⟩ | f); simp [Pol.gIv, Pol.gZ, Pol.gSeed, Scn.P, ex1, one, ex1o]; exact f.elim
  · rintro _ rfl; exact .inr ⟨_, 0, rfl, rfl⟩
  · rintro _ rfl; exact .inr ⟨⟨trivial, rfl, rfl⟩, .inl ⟨5, rfl⟩⟩
  · rintro _ rfl; exact ⟨⟨1, .inl rfl⟩, _, .inl rfl⟩
theorem ex1_hidden : ¬ ex1.Kn (nm 1) ∧ ex1.Kn (seed 0) := ⟨Scn.names_hidden ex1_ok (.inl rfl), .ax (.inl (.key (l := .seed) (.inl (by decide))))⟩
/-- ALL own outputs of account 1 with atomic values hidden at once, all unshown nf, ivk, ovk, prv, hk, dtk of 1 revealed -/
def ex2 : Scn := ⟨True, fun a l => a ≠ 1 ∨ (l ≠ .seed ∧ l ≠ .fvk ∧ l ≠ .chg), fun _ => True, fun _ => False,
  fun o => o.a = 1 ∧ Scn.Val o.v, fun _ _ => False, fun _ _ => False, fun _ => False, fun _ => True, fun _ => False, fun _ => False⟩
theorem ex2_ok : ex2.OK := by
  refine ⟨fun _ f => f.elim, fun _ _ f => f.elim False.elim False.elim, ?_, fun _ f => f.elim, fun _ f => f.elim, fun _ f => f.elim⟩
  rintro o ⟨e, v⟩; refine ⟨?_, v⟩; simp [e, Pol.gChg, Pol.gZ, Pol.gSeed, Scn.P, ex2]
end WalletSymbolic
