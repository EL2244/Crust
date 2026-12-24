import NodeHiding.PartInterfaces
import MaskedHiding.SeededCoinDefs
/-! Seeded draws. Definitions.  A request asks for one attempt (number idx) of a step;
a step is the program that asks 0, 1, ... until a result comes (stepAsk). -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding

/-- multi-key advantage of B: one key, or one random function, per index; the family may read the index -/
def prfI {I Key Fn : Type} [Finite I] [Finite Key] [Nonempty Key] [Finite Fn] [Nonempty Fn]
    (f : I → Key → Fn) (B : (I → Fn) → Law Bool) : ℝ :=
  adv ((unif (I → Key)).bind fun κ => B fun i => f i (κ i)) ((unif (I → Fn)).bind B)

/-- The table of seeded draws.  Str: strings (an omitted cw is one); Wd: hidden 32-byte strings; X: the
inputs in (id, root included); Dg: in with its long parts digested; Os: values B(os₂); Tb: circuit digest,
outer words, x.  All maps are arbitrary; that an attempt reads nothing else is a premise. -/
structure Rows (X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type) (cap : ℕ) where
  hid : Wd → Str
  dg : X → Dg
  hw : Str → Str → Str                    -- from hk, cw
  seed : Str → Str → Dg → Seed            -- from os₁, hw
  r3 : Seed → Fin cap → Sd × D₁
  tb : X → D₁ → Tb
  r4 : Seed → Os × Sd × Tb → Key
  r5 : Key → D₂

/-- the adversary on one side; ω holds its coins; ty: 0 hk, 1 cw, 2 os₁ -/
structure Side (Ω P V Rq Rc Nm Str Os X : Type) (cap : ℕ) where
  μ : Law Ω
  A : Ω → Adv P V Rq Rc Bool
  h : P → V
  ty : Nm → Fin 3
  name : Rq → Nm
  raw : Rq → Str × Str                    -- the two given ones of hk, cw, os₁, in this order
  os : Rq → Os
  idx : Rq → Fin cap
  inp : Rq → X

variable {Ω P V Rq Rc Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm Str Os X cap)
  (att : X → D₁ → D₂ → Rc)

/-- the map to seed, keyed in hk, cw or os₁; in the last case the argument is (hw, hw) -/
def Rows.keyed (t : Fin 3) (k : Wd) (a : (Str × Str) × Dg) : Seed :=
  if t = 0 then R.seed a.1.2 (R.hw (R.hid k) a.1.1) a.2 else if t = 1 then R.seed a.1.2 (R.hw a.1.1 (R.hid k)) a.2
  else R.seed (R.hid k) a.1.1 a.2
/-- the seed from (hk, cw, os₁) and in -/
def Rows.sd (s : Str × Str × Str) (x : X) : Seed := R.seed s.2.2 (R.hw s.1 s.2.1) (R.dg x)
/-- what a seed gives: (sd_i, fold draws), and proof draws at each argument -/
abbrev Tab (Sd Os Tb D₁ D₂ : Type) (cap : ℕ) := (Fin cap → Sd × D₁) × (Os × Sd × Tb → D₂)
def Rows.tab (s : Seed) : Tab Sd Os Tb D₁ D₂ cap := (R.r3 s, fun a => R.r5 (R.r4 s a))
/-- the draws of attempt i -/
def Rows.draws (t : Tab Sd Os Tb D₁ D₂ cap) (x : X) (o : Os) (i : Fin cap) : D₁ × D₂ :=
  ((t.1 i).2, t.2 (o, (t.1 i).1, R.tb x (t.1 i).2))

namespace Side
/-- (hk, cw, os₁) of a request, for hidden strings κ -/
def strs (κ : Nm → Wd) (q : Rq) : Str × Str × Str :=
  let k := R.hid (κ (g.name q)); let a := g.raw q
  if g.ty (g.name q) = 0 then (k, a.1, a.2) else if g.ty (g.name q) = 1 then (a.1, k, a.2) else (a.1, a.2, k)
/-- what is compared: the given strings, or hw if hk and cw are both given -/
def given (q : Rq) : Str × Str :=
  if g.ty (g.name q) = 2 then (R.hw (g.raw q).1 (g.raw q).2, R.hw (g.raw q).1 (g.raw q).2) else g.raw q
def alike (q : Rq) := (g.name q, g.given R q, g.inp q)
def equal (q : Rq) := (g.alike R q, g.os q)
def ans (t : Tab Sd Os Tb D₁ D₂ cap) (q : Rq) : Rc :=
  let d := R.draws t (g.inp q) (g.os q) (g.idx q); att (g.inp q) d.1 d.2
/-- the game with one Tab for each (name, given strings, digest) -/
def on (Φ : Nm × (Str × Str) × Dg → Tab Sd Os Tb D₁ D₂ cap) : Law Bool :=
  g.μ.map fun ω => (g.A ω).eval g.h fun q => g.ans R att (Φ (g.name q, g.given R q, R.dg (g.inp q))) q

variable [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite D₁] [Nonempty D₁]
  [Finite D₂] [Nonempty D₂]
/-- the real game: hidden strings uniform -/
def real : Law Bool :=
  (unif (Nm → Wd)).bind fun κ => g.μ.map fun ω =>
    (g.A ω).eval g.h fun q => g.ans R att (R.tab (R.sd (g.strs R κ q) (g.inp q))) q
/-- prf: the map to seed; the next two maps jointly; the last.  Each reduction runs the game once. -/
def prfs : ℝ :=
  prfI (fun n => R.keyed (g.ty n)) (fun Φ => g.on R att fun i => R.tab (Φ i.1 i.2))
  + prf (fun s => (R.r3 s, R.r4 s)) (fun Ψ => g.on R att fun i => ((Ψ i).1, fun a => R.r5 ((Ψ i).2 a)))
  + prf R.r5 fun Ξ : (Nm × (Str × Str) × Dg) × Os × Sd × Tb → D₂ =>
      (unif _).bind fun Φ : _ → Fin cap → Sd × D₁ => g.on R att fun i => (Φ i, fun a => Ξ (i, a))
/-- col, in the game with a uniform Tab for each class of alike requests: the digest collides under one
name and given strings; two sd_i of a seed in use agree -/
def col : ℝ := g.μ.E fun ω =>
  let l := fun F : _ → Tab Sd Os Tb D₁ D₂ cap => (g.A ω).asked g.h fun q => g.ans R att (F (g.alike R q)) q
  ((unif _).Pr fun F => ∃ q ∈ l F, ∃ q' ∈ l F, g.name q = g.name q' ∧ g.given R q = g.given R q' ∧
    g.inp q ≠ g.inp q' ∧ R.dg (g.inp q) = R.dg (g.inp q'))
  + (unif _).Pr fun F => ∃ q ∈ l F, ¬ Function.Injective fun i => ((F (g.alike R q)).1 i).1
/-- true draws: fold draws new unless alike, proof draws new unless equal -/
def fresh : Law Bool := g.μ.bind fun ω => (unif ((_ × Fin cap → D₁) × (_ × Fin cap → D₂))).map fun F =>
  (g.A ω).eval g.h fun q => att (g.inp q) (F.1 (g.alike R q, g.idx q)) (F.2 (g.equal R q, g.idx q))
end Side
end NodeHiding
