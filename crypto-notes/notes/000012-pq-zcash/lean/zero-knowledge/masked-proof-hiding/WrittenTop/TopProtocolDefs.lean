import WrittenTop.TopPremises
import MaskedHiding.ChainDefs
/-! One (format, statement) of the written-out top, as a protocol.  DEFINITIONS ONLY. -/
open Finset Classical
namespace TowerProofs
open PT AV
variable (K Msg Cell S Nn : Type) [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell]
/-- the data of MkG.prover and the statement x -/
structure TopA where
  P : Slot K
  Z : MkG K Cell P
  N : Core K Msg Cell S
  dX : S → T3 K
  pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))
  Rel : S → (ℕ → T2 K) → Prop
  Y : Pre K Cell
  x : S
  enc : List K → Msg
  Fq : Subfield K
  (Mc Ac Rc : ℕ → Prop)
  JR : Finset ℕ
  p0 : ℕ
/-- upper levels, Sim's table, n messages answered, ground bits, caps, tests, packing of a column in 33 words -/
structure TopB extends TopA K Msg Cell S where
  U : MkG.Up N
  D0 : Z.La N Y → ℕ → K
  z1 : K
  n : ℕ
  grd : ℕ → Cell → Prop
  y0 : {y // grd U.n0 y}
  cap : ℕ → Nn → Prop
  go : List Cell → Prop
  pack : (Fin 33 → K) ≃+ MkG.ColA Fq
variable {K Msg Cell S Nn}
/-- the side conditions of MkG.premises on the format; ReferenceVerifier.top_format proves them for the built one -/
def TopA.OK (t : TopA K Msg Cell S) : Prop := t.Z.TZ t.N t.Y t.Fq t.Mc t.Ac t.Rc t.JR t.p0 ∧ (∃ ε, t.Z.OK t.N t.pre t.Rel ε ∧ t.Z.PreOK t.pre t.Rel t.Y t.x t.enc) ∧
  (∀ m, t.N.dK (t.enc m) = (m.getD · 0)) ∧ (∀ g U, AL t.enc g (t.Y.q U) (t.pre t.x)) ∧ t.Mc 0 ∧ (∀ a : Fin t.N.L0.c.n, t.N.L0.c.gen a 0 = 1) ∧ 4 ≤ t.N.L0.np
namespace TopB
variable (t : TopB K Msg Cell S Nn)
abbrev W := t.Z.La t.N t.Y → ℕ → K
abbrev Ω := t.Z.Om t.N t.Y t.Fq
abbrev J := Fin t.N.L0.c.n
abbrev A := MkG.ColA t.Fq
abbrev M := List K × (t.J → Option t.A)
def R (D : t.W) : Prop := t.Z.Bd t.N t.dX t.Rel t.Y t.x t.Fq t.p0 D
noncomputable def prv := t.Z.prv t.N t.dX t.pre t.Y t.x t.enc t.Fq t.Mc t.Ac t.Rc t.U
/-- one call a message (step numbers and states are those of the chain); Hankel key on 33 + 4 words, salts in K⁵ -/
noncomputable def iop {St : Type} (s0 : St) : MaskedHiding.Iop t.W t.Ω t.M Cell Nn ℕ St t.J t.A (Fin 5 → K) where
  R := t.R
  P := t.prv none
  Ps y := let z := (t.N.L0.fch y).getD 0; t.prv (some (if z ≠ 0 ∧ z ≠ 1 then z else t.z1)) t.D0
  n := t.n
  s := t.U.n0
  opens ms j := ms.findSome? (·.2 j)
  cap := t.cap
  pass cs := t.grd cs.length
  go := t.go
  ps := t.grd t.U.n0
  y0 := t.y0
  num := id
  nxt _ := s0
  key := (Reproofs.Law.unif (Fin (33 + 5 - 1) → K)).map fun θ => t.pack.toAddMonoidHom.comp (Reproofs.hankel θ)
  salt := Reproofs.Law.unif _
structure OK : Prop where
  fmt : t.toTopA.OK
  zero : t.Z.BdA t.N t.dX t.Y t.x t.Fq t.p0 t.D0       -- ReferenceVerifier.bdAS
  z1 : t.z1 ≠ 0 ∧ t.z1 ≠ 1
  len : 1 < t.U.n0 ∧ t.U.n0 < t.n
  free : ∀ y, t.grd (t.U.n0 - 1) y                     -- the call that absorbs d' has no ground bits
  go : ∀ cs, t.go cs → t.Z.Alive t.N t.dX t.pre t.Y t.x t.enc t.Fq t.Mc t.JR t.p0 t.U cs
end TopB
end TowerProofs
