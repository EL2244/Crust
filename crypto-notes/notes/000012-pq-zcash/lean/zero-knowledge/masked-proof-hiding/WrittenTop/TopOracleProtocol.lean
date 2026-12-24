import WrittenTop.TopViewStatement
import TowerZeroKnowledge.AbortedRuns
import MaskedHiding.WitnessGameDefs
/-! The written-out top as an interactive oracle protocol (MaskedHiding.Iop): one call after each message.  DEFINITIONS ONLY. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
open MkT (O2 d1 prw PR slp pinm D2 colT TTests T4' m8 fold_col)
namespace MkG
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
variable {P : Slot K} (Z : MkG K Cell P) (N : Core K Msg Cell S) (dX : S → T3 K) (pre : S → IP Msg Cell ((ℕ → Cm K × AV K P.n) × List (AV K P.n))) (Rel : S → (ℕ → T2 K) → Prop) (Y : Pre K Cell) (x : S) (enc : List K → Msg) (Fq : Subfield K) (Mc Ac Rc : ℕ → Prop) (JR : Finset ℕ) (p0 : ℕ)
/-- MkG.JJoin (steps 1 to 8 up to the coin before c0) without its test -/
noncomputable def JJoinU (η : N.L0.H) (f p : ℕ → K) := join enc (Z.P0 N dX pre Y x (fun _ => True) enc f p (slp N η (PR N η f p)))
  (Z.V7 N dX pre x ⟨N.L0.eta η, N.dK (enc (pinm N η (PR N η f p))), sh N.L0.np (N.dK (enc (pinm N η (PR N η f p))))⟩)
/-- MkT.T4' for a list of points, with η* ≠ 1 -/
def T4L (η : N.L0.H) (w : List (Fin N.L0.c.n)) : Prop := (∀ (a : ℕ → Fq) (b : ℕ → K), ∃ g : ℕ → Fq, (∀ c, g c ≠ 0 → Mc c) ∧ (∀ y ∈ w, N.L0.c.enc y (g ·) = a y) ∧ ∀ q < N.L0.np, prw N η q (g ·) = b q) ∧
  ∀ q < N.L0.np, (N.L0.eta η q).getD 7 0 ≠ 1
/-- the X span K -/
def TXs (o : O2 K) : Prop := ∀ a, ∃ T ⊆ JR, ∑ i ∈ T, o.2.1.2 i = a
/-- steps 0 to 8 of MkG.prover up to d', untested; the last four words are a message of their own -/
noncomputable def front (md : Option K) (f p : ℕ → K) : PT K Cell (N.L0.H × O2 K) := chal N.L0.pin fun η => .send (pinm N η (PR N η f p)) <| (Z.JJoinU N dX pre Y x enc η f p).bind fun o =>
  .send ((m8M N η f p md o.1 o.2.2.2.1).take (N.L0.np - 2)) <| .send ((m8M N η f p md o.1 o.2.2.2.1).drop (N.L0.np - 2)) (.ret (η, o.1))
abbrev ColA := (Fin 128 → Fq) × K
noncomputable def colA (f p : ℕ → K) (a : Fin N.L0.c.n) : ColA Fq :=
  (fun ρ => if h : (N.L0.c.enc a fun I => f (ρ + 128 * I)) ∈ Fq then ⟨_, h⟩ else 0, N.L0.c.enc a p)
/-- cfn cs i = the answer after the i-th message; cs is newest first -/
noncomputable def cfn [Nonempty Cell] (cs : List Cell) (i : ℕ) : Cell := (Classical.arbitrary Cell :: cs.reverse).getD i (Classical.arbitrary Cell)
/-- The front has n0 messages.  Message n0 is blank and its answer holds z.  Upper levels: up reads coins, the front's words and D''; message n1 opens the columns at the points pts. -/
structure Up where
  n0 : ℕ
  n1 : ℕ
  lt : n0 < n1
  up : List Cell → List (List K) → List K → List K
  pts : List Cell → N.L0.Q
variable [Nonempty Cell] (U : Up N)
noncomputable def zAt (cs : List Cell) : K := (N.L0.fch (cfn cs (U.n0 + 1))).getD 0
noncomputable def msgU (md : Option K) (f p : ℕ → K) (cs : List Cell) : List K × (Fin N.L0.c.n → Option (ColA Fq)) :=
  let t := trace (fx (cfn cs)) (Z.front N dX pre Y x enc md f p) []
  (if cs.length ≤ U.n0 then t.getD cs.length [] else
    U.up cs t ((play (fx (cfn cs)) (Z.front N dX pre Y x enc md f p) []).elim [] fun o => vec N.L0.c.k (D2 f p o.2.2.2.2 (zAt N U cs))),
  fun a => if cs.length = U.n1 ∧ a ∈ N.L0.ps (U.pts cs) then some (colA N Fq f p a) else none)
/-- The early tests before message number cs.length.  The weights o are read off a run on the zero table whose coins c extend cs.
The pair (a, b) is sent in message number n0 - (46 + 2 * P.no), the words s in number n0 - 19,
and c0 (the page's e₀) in number n0 - 2. -/
def Alive (cs : List Cell) : Prop := ∃ c t η o, (∀ i ≤ cs.length, c i = cfn cs i) ∧ play (fx c) (Z.front N dX pre Y x enc none 0 0) [] = some (t, η, o) ∧ t.length = U.n0 ∧
  T4L N Fq Mc η [] ∧ (U.n0 ≤ cs.length + (46 + 2 * P.no) → eqT o.1.1 p0 ≠ 0) ∧ (U.n0 ≤ cs.length + 19 → TXs JR o) ∧ (U.n0 ≤ cs.length + 2 → TTests Fq JR o) ∧
  (U.n0 < cs.length → zAt N U cs ≠ 0 ∧ zAt N U cs ≠ 1) ∧ (U.n1 ≤ cs.length → T4L N Fq Mc η (N.L0.ps (U.pts (cs.drop (cs.length - U.n1)))))
noncomputable def prv (md : Option K) (D : Z.La N Y → ℕ → K) : MaskedHiding.Prover (Z.Om N Y Fq) (List K × (Fin N.L0.c.n → Option (ColA Fq))) Cell (Fin N.L0.c.n) (ColA Fq) where
  mask := @Reproofs.Law.unif _ _ ⟨0⟩
  msg ω := Z.msgU N dX pre Y x enc Fq U md (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)
  col ω := colA N Fq (Z.fO N Y Fq Mc Ac Rc D ω) (ex0 ω.2.2)
variable {Nn Sn St V : Type} [AddCommGroup V]
/-- I runs this prover on honest builders, Sim runs P* on the builder D0, and I makes the early tests -/
structure Runs (D0 : Z.La N Y → ℕ → K) (z1 : K) (I : MaskedHiding.Iop (Z.La N Y → ℕ → K) (Z.Om N Y Fq) (List K × (Fin N.L0.c.n → Option (ColA Fq))) Cell Nn Sn St (Fin N.L0.c.n) (ColA Fq) V) : Prop where
  valid : ∀ D, I.R D → Z.Bd N dX Rel Y x Fq p0 D
  real : ∀ D, I.P D = Z.prv N dX pre Y x enc Fq Mc Ac Rc U none D
  star : ∀ y, I.Ps y = let z := (N.L0.fch y).getD 0; Z.prv N dX pre Y x enc Fq Mc Ac Rc U (some (if z ≠ 0 ∧ z ≠ 1 then z else z1)) D0
  step : I.s = U.n0
  opens : ∀ ms j, I.opens ms j = ms.findSome? (·.2 j)
  go : ∀ cs, I.go cs → Z.Alive N dX pre Y x enc Fq Mc JR p0 U cs
end MkG
end TowerProofs
