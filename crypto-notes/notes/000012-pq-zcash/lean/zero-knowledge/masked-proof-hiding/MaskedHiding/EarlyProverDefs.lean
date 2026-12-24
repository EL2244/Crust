import MaskedHiding.BlockProofDefs
/-! The early prover in rounds, with upper levels.  Definitions only. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
namespace Top
variable {s : Shape} {E K In : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
  [Algebra (ZMod 2) K] (P : Prog s E K In)

/-- the word sent for c₂: `none` is the prover, `some z°` is P*(z°) -/
def cw (c : Coins s E K In) (md : Option K) (u : In) (x : Mask s E K) : K :=
  md.elim (c2 P c u x) (c2star P c u x)

/-- The view with the parts of later stages set to 0.  Stage 0: nothing.  1: padded words, R_j, π[j].
2: also (a, b).  3: also S.  4: also c₀, c₂.  5: also D'' and the opened columns. -/
def cut {T : Type} (k : ℕ) (v : Vw s E K T) : Vw s E K T :=
  match k with
  | 0 => 0
  | 1 => (((v.1.1.1, 0, 0, v.1.1.2.2.2), 0, 0, v.1.2.2.2), (v.2.1.1, 0), 0)
  | 2 => (((v.1.1.1, v.1.1.2.1, 0, v.1.1.2.2.2), 0, 0, v.1.2.2.2), (v.2.1.1, 0), 0)
  | 3 => ((v.1.1, 0, 0, v.1.2.2.2), (v.2.1.1, 0), 0)
  | 4 => ((v.1.1, v.1.2.1, 0, v.1.2.2.2), v.2.1, 0)
  | _ => v

/-- the tests made before the first word of stage k; ev lists the points drawn so far -/
def Test {T : Type} (k : ℕ) (c : Coins s E K In) (ev : T → Pl s → E) : Prop :=
  (1 ≤ k → T4 c ev) ∧ (2 ≤ k → T1a P c) ∧ (3 ≤ k → TX c) ∧ (4 ≤ k → T2 c ∧ T3 c) ∧ (5 ≤ k → T1z c)

/-- The early prover.  A prefix of coins fixes a stage, coin data (later coins filled in any way) and
the distinct points drawn so far (none before the second root).  The real messages so far, words and
roots of the upper levels among them, are a function `rd` of the cut view. -/
structure Early (C Msg : Type) where
  stage : List C → ℕ
  co : List C → Coins s E K In
  Pt : List C → Type
  fin : ∀ c, Finite (Pt c)
  ev : ∀ c, Pt c → Pl s → E
  Ps : List C → Prop
  tests : ∀ c, Ps c → Test P (stage c) (co c) (ev c)
  msg : Option K → In → Mask s E K → List C → Msg
  rd : ∀ c, Vw s E K (Pt c) → List Msg
  reads : ∀ md u x c, Ps c →
    msgs (msg md u x) c = rd c (cut (stage c) (view P (co c) (ev c) u x (cw P (co c) md u x)))

/-! The real rounds from c₀ on, written out: all words up to d', the coin z, r - 1 messages of the
upper levels, then the last one with the opened columns at points drawn by the coins. -/
structure Upper (M T : Type) where
  r : ℕ
  up : List K → Pub s K → (Pl s → K) → M                 -- reads coins, words (so A'') and D''
  pts : List K → T → Pl s → E
  last : List K → Pub s K → (Pl s → K) → (Ro s → T → E) → (T → K) → M

variable (s K) in
abbrev Words := ((Pub s K × K × K) × (s.Jn → K × (Fin s.m → K))) × (s.Jn → K)
/-- z is the first coin -/
def zOf (cs : List K) : K := cs.getLast?.getD 0
variable {M T : Type} (U : Upper (s := s) (E := E) (K := K) M T) (c : Coins s E K In)
def Upper.msg (md : Option K) (u : In) (x : Mask s E K) (cs : List K) : Words s K ⊕ M :=
  if cs = [] then .inl (((pub P c u x, c0 P c u x, cw P c md u x), pins P c u x), d1 P c u x)
  else if cs.length < U.r then .inr (U.up cs (pub P c u x) (D2 P c u x (zOf cs)))
  else .inr (U.last cs (pub P c u x) (D2 P c u x (zOf cs)) (opn (U.pts cs) (tab P u x))
    (opnK (U.pts cs) (piR x)))
/-- the early tests from z on; repeated points count once -/
def Upper.Ps (cs : List K) : Prop := cs.length ≤ U.r ∧ (cs ≠ [] → zOf cs ≠ 0 ∧ zOf cs ≠ 1) ∧
  (cs.length = U.r → T4 c fun t : Set.range (U.pts cs) => t.1)
end Top
end MaskedHiding
