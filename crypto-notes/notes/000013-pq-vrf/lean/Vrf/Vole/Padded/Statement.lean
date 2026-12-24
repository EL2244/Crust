import Vrf.Vole.Statement.System
/-! # Padded messages show nothing

Theorem 3 of designs/d-symmetric/proofs.md is stated for a simulator that is handed the prover's further messages. If these
are padded, the simulator makes them alone. -/
noncomputable section
namespace Vrf.Vole
open Classical Common
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {St W K : Type}

/-- The further messages at a list of challenges, under uniform pads. -/
def Rel.heard (R : Rel S.K S.Wit S.Pad) (μ : PMF R.Say) (l : List R.Ch) : PMF (R.M0 × List (R.Ch × R.Msg)) :=
  μ.bind fun y => (unif (S.Pad → S.K)).map fun u => (y.1, R.said (y.2 u) l)
/-- At each list of challenges, the prover's messages have the law of the simulator's. -/
def Outer.Padded (U : Outer R St W K) : Prop := ∀ s w, U.rel s w → ∀ l : List R.Ch, l.length = R.more + 1 →
  R.heard ((U.wit s w).map Prod.snd) l = R.heard (U.fake s) l
/-- A right guess at the cut string is a right guess at the secret, and the labels of a product differ. -/
def Outer.Cuts (U : Outer R St W K) : Prop := ∀ s w, U.rel s w → ∀ y ∈ (U.wit s w).support,
  U.proj (S.cut y.1) = some (U.secret w) ∧ (Nonempty S.E → S.cut y.1 ≠ 0)
/-- The adversary for the form that is handed the messages: it draws the string and the messages itself. -/
def Outer.leaking {G P α Z : Type} {RG : G → Type} {V : Z → Type} (U : Outer R St W K) (B : Nizk.Asker RG V St W P α) :
    Nizk.Asker RG V (R.St × R.Say) (Bits S.Wit) P α := B.via fun
  | .other g => call (Nizk.Ask.other g)
  | .hash z => call (Nizk.Ask.hash z)
  | .prove s w => if U.rel s w then do let y ← sample (U.wit s w); call (Nizk.Ask.prove (U.st s, y.2) y.1) else pure none
/-- **With fresh coins, padded messages cost nothing,** in any environment. -/
def PaddedHides : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z : Type) (V : Z → Type) (O : Ops R Z V) (F : Faker O)
  (St W K : Type) (U : Outer R St W K) (once : Prop) (t : ℕ), ¬ once → Function.Injective U.st → U.Honest → U.Padded → U.Cuts →
  (∀ (G : Type) (RG : G → Type) (E : Env (G ⊕ Z) (Two RG V)) (B : Nizk.Asker RG V St W (Proof O) Prop),
    (O.system F U once t).slack E B ≤ (O.system F (Outer.leak R).hiding once t).slack E (U.leaking B)) ∧
  ∀ ν ε, (O.system F (Outer.leak R).hiding once t).Hides ν ε → (O.system F U once t).Hides ν ε
end Vrf.Vole
