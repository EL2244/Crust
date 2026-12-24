import MaskedHiding.SpanStatements
import MaskedHiding.BlockProofDefs
/-! The tests of early_test_failure are those of the early top, on the top's shape. -/
open Finset Classical Module
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding

/-- the top's shape: 2^7 rows, 32 planes, 2^20 slots, 1,024 low and 64 ring places, 14 pins -/
abbrev topShape (Mw I1 I2 Cn Pa Cl : Type) [Fintype Mw] [Fintype I1] [Fintype I2] [Fintype Cn] [Fintype Pa]
    [Fintype Cl] : Shape :=
  { m := 7, w := 32, Mw := Mw, I1 := I1, I2 := I2, Cn := Cn, Sl := Fin 20 → Bool, Lo := Low, Pa := Pa,
    Ri := Fin 6 → Bool, Cl := Cl, Jn := Fin 14 }

theorem tests_agree {E K In Mw I1 I2 Cn Pa Cl : Type} [Field E] [Field K] [Algebra (ZMod 2) E] [Algebra E K]
    [Algebra (ZMod 2) K] [Fintype Mw] [Fintype I1] [Fintype I2] [Fintype Cn] [Fintype Pa] [Fintype Cl]
    (P : Top.Prog (topShape Mw I1 I2 Cn Pa Cl) E K In) (c : Top.Coins (topShape Mw I1 I2 Cn Pa Cl) E K In)
    {t m : ℕ} (ev : Fin t → Top.Pl (topShape Mw I1 I2 Cn Pa Cl) → E) (con : Fin 14 → Fin 2 → E)
    (k : Coins K m) (h1 : c.ws = eqv k.2.1.1) (h2 : c.z = k.2.1.2)
    (h3 : ∀ ρ i, c.X ρ (.inl i) = ringX k.2.2.1.1 ρ i) (h4 : c.σ = k.2.2.2) (h5 : c.zr = k.2.2.1.2)
    (h6 : ∀ j l, c.pw j (.inl l) = pinW (con j) (k.1 j) l) (h7 : ∀ j, c.ηs j = (k.1 j).2.2) :
    Top.Pass P c ev ↔ Pass P.i0 (fun i l => ev i (.inl l)) con k := by
  have e : eqw c.zr = eqv k.2.2.1.2 := funext fun b => by rw [h5]; exact ((eq_is_eq _).1 b).symm
  simp only [Top.Pass, Pass, Top.T1a, Top.T1z, T1, Top.T2, T2, Top.T3, T3, eqSpan, Top.T4, T4, Top.A1, Top.Xf,
    ringA, Sum.elim_inr, e, h1, h2, h3, h4, h6, h7, and_assoc, Function.Surjective, Prod.forall, Prod.mk.injEq,
    funext_iff, mul_comm (ev _ _)]
end MaskedHiding.HidingStatements
