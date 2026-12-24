import Vrf.Vole.Padded.Main
import Vrf.Vole.Padded.Counts
/-! # Pins for padded messages: the reduction, its counts and the claim, written out -/
noncomputable section
namespace Vrf.Vole.Padded.Witness
open Classical Common Nizk
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {St W K G Z : Type} {RG : G → Type} {V : Z → Type} (U : Outer R St W K)

/-- The reduction passes queries and side calls on. For a valid request it draws the string and the messages, and asks for that proof. -/
theorem leakingSpelled {P α : Type} (B : Asker RG V St W P α) :
    (U.leaking B = B.via (Q' := Ask G Z (R.St × R.Say) (Bits S.Wit)) (R' := Ask.Reply RG V P) fun
      | .other g => call (Ask.other g)
      | .hash z => call (Ask.hash z)
      | .prove s w => if U.rel s w then sample (U.wit s w) >>= fun y => call (Ask.prove (U.st s, y.2) y.1) else pure none) ∧
    (U.Cuts ↔ ∀ s w, U.rel s w → ∀ y ∈ (U.wit s w).support, U.proj (S.cut y.1) = some (U.secret w) ∧ (Nonempty S.E → S.cut y.1 ≠ 0)) ∧
    (∀ q n, B.Fits q n → (U.leaking B).Fits q n) ∧ ∀ (o : G → Bool) k, Law.Calls (fun | .other g => o g | _ => false) B k →
      Law.Calls (fun | .other g => o g | _ => false) (U.leaking B) k :=
  ⟨rfl, .rfl, (leakingFits S R St W K G P α Z RG V U B).1, (leakingFits S R St W K G P α Z RG V U B).2⟩
/-- In each environment the gap of an adversary is at most the gap of its reduction, with no further term. -/
theorem paddedSpelled (O : Ops R Z V) (F : Faker O) (once : Prop) (t : ℕ) (a : ¬ once) (b : Function.Injective U.st) (c : U.Honest)
    (d : U.Padded) (e : U.Cuts) (E : Env (G ⊕ Z) (Two RG V)) (B : Asker RG V St W (Proof O) Prop) :
    (O.system F U once t).slack E B ≤ (O.system F (Outer.leak R).hiding once t).slack E (U.leaking B) :=
  (paddedHides S R Z V O F St W K U once t a b c d e).1 G RG E B
end Vrf.Vole.Padded.Witness
