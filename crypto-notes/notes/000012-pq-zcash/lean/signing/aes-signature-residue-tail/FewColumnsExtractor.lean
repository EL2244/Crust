import InterpolatingExtractor
import Aes256Instance
/-! few_set: rbr_few with the J count, stated with the extractor. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
theorem few_set {S L P ι X Y : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L]
    [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    {n κ a m q η : ℕ} (pb : Pub S L P ι X Y n κ a m q) (l : ℕ) (hx : Function.Injective pb.x) (hh : Function.Injective pb.hp)
    (hq : Fintype.card ι = q + 1) (D : Finset P) (col : P → Fin n → S) (mask : P → Fin η → S) :
    Doomed (pb.proto (fun c : Qry P l => c.1) (fun _ => True) D col mask
      fun g R => ¬ (pb.d < (pass pb.x D col mask g R).card ∧ (∀ w, (extr pb.x D col mask g R w).natDegree ≤ pb.d) ∧
        pb.Rel (extr pb.x D col mask g R)))
      (pb.errs η ((pb.d.choose l : ℚ) / (Fintype.card P).choose l)) :=
  pb.rbr_few (fun A hA => (pr_mono fun _ h => h.2).trans (pr_query l _ A hA)) hx hh hq D col mask _ fun _ _ => id
end AesProofSig
#print axioms AesProofSig.few_set
