import EKEM.ChosenCiphertexts.Runs
import EKEM.ChosenCiphertexts.Embedding.Definition

/-! # The algorithm `ℬ` (Step 5) -/

noncomputable section
namespace EKEM

def Embedded.source (e : Embedded) : Source := ⟨e.pk, e.C₀, e.C₁⟩

/-- The test for four codes. It makes key number `i` from the upper two and its challenges from the lower two, and
accepts if one of `m` runs of the attacker is interrupted at such a challenge. -/
def test (A : Program Query) (t m : ℕ) {U : ℕ} (i : Fin U) (X : Square) : Law Bool :=
  (randomAdvice U).bind fun a => coin ((embed (a.seed i) X).elim 0 fun e => a.acceptance A t m i e.first e.source)

end EKEM
