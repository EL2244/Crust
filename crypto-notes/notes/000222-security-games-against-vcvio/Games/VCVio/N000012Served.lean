import Games.N000012.Served
import Games.VCVio.Rolled
/-! Note 000012: the schemes of the hash signers are schemes of VCVio. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.N000012 HashSigs Classical BigOperators
namespace Games.VCVio.N000012

/-- A scheme given by functions of a finite oracle is a scheme of VCVio. -/
theorem exists_computes {Q T U K O M S : Type} {R : Q → Type} [Fintype Q] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype T]
    [Nonempty T] [Fintype U] [Nonempty K] (F : Functions R T U K O M S) {μ : PMF O} (h : Rolled μ) :
    ∃ X : SignatureAlg (OracleComp (unifSpec + hs R)) M (U → K) T (Option S), F.Computes μ (scheme fair X) := by
  obtain ⟨Y, hY, r⟩ := F.exists_computes h
  obtain ⟨X, hX⟩ := exists_alg r
  exact ⟨X, fun f => (hX.keygen.eval f).trans (hY.keygen f), fun f t m => ((hX.sign _ _ _).eval f).trans (hY.sign f t m),
    fun f pk m s => ((hX.verify _ _ _).eval f).trans (hY.verify f pk m s)⟩

end Games.VCVio.N000012
