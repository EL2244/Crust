import KnowledgeSoundness
import DeepPinRowBounds

/-! A certified parameter set of the deep pin gives round-by-round knowledge soundness, hence state-restoration knowledge error tt·ε for a prover with tt moves. -/
open Polynomial Finset Module
namespace DeepPinKnowledge
open StateRestoration Fold DeepPin
variable {F0 F K K' K0 S G R X ι : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K]
  [Field K'] [Fintype K'] [Algebra F K'] [Field K0] [Fintype K0] [Algebra F K0]
  [CommRing S] [Nontrivial S] [Algebra F S] [Module K S] [Module F0 S] [Algebra F0 K]
  [AddCommGroup G] [Module F G] [Fintype G] [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]

/-- uniform φ, ζ uniform of full degree D', q distinct queries in Dom, any sound middle step -/
theorem row_sr {l1 l2 n L η κ a t0 t D0 σ0 b m q D1 D' : ℕ}
    (row : RowU l1 l2 n L η (κ + 1) a t0 t D0 σ0) (Dom : Finset F)
    (pp : FPar F K K' S R (powersetCard q Dom) b m) (hpos : ∀ Q, pp.pos Q = Q.1)
    (hZ : pp.Zs = Xi F K' D') (hF : Fintype.card F = 2 ^ L) (hG : Fintype.card G = 2 ^ (η * L))
    (hι : Fintype.card ι = n) (hK0 : finrank F K0 = t) (hK' : finrank F K' = D') (hD : D0 ≤ D')
    (hk : κ + 1 = b * (m + 1)) (ht : Gen F pp.t0 D1) (hσ : σ0 < D1)
    (P : Mid F0 K (R → Fin b → S) X) (De : Desc K (R → Fin b → S) F0)
    (Wit : X → (R → Fin b → S) → Prop) {ε : ℚ} (hP : P.Sound Wit ε) (g1 g4 g5 g6 g7 : ℕ)
    (h0 : 0 < xiB (2 ^ L) D') (h1 : 1 / 2 ^ l1 / 2 ^ g1 ≤ ε)
    (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε)
    (h5 : ((2 * m + σ0 : ℕ) : ℚ) / xiB (2 ^ L) D' / 2 ^ g5 ≤ ε) (h6 : 1 / 2 ^ l2 / 2 ^ g6 ≤ ε)
    (h7 : ((a - 1).choose q : ℚ) / Dom.card.choose q / 2 ^ g7 ≤ ε) (tt : ℕ)
    (Ad : Adv [dp G ι pp (fun ω : Xi F K0 t × (R → K0) => ω.1.1) (fun ω => ω.2) κ a P De g1 g4 g5 g6 g7
      fun st good => ¬ good fun π => Wit st (sstar pp.hT pp.t0 π)] tt) : win Ad ≤ tt * ε :=
  sr_sound (le_trans (by positivity) h4) Ad fun T hT => by
    rw [List.mem_singleton.1 hT]
    refine dp_doomed pp _ _ κ a P De Wit hP D1 D' σ0 g1 g4 g5 g6 g7 hk ht hσ
      (fun ζ h => DeepPin.gen_of_minpoly (by rw [hZ] at h; exact (mem_filter.1 h).2)) (row.pinOK hD hF hG hι hK0)
      (fun A hA => by simpa only [hpos] using hQ_lt Dom q a A hA) h1 h4 (gle ?_ h5) h6 h7
    have e := xi_card hK'
    have p : (0 : ℚ) < xiB (2 ^ L) D' := by exact_mod_cast h0
    rw [hF, ← hZ] at e
    gcongr
end DeepPinKnowledge
#print axioms DeepPinKnowledge.row_sr
