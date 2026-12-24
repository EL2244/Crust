import Games.Layer.Cpa
import Games.VCVio.Cca
import VCVio.CryptoFoundations.AsymmEncAlg.INDCPA.OneTime
/-! `Cipher.cpa` is VCVio's one-time IND-CPA experiment. -/
open OracleComp OracleSpec Sylvanite References.Oracle
namespace Games.VCVio
variable {Q M PK SK C : Type} {R : Q → Type} (X : AsymmEncAlg (OracleComp (unifSpec + hs R)) M PK SK C)
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ t : (hs R).Domain, SampleableType ((hs R).Range t)]

/-- In the random oracle model, VCVio's advantage is the distance between the two values of the bit. -/
theorem cpa_rom (A : X.IND_CPA_Adv) :
    let world := fun b => rom (unif R) ((cipher X).cpa (fun pk => comp fair (A.chooseMessages pk)) (fun t c => comp fair (A.distinguish t c)) b) true
    AsymmEncAlg.IND_CPA_OneTime_biasAdvantage X (stateful (hs R).randomOracle ∅) A = |(world true).toReal - (world false).toReal| := by
  intro world
  let W := fun b => rom (unif R) ((cipher X).cpa (fun pk => comp fair (A.chooseMessages pk)) (fun t c => comp fair (A.distinguish t c)) b)
  have r : ∀ (c : OracleComp (unifSpec + hs R) Bool) x, (stateful (hs R).randomOracle ∅).evalDist c {x} = rom (unif R) (comp fair c) x :=
    fun c x => by
      have h := congrArg (PMF.map Prod.fst) (ro_agrees c [])
      rw [PMF.map_comp, ← law_map] at h
      rw [comp_fair, rom]
      exact (evalDist_apply_singleton _ _).trans <| (pr_law _ _).trans (congrArg (· x) h)
  have u : lawOf ($ᵗ Bool) = PMF.uniformOfFintype Bool := by ext x; rw [← pr_law]; simp
  have g : ∀ x, AsymmEncAlg.IND_CPA_OneTime_Game A (stateful (hs R).randomOracle ∅) {x} =
      ((PMF.uniformOfFintype Bool).bind fun b => (W b).map (b == ·)) x := fun x => by
    rw [AsymmEncAlg.IND_CPA_OneTime_Game, r]
    refine congrArg (fun p : PMF Bool => p x) ?_
    simp only [W, rom, Cipher.cpa, comp_bind, run_bind, PMF.map_bind]
    erw [run_lift, u, PMF.bind_map]
    congr; funext b
    simp only [Function.comp]
    congr; funext k; congr; funext o; congr; funext c
    simp [comp, Comp.run, Function.comp_def, ← PMF.bind_pure_comp]
  have t : ∀ b, (W b false).toReal = 1 - (W b true).toReal := fun b => by
    have := congrArg ENNReal.toReal ((tsum_fintype _).symm.trans (W b).tsum_coe)
    rw [Fintype.sum_bool, ENNReal.toReal_add ((W b).apply_ne_top _) ((W b).apply_ne_top _), ENNReal.toReal_one] at this
    linarith
  rw [AsymmEncAlg.IND_CPA_OneTime_biasAdvantage, MeasureTheory.Measure.boolBias, g, g]
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply]
  simp [ENNReal.toReal_add, ENNReal.mul_ne_top, PMF.apply_ne_top, t]
  congr 1; ring

end Games.VCVio
