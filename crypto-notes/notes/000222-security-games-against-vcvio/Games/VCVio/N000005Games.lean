import Games.Layer.Guess
import Games.VCVio.Dice
import References.Prf
import References.Lwe
/-! The two assumptions of note 000005 for adversaries with arbitrary coins. Fixing the coins gives adversaries of VCVio that do at least as well. -/
open OracleComp OracleSpec Sylvanite Matrix Sylvanite.Privacy PRFScheme References.Oracle
namespace Games.VCVio.N000005

/-- For every `B` with `n` queries, some choice of its coins gives an adversary of VCVio with `n` queries and at least the advantage
`prfAdv P B`. The coins are advice. -/
theorem prf_le (P : Params) [SampleableType P.Mu] (B : Comp P.F (fun _ => P.F) Bool) (n : ℕ) (hB : B.QBound n) :
    ∃ A : PRFAdversary P.F P.F, Fix B (toDice (R := fun _ => P.F) A) ∧ A.IsQueryBound n (fun t b => Sum.elim (fun _ => 0) (fun _ => 1) t ≤ b)
        (fun t b => b - Sum.elim (fun _ => 0) (fun _ => 1) t) ∧
      (prfAdv P B).toReal ≤ (prfRealExp ⟨anyOf P.F, fun k a => P.chi (k + a)⟩ A).boolDistAdvantage
        (prfIdealExp (References.Prf.through (M := P.Mu) Subtype.val A)) := by
  obtain ⟨d, hd, le⟩ := exists_fix_eval (fun _ => ()) (fun (g : P.F → P.F) => g) (fun _ => B)
    ((PMF.uniformOfFintype P.F).map fun k a => P.chi (k + a)) ((PMF.uniformOfFintype (P.F → P.Mu)).map fun f a => (f a : P.F))
  have e : toComp (ofDice (d ())) = dice (d ()) := by rw [← comp_fair, ← dice_toDice, toDice_ofDice]
  refine ⟨ofDice (d ()), (toDice_ofDice (d ())).symm ▸ hd (), (cost_iff (R := fun _ => P.F) _ _ _).2 (e ▸ (hd ()).cost hB), ?_⟩
  erw [← References.Prf.prf_eq, e]
  simp only [PMF.bind_map] at le
  exact ENNReal.toReal_mono (adv_ne_top _ _) le

/-- A distinguisher that draws coins from any law and then applies `B`: for one value of the coins, `B` has at least the same advantage in
VCVio's experiment. -/
theorem mlwe_le (P : Params) (η : PMF P.Rz) (ι : Type) [Fintype ι] [DecidableEq ι]
    (sA : ProbComp (Matrix ι (Fin P.n) P.Rq)) (sS : ProbComp (Fin P.n → P.Rz)) (sE : ProbComp (ι → P.Rz)) (sU : ProbComp (ι → P.Rq))
    (hA : lawOf sA = PMF.uniformOfFintype _) (hS : lawOf sS = piPMF fun _ => η) (hE : lawOf sE = piPMF fun _ => η)
    (hU : lawOf sU = PMF.uniformOfFintype _) {Ω : Type} (coins : PMF Ω) (B : Ω → Matrix ι (Fin P.n) P.Rq × (ι → P.Rq) → Bool) :
    ∃ ω, (mlweAdv P η ι fun A b => coins.map fun ω => B ω (A, b)).toReal ≤
      NoisyLearning.advantage ⟨sA, sS, (P.red ∘ ·) <$> sE, fun s A => A *ᵥ (P.red ∘ s), sU⟩ fun x => pure (B ω x) := by
  simp only [References.Lwe.mlwe_eq P η ι sA sS sE sU hA hS hE hU, mlweAdv, lawOf, liftM_pure]
  obtain ⟨ω, h⟩ := exists_coin_adv coins
    (fun ω => (PMF.uniformOfFintype _).bind fun A => (piPMF fun _ => η).bind fun s =>
      (piPMF fun _ => η).bind fun e => PMF.pure (B ω (A, A *ᵥ (P.red ∘ s) + P.red ∘ e)))
    fun ω => (PMF.uniformOfFintype _).bind fun A => (PMF.uniformOfFintype _).bind fun b => PMF.pure (B ω (A, b))
  refine ⟨ω, ENNReal.toReal_mono (adv_ne_top _ _) (le_of_eq_of_le ?_ h)⟩
  simp only [PMF.bind_comm coins]; rfl

end Games.VCVio.N000005
