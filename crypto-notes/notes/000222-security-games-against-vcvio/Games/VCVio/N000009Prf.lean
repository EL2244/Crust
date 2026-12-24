import Games.Layer.Rolled
import Games.VCVio.Keyed
import Games.VCVio.N000009
/-! `prfAdv` of note 000009 against VCVio's two experiments for a PRF. -/
open OracleComp Sylvanite References.Oracle OneRound PRFScheme Classical
namespace Games.VCVio.N000009
variable {X R Key In V : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype R] [Nonempty R]
  [Fintype Key] [Nonempty Key] [Fintype In] [Fintype V] [Nonempty V] [SampleableType V] (B : R → Alg (Both Y fun _ : In => V) Bool)

/-- It is their distance, each averaged over the random oracle, for distinguishers of VCVio that act as the note's with the oracle inside. -/
theorem prf_eq [i : DecidableEq In] (F : Key → In → Alg Y V) (B' : Oracle Y → PRFAdversary In V)
    (h : ∀ O, Same (comp (R := fun _ => V) fair (B' O)) (Games.N000009.inside B O)) : prfAdv F B =
    (adv ((PMF.uniformOfFintype (Oracle Y)).bind fun O => lawOf (prfRealExp ⟨anyOf Key, fun k x => (F k x).run O⟩ (B' O)))
      ((PMF.uniformOfFintype (Oracle Y)).bind fun O => lawOf (prfIdealExp (B' O)))).toReal := by
  obtain rfl : i = fun _ _ => propDecidable _ := Subsingleton.elim ..
  simp only [Games.N000009.prf_eq, prfReal_eq, @prfIdeal_eq _ _ (_), dice_toDice, law_uniform, prfReal, prfIdeal, (h _).eval, @Same.rom _ _ _ (_) _ _ (h _)]

omit [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype In] [Fintype V] [Nonempty V] [SampleableType V] in
/-- Each distinguisher of the note has them. -/
theorem prf_exists (O) : ∃ B' : PRFAdversary In V, Same (comp (R := fun _ => V) fair B') (Games.N000009.inside B O) :=
  let ⟨d, h⟩ : Rolls (Games.N000009.inside B O) := .sample (.unif R) fun _ => (Rolls.dice _).subst (by rintro (x | x); exacts [.pure _, .query x .pure])
  ⟨ofDice d, comp_ofDice d ▸ h⟩

end Games.VCVio.N000009
