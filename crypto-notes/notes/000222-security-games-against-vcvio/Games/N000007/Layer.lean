import Games.N000007.Scheme
import Games.Rational.Forge
/-! `value` is the standard game. `Games/N000007/Textbook.lean` joins it to the game of the note. -/
open Sylvanite Games.Rational MlDsa MlDsa.Signer
open Problems (Y)
namespace Games.N000007

/-- For every forger with dice, `value` is its success in the EUF-CMA game, or in the strong game, with a uniform random oracle. -/
theorem value_eq {D : Skel.Dist Seed} (h : D.mass = 1) (strong : Bool)
    (B : Bytes → Dice (XQ ⊕ Octets) (SumR (fun _ => Y) fun _ => Bytes) (Octets × Bytes)) :
    let F := (scheme D).layer ([], []) []
    ENNReal.ofReal (value D strong fun pk => ofDice untag (B pk) : ℚ) =
      rom (Sylvanite.unif fun _ => Y) ((if strong then F.suf else F.euf) fun pk => dice (B pk)) true := by
  unfold value
  exact forge_uniform _ _ _ _ FinSum.nodup_univ FinSum.mem_univ (total h) strong B

/-- Hedged and deterministic signing are cases. -/
theorem variants : (Problems.unifT Seed).mass = 1 ∧ (Skel.Dist.pure (fun _ => 0 : Seed)).mass = 1 :=
  ⟨Skel.Dist.mass_unif (univ_ne _ fun _ => 0), E_pure ..⟩

end Games.N000007
