import Games.N000007.Layer
import Games.N000007.Leaky
import Games.N000007.OverSponge
import Games.N000007.SpongeLayer
/-! The two steps of the links for the leaky signer and the permutation, joined. -/
open Sylvanite Games.Rational MlDsa MlDsa.Signer MlDsa.Sponge MlDsa.Processor Classical
open Problems (Y)
namespace Games.N000007
variable {D : Skel.Dist Seed} (h : D.mass = 1) (quick strong : Bool)

include h in
/-- A forger with dice in the standard game wins at least as often against the signer that shows rejected attempts. -/
theorem leaky_standard (B : Bytes → Dice (XQ ⊕ Octets) (SumR (fun _ => Y) fun _ => Bytes) (Octets × Bytes)) (q n : ℕ)
    (hq : ∀ pk, (B pk).AtMost Sum.isLeft q) (hn : ∀ pk, (B pk).AtMost Sum.isRight n)
    (hl : ∀ pk, (B pk).AtMost (Sum.elim (fun _ => false) fun M => 2 ^ 31 < M.length) 0) :
    rom (Sylvanite.unif fun _ => Y) ((if strong then ((scheme D).layer ([], []) []).suf else ((scheme D).layer ([], []) []).euf)
      fun pk => dice (B pk)) true ≤
      .ofReal (succ (fun _ => Leaky.exec) strong (Textbook.plays () quick fun pk => draws D (ofDice untag (B pk))) : ℚ) :=
  (value_eq h strong B).ge.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 (leaky_contains quick strong D B q n hq hn hl).1))

include h in
/-- The same against each binary over a uniform permutation. -/
theorem perm_standard {x : Bool × Shell Entry} (ok : x.2.Ok (signer OnProgram.entry x.1) OnProgram.entry)
    (B : Bytes → Dice (Octets ⊕ PQ) (Answer Octets Bytes PQ St) (Octets × Bytes))
    (hl : ∀ pk, (B pk).AtMost (Sum.elim (fun M : Octets => decide (2 ^ 31 < M.length)) fun _ => false) 0) :
    ((PMF.uniformOfFintype (Equiv.Perm St)).bind (standard D strong B)) true ≤
      .ofReal (Sponge.wins (fun π w c => step (resultsOn (signer OnProgram.entry) OnProgram.entry OnBinary.place π c.2) w c.1) {} (won strong)
        (onCalls x quick D fun pk => ofDice untag (B pk)) : ℚ) := by
  refine le_trans (by convert (valueP_eq strong B h).ge) (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 (valueP_le quick D ok strong _ fun pk => ?_)))
  convert ofDice_atMost untag _ _ _ (hl pk) with q
  rcases q with M | _
  · simp only [Sum.elim_inl]
    split <;> rename_i c
    exacts [by rw [decide_eq_false (Nat.not_lt.2 c)]; rfl, by rw [decide_eq_true (Nat.not_le.1 c)]; rfl]
  · rfl

end Games.N000007
