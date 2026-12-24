import Ledger.MoveInvariant
import Ledger.LeakTable
/-! What is known and what opens, and the lemma on Leak's states, joined to the simulation games, for all moves. -/
namespace PrunedLedger.LedgerResults
open Hide
variable {P : Params} {U : Nat} {S : Scheme Nat} {N Q Z : Nat}
/-- Off Bad, at every look the tape and the box are those of a state of Leak that meets the lemma on Leak's states; before a Steal,
and with no plan under two names, it is a Log state, for which the statements on what is known and what opens hold.
An adversary that outputs true only when one of these fails wins only through Bad. -/
theorem leak_table_log_state (hP : P.Ok) (hN : 0 < N) (A : Adv U)
    (o : A.Only (fun tr B => ¬ (Reads P S tr B ∧ ReleaseWords P tr B)) []) :
    (∀ ω, prg N true (ideal (play P S A) .init) (Tω ω) ≤ 0) ∧
    (Bounded N Q Z (ideal (play P S A) .init) (fun _ => none) → Counted N Q (ideal (play P S A) .init) (fun _ => none) →
      pr N true (ideal (play P S A) .init) (fun _ => none) ≤ Q * Z / N ∧
      pr N true (real (play P S A)) (fun _ => none) ≤ 2 * Q * Z / N) := by
  have s : ∀ ω n, Fix ω [] [] n → Safe ω (play P S A) [] [] n [] := fun ω n F =>
    play_safe hP (fun rs tr h B σ log I c => c ⟨⟨rs, ω, _, _, _, _, log, I.good.1, I.drawn,
      fun ns => ⟨I.pre ns, I.toLog hP ns⟩, I.release_words_noalias hP, fun ev m => (I.shown ev m).2.1,
      Fits.mono (fun _ _ m => I.good.val m) I.said,
      fun p Y an r => have ⟨e, a, b, _⟩ := I.rel p Y an r
        ⟨e, a, b.A.imp fun _ _ m => I.good.val m, b.pairs.imp fun _ _ m => ⟨I.good.val m.1, I.good.val m.2⟩,
          I.good.val b.cms⟩,
      fun x m => (I.bv x m).imp_right fun g w hw y a b c => I.good.1.not_ans a b c (g w hw),
      fun x m => (I.bs x m).imp (fun ⟨e, a, j, b, c⟩ => ⟨e, a, j, I.good.val b, I.good.val c⟩)
        fun g y a b c => I.good.1.not_ans a b c g⟩, I.release_words hP⟩) o F
  exact ⟨safe_off hN _ s, fun b c => safe_side hN _ b c s⟩
end PrunedLedger.LedgerResults
