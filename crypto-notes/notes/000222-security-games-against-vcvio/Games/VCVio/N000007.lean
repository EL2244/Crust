import Games.N000007.Bound
import Games.VCVio.Rational
/-! `value`, which is the textbook game of note 000007 (`textbook_eq`) and has its bound (`value_le`), in VCVio's terms. -/
open OracleComp OracleSpec References.Oracle Games.Rational MlDsa MlDsa.Signer
open Problems (Y)
namespace Games.N000007
variable {D : Skel.Dist Seed} (h : D.mass = 1)
include h

/-- VCVio's EUF-CMA advantage against ML-DSA in the random oracle model is `value`, for every adversary of VCVio. -/
theorem value_ofVCVio (A : ((scheme D).alg ([], []) []).unforgeableAdv) :
    A.advantage (romRuntime XQ Y) = .ofReal (value D false fun pk => ofDice untag (VCVio.forger (A.main pk)) : ℚ) := by
  unfold value
  exact euf_ofVCVio _ _ _ _ FinSum.nodup_univ FinSum.mem_univ (total h) A

/-- The same for SUF-CMA. -/
theorem strong_ofVCVio (A : ((scheme D).alg ([], []) []).strongUnforgeableAdv) :
    A.advantage (romRuntime XQ Y) = .ofReal (value D true fun pk => ofDice untag (VCVio.forger (A.main pk)) : ℚ) := by
  unfold value
  exact suf_ofVCVio _ _ _ _ FinSum.nodup_univ FinSum.mem_univ (total h) A

open MlDsa.Processor Classical in
/-- The classical bound of the note holds for VCVio's advantage, for at most `q` hashes and `n` signatures on messages of at most 2^31 bytes. -/
theorem bound_ofVCVio (X) (hX : Plays (signer OnProgram.entry) OnProgram.entry X) (i H) (hH : Shell.Ok (signer OnProgram.entry i) OnProgram.entry H)
    (quick : Bool) (A : ((scheme D).alg ([], []) []).strongUnforgeableAdv) (q n : ℕ)
    (hA : ∀ pk, (A.main pk).IsQueryBoundP (· matches .inl (.inr _)) q ∧ (A.main pk).IsQueryBoundP (· matches .inr _) n ∧
      (A.main pk).IsQueryBoundP (·.elim (fun _ => False) fun M => 2 ^ 31 < M.length) 0) :
    let R := reduceM OnProgram.entry (binShows OnProgram.entry) (Textbook.plays (i, H) quick fun pk => draws D (ofDice untag (VCVio.forger (A.main pk)))) 0
    let ε : ℚ := all q 1 n / 2 ^ 255 + all q 1 n ^ 2 / 2 ^ 510
    A.toUnforgeableAdv.advantage (romRuntime XQ Y) ≤ .ofReal (R.adv false + ε : ℚ) ∧ A.advantage (romRuntime XQ Y) ≤ .ofReal (R.adv true + ε : ℚ) := by
  intro R ε
  have le strong := (value_le X hX i H hH quick strong D (fun pk => VCVio.forger (A.main pk)) q n
    (fun pk => (VCVio.atMost_iff _ _ (by simp) (by simp) (by simp) ..).1 (hA pk).1)
    (fun pk => (VCVio.atMost_iff _ _ (by simp) (by simp) (by simp) ..).1 (hA pk).2.1)
    fun pk => (VCVio.atMost_iff _ _ (by simp) (by simp) (by simp) ..).1 (hA pk).2.2).1
  rw [value_ofVCVio h, strong_ofVCVio h]
  constructor <;> exact ENNReal.ofReal_le_ofReal (Rat.cast_le.2 ((le _).trans_eq (add_assoc ..)))

end Games.N000007
