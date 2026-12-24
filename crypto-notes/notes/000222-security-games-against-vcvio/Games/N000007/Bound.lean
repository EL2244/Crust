import Solution
import Games.N000007.Textbook
/-! The classical bound of note 000007 for the standard game. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer MlDsa.Processor
open OnProgram (entry)
open Problems (Y)

/-- Every forger with dice that asks at most `q` hashes and `n` signatures, on messages of at most 2^31 bytes, wins the standard game
with at most the chance that the note's reductions solve MLWE, SelfTargetMSIS and (strong) MSIS, and two terms in the queries. -/
theorem value_le (X) (hX : Plays (signer entry) entry X) (i H) (hH : Shell.Ok (signer entry i) entry H) (quick strong : Bool)
    (D : Skel.Dist Seed) (B : Bytes → Faest.Prog ⟨XQ ⊕ Octets, Answer XQ Y Octets Bytes⟩ (Octets × Bytes)) (q n : Nat)
    (hq : ∀ pk, (B pk).AtMost Sum.isLeft q) (hn : ∀ pk, (B pk).AtMost Sum.isRight n)
    (hl : ∀ pk, (B pk).AtMost (Sum.elim (fun _ => false) fun M => 2 ^ 31 < M.length) 0) :
    let A := Textbook.plays (i, H) quick fun pk => draws D (ofDice untag (B pk))
    let R := reduceM entry (binShows entry) A 0
    let c := all q 1 n
    value D strong (fun pk => ofDice untag (B pk)) ≤ R.adv strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 510 ∧
      ∀ sb M t, Budget (fun _ => 1) (R.solve sb M t) c := by
  intro A R c
  have budget : ∀ (w : XQ ⊕ Octets → Bool) (w' : XQ ⊕ Octets × Seed → Nat) k pk, (∀ x, w' x = (w (x.map id Prod.fst)).toNat) →
      (B pk).AtMost w k → Budget w' (draws D (ofDice untag (B pk))) k := fun w w' k pk e h =>
    funext e ▸ draws_budget D _ _ _ (ofDice_atMost untag w _ _ h)
  obtain ⟨a, b, c', d, e⟩ := Proved.textbook X hX i H hH strong quick (fun pk => draws D (ofDice untag (B pk))) q n fun pk =>
    ⟨budget _ _ _ _ (by rintro (_ | _) <;> rfl) (hq pk), budget _ _ _ _ (by rintro (_ | _) <;> rfl) (hn pk),
      budget _ _ _ _ (by
        rintro (_ | m)
        · rfl
        · by_cases h : m.1.length ≤ 2 ^ 31
          · simp only [Textbook.long, Sum.elim_inr, Sum.map_inr, if_pos h, decide_eq_false (Nat.not_lt.2 h), Bool.toNat_false]
          · simp only [Textbook.long, Sum.elim_inr, Sum.map_inr, if_neg h, decide_eq_true (Nat.not_le.1 h), Bool.toNat_true]) (hl pk)⟩
  obtain ⟨f, g⟩ := Proved.unforgeable X hX strong A q 1 n b c' d e
  rw [textbook_eq] at a
  exact ⟨Rat.le_trans a (Rat.le_trans f (Skel.le_of_eq' (Rat.add_zero _))), g 0⟩

end Games.N000007
