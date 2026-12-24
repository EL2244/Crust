import PrunedLedger.SweepDefaults
import PrunedLedger.PaidPlaces
import PrunedLedger.ThresholdPayToy
/-! Payment plans. H is any function; in spendable_first, ps is any list of payees whose coins ξ differ. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) {S : Scheme Nat}
/-- every place of a witnessed chain, and the next empty block, ends a witnessed chain -/
theorem spendable_place_form (ch rest : WChain) (b b' : List WForm) :
    (M.Wd T H (ch ++ (b ++ b') :: rest) → M.Wd T H (ch ++ [b])) ∧ (M.Wd T H ch → M.Wd T H (ch ++ [[]])) :=
  ⟨M.Wd.place, M.Wd.empty⟩
/-- if the coins ξ differ, the first payee that gives a note is its own -/
theorem spendable_first (ps : List Pay) (par ψ) (y) (m : y ∈ ps) (n : (ps.map (·.ξ)).Nodup) :
    UpTo H (ps.flatMap fun y => let a := [y.ξ, y.fp H par, y.v, M.G H 10 [y.text], y.hr H]; [(.memo, 9 :: a), (.memo, [11, M.G H 9 a, ψ])])
      (ps.find? (·.note H par ψ = y.note H par ψ) = some y) := upTo_iff.2 fun c => by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun u : Pay =>
    u.note H par ψ = y.note H par ψ)).2 ⟨y, m, decide_eq_true rfl⟩)
  have k := List.mem_of_find?_eq_some hu; have e := List.find?_some hu
  have a := c.1 _ (List.mem_flatMap.2 ⟨u, k, .tail _ (.head _)⟩) _ (List.mem_flatMap.2 ⟨y, m, .tail _ (.head _)⟩)
    (congrArg Note.rcm (of_decide_eq_true e))
  have b := c.1 _ (List.mem_flatMap.2 ⟨u, k, .head _⟩) _ (List.mem_flatMap.2 ⟨y, m, .head _⟩) (congrArg (·.2.getD 1 0) a)
  rw [hu, List.inj_on_of_nodup_map n k m (congrArg (·.2.getD 1 0) b)]
theorem spendable_seeds (kind lab x) : (seedSigner H kind lab x).key H S = pairOf H S x.2.1 kind lab := rfl
/-- the premises are met under each file; two members with one twice do not pass -/
theorem spendable_example (f) : open ToyQuorumPay in let T := ToyQuorumPay.T f; let H := ToySizeRuns.H; let S := ToySizeRuns.S; let G := ToyQuorumPay.G
    (T.Ok ∧ T.Sound ∧ (J f [3, 0, 1]).Answered T H G) ∧ (O f [3, 0, 1]).Ok T H S ToyQuorumPay.Q ∧ M.Wd T H (ch ++ [[]]) ∧ Sized T ch.pub ∧
    (J f [3, 0, 1]).Due T H ch [] 4 1 ∧ (J f [3, 0, 1]).Young T H ch.pub 4 ∧
    ¬ LinkedOwners.Files T H S G ((J f [3, 0, 3]).eff T H) ((J f [3, 0, 3]).ev T H S G) := ToyQuorumPay.good f
/-- the premise on tokens is met under Eo by a signer that refuses some label -/
theorem spendable_refusing_signer : open ToyQuorumPay in
    ¬ G'.Correct ToySizeRuns.H ∧ (J .Eo [3, 0, 1]).Answered (ToyQuorumPay.T .Eo) ToySizeRuns.H G' := ToyQuorumPay.refusing
include hT
theorem spendable_window (c : Chain) (g : 56 < T.P.E - T.P.L) (tip) (t : 18 ≤ tip) : let ℓ := 8 * ((tip - 10) / 8)
    (40 ≤ ℓ + 56 + 1 - tip ∧ ℓ + 56 + 1 - tip ≤ 47) ∧ ∀ h, tip ≤ h → h ≤ ℓ + 56 →
      (ℓ ≤ h ∧ h < (ep T.P ℓ + 2) * T.P.E) ∧ ∃ ls, ls.length ≤ 1 ∧ Lifts T H (an T H c ℓ) ls (an T H c (16 * (h / 16))) :=
  ⟨by omega, fun _ => defaults hT c g t⟩
end PrunedLedger.LedgerResults
