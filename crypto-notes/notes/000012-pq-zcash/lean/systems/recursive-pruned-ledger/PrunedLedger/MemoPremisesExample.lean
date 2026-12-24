import PrunedLedger.SmallAdversaryCounts
namespace PrunedLedger.LedgerResults
open Hide MemoHops
/-- All premises of enc_memo_closed but δ, εi, εa hold for a paired plan and entry (other account, key, value, text),
for any KEM and word size. -/
theorem enc_memo_example (Q : M.Kem) (J) (w : Nat) : (∀ ke, (small ke).Cn 1) ∧
    (∀ t ke, (ledger rows (toy .Q 2) Q (2 ^ w) 3 small t ke).Wr (2 ^ w) 1 600020 0) ∧
    (∀ t ω, (world Q J (ledger rows (toy .Q 2) Q (2 ^ w) 3 small t) ω).Once 2 []) ∧
    ∀ t ke o τ, let g := ideal (play rows (toy .Q 2) (((small ke).fix Q o [] τ).side rows t)) .init
      Bounded (2 ^ w) 100000 100000 g (fun _ => none) ∧ Counted (2 ^ w) 100000 g fun _ => none :=
  ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun t ke => (small_gd Q (by positivity) t ke).1,
    fun t _ => (small_gd Q (by positivity) t _).2 _ _ _, fun t ke o τ => small_bounded _ _ (small_sm Q t ke o τ)⟩
end PrunedLedger.LedgerResults
