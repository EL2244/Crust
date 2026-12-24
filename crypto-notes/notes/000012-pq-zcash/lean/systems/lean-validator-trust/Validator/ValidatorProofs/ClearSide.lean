import Validator.ValidatorProofs.LedgerAccepts
/-! The clear side: unspent coins, all mints, less all that left the pool, are covered by the subsidy. -/
namespace ByteValidator.ExecLedger
theorem split_sum (d n : ℕ) : ∀ l : List Mint, ((l.filter (·.t + d < n)).map (·.v)).sum + ((l.filter (n ≤ ·.t + d)).map (·.v)).sum = (l.map (·.v)).sum
  | [] => rfl
  | m :: l => by
    have := split_sum d n l
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
end ByteValidator.ExecLedger
namespace ByteValidator
/-- **The clear side.** -/
theorem ledgerV_backed {c net g bs s ks} (h : ledgerV c net g bs = some (s, ks)) : ∃ ch ∈ parse c bs, ∃ u ∈ ch.purse,
    u + ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ) ≤ ∑ i ∈ Finset.range bs.length, (c.br i).sub := by
  obtain ⟨-, ch, x, n, I, -⟩ := ExecLedger.all_ok h
  obtain ⟨⟨m, w, y⟩, z⟩ := I.purse
  refine ⟨ch, x, s.purse.2, Option.bind_eq_some_iff.2 ⟨m, w, congrArg some y.2.2.2.symm⟩, ?_⟩
  have := ExecLedger.split_sum c.delay ch.len ch.mints
  rw [n] at z
  rw [Chain.pool]; omega
end ByteValidator
#print axioms ByteValidator.ledgerV_backed
