import HashSignerSecurity.ConcreteBound
/-! The digits and the descent of the signer, on the verifier's own definitions at the set WordSigSet.std. -/
namespace WideSignerLink
open TowerField Leaf CompiledCircuits WordSigSet
/-- the 77 digits that the verifier reads from an output o of the hash: 76 from 152 bits, and the slack digit -/
abbrev digits (o : Dg) : Dg := slack 77 84 (cut 77 o)
/-- the verifier accepts an output exactly when its first 76 digits sum to between 81 and 84 -/
theorem slack_iff (o : Dg) : sumOk 84 (digits o) ↔ 81 ≤ tot (cut 77 o) ∧ tot (cut 77 o) ≤ 84 := by
  rw [digits, slack, sumOk, beq_iff_eq, (put_ok (by decide) (cut_low 77 o) _ _).2]
  generalize tot (cut 77 o) = t
  simp only [Nat.toNat_testBit]; omega
/-- Fact 1: of two accepted outputs, if no digit of one exceeds that of the other, then their 152 bits agree -/
theorem digit_incomparable {o o' : Dg} (a : sumOk 84 (digits o)) (b : sumOk 84 (digits o')) (h : ∀ i < 77, digit (digits o') i ≤ digit (digits o) i) : cut 77 o' = cut 77 o :=
  put_inj (cut_low ..) (cut_low ..) (digit_gt (v := 77) (by decide) (put_ok (by decide) (cut_low 77 o') _ _).1 b (Nat.le_of_eq (beq_iff_eq.1 a))
    (List.any_eq_false.2 fun i m e => Nat.not_lt.2 (h i (List.mem_range.1 m)) (of_decide_eq_true e)))
open QuantumVerifier in
/-- Lemma 2': for any hash k, table V and secrets Z, a signature accepted under the top value of the table has a digest y that passes the test, and
    its calls C hold a second preimage (not NoIn), a chain value above the opened one (Edge), or a preimage of each of the 26 selected leaves -/
theorem descent_std (c : Cf) (ctx : Dg) {k V Z C y g} : let S := Set.of c ctx std
    ver c k S (V (QuantumVerifier.top S)) y g → verC c k S y g ⊆ C → zero S y ∧
      (¬ NoIn c S k V Z C ∨ Edge c S k V C ∨ ∀ i < 26, ∃ x, Met c S k V C (.fn (draw S y).1 i 0 (lv 8 (draw S y).2 i)) [x]) := fun h m => by
  have d := descent (V := V) (Z := Z) (fit_std c ctx) h m
  refine ⟨d.2.1, ?_⟩
  by_cases n : NoIn c (Set.of c ctx std) k V Z C; swap; exact .inl n
  by_cases e : Edge c (Set.of c ctx std) k V C; exact .inr (.inl e)
  exact .inr (.inr (d.2.2.2 rfl n e))
end WideSignerLink
#print axioms WideSignerLink.slack_iff
#print axioms WideSignerLink.digit_incomparable
#print axioms WideSignerLink.descent_std
