import Validator.ValidatorProofs.ClearSide
/-! Words of blocks, subsidy, cap. -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Finset
namespace ByteValidator.ExecLedger
variable (c : Cfg)
theorem br_in (t) : c.br t ∈ c.b0 :: c.brs := List.mem_cons.2 ((List.mem_cons.1 (List.getLastD_mem_cons ..)).imp_right List.mem_of_mem_filter)
theorem flow_le (f : ∀ t, (c.br t).sub ≤ c.flow) (n) : ∑ t ∈ range n, (c.br t).sub ≤ c.flow * n :=
  (sum_le_card_nsmul _ _ _ fun t _ => f t).trans_eq (by simp [Nat.mul_comm])
theorem issue_le (h) : ∀ (l : List Br) (a : Br), (a :: l).Pairwise (·.t0 < ·.t0) →
    ∑ t ∈ Ico a.t0 h, ((l.filter (·.t0 ≤ t)).getLastD a).sub ≤ issue h (a :: l)
  | [], a, _ => by simp [issue, Nat.mul_comm]
  | b :: l, a, s => by
    obtain ⟨x, s⟩ := List.pairwise_cons.1 s
    have := x b (.head _)
    rw [issue, ← sum_filter_add_sum_filter_not _ (· < b.t0)]
    refine add_le_add (le_of_eq ?_) (le_trans (le_of_eq (sum_congr (by ext; simp; omega) fun t m => ?_)) (issue_le h l b s))
    · rw [sum_congr (s₂ := Ico a.t0 (min b.t0 h)) (g := fun _ => a.sub) (by ext; simp; omega) fun t m => ?_]
      · simp [Nat.mul_comm]
      rw [List.filter_eq_nil_iff.2 fun y u => ?_]; · rfl
      have := (mem_Ico.1 m).2
      have := (List.mem_cons.1 u).imp (congrArg Br.t0) ((List.pairwise_cons.1 s).1 y)
      simp; omega
    · rw [List.filter_cons_of_pos (by have := (mem_Ico.1 m).1; simp; omega), List.getLastD_cons]
structure Funded (s : LS) : Prop where
  len : s.len ≤ min c.stop (2 ^ 32)
  sum : 0 ≤ s.pool ∧ s.purse.2 + s.pool ≤ (∑ t ∈ range s.len, (c.br t).sub : ℕ)
variable {c} {net : Net} {g : Log}
theorem step_spend {s : LS} {b s' k} (h : s.step c net g b = some (s', k)) : s'.len = s.len + 1 ∧ ∃ cs ∈ cols b, ∃ z ∈ (moves c b s.len).run' cs, ∃ ms fs,
    spend c s (part cs z.1) z.2 ms fs = some (s'.purse, s'.pool) := by
  have B := @Option.bind_eq_some_iff
  obtain ⟨cs, hc, h⟩ := B.1 h
  iterate 11 obtain ⟨_, -, h⟩ := B.1 h
  obtain ⟨z, hv, h⟩ := B.1 h; obtain ⟨_, -, h⟩ := B.1 h; obtain ⟨_, hp, ⟨⟩⟩ := B.1 h
  exact ⟨rfl, cs, hc, z, hv, _, _, hp⟩
theorem Funded.step {s b s' k} (G : Funded c s) (h : s.step c net g b = some (s', k)) : announce c s.len b = some s'.len ∧ Funded c s' := by
  have B := @Option.bind_eq_some_iff.{0, 0}
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := s'
  obtain ⟨rfl, cs, hc, ⟨tx, mv⟩, hv, ms, fs, hp⟩ := step_spend h
  clear h
  simp only [spend, gain, bind, pure, B, Option.some.injEq, test_eq, exists_const] at hp
  obtain ⟨M, -, -, -, ⟨y32, -⟩, ti, _, ⟨⟨pf, p0⟩, rfl⟩, hs, ⟨⟩⟩ := hp
  obtain ⟨l1, -, gs⟩ := G
  dsimp only at *
  refine ⟨B.2 ⟨cs, hc, B.2 ⟨_, hv, ?_⟩⟩, by have := ti.1; dsimp only; omega, p0, ?_⟩
  · rw [List.getElem!_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]; exact if_pos pf
  · rw [sum_range_succ]; dsimp only; omega
theorem Funded.run : ∀ (bs) {s s' k}, Funded c s → LS.run c net g s bs = some (s', k) → bs.foldlM (announce c) s.len ≠ none ∧ Funded c s'
  | [], _, _, _, G, h => by cases h; exact ⟨nofun, G⟩
  | b :: bs, _, _, _, G, h => by
    obtain ⟨⟨_, _⟩, a, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨_, _⟩, y, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨x, G⟩ := G.step a
    rw [List.foldlM_cons, x]; exact G.run bs y
theorem money_inv {bs s ks} (h : ledgerV c net g bs = some (s, ks)) : bs.foldlM (announce c) 0 ≠ none ∧ Funded c s := by
  obtain ⟨s0, a, b⟩ := Option.bind_eq_some_iff.1 h
  simp only [LS.init, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at a
  obtain ⟨-, -, _, -, rfl⟩ := a
  exact Funded.run bs ⟨Nat.zero_le _, le_rfl, by simp⟩ b
end ByteValidator.ExecLedger
namespace ByteValidator
open ExecLedger
theorem money : Money := fun c net g bs s ks sn z k h ch x => by
  obtain ⟨-, _, x', n, I, -⟩ := all_ok h
  cases x'.symm.trans x
  obtain ⟨⟨m, w, y⟩, p⟩ := I.purse
  obtain ⟨d, l1, g0, gs⟩ := money_inv h
  have k := of_decide_eq_true (Bool.and_eq_true_iff.1 k).2
  have i := issue_le (min c.stop (2 ^ 32)) _ _ (sn.2.1.imp And.left)
  rw [z] at i
  have j : ∀ n ≤ min c.stop (2 ^ 32), ∑ t ∈ range n, (c.br t).sub ≤ _ := fun n l => le_trans (sum_le_sum_of_subset fun t => by simp only [mem_range, mem_Ico]; omega) i
  have r := flow_le c (fun t => (sn.2.2 _ (br_in c t)).2.2.2.2.2.1) bs.length
  nth_rw 1 [← n] at r
  have := split_sum c.delay ch.len ch.mints
  rw [I.len] at *
  have := j _ l1; have := j (max ch.len (min c.stop (2 ^ 32))) (by omega)
  refine ⟨s.purse.2, Option.bind_eq_some_iff.2 ⟨m, w, congrArg some y.2.2.2.symm⟩, d, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Chain.pool] <;> omega
end ByteValidator
#print axioms ByteValidator.money
