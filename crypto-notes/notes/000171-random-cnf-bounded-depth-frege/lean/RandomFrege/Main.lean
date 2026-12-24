import RandomFrege.Statements
import RandomFrege.Reduction
import RandomFrege.Liar
import RandomFrege.RandomFormulas
/-!
# The theorems

A short refutation gives a search that catches every liar (`short_refutation_catches`), and there is a liar whom it does
not catch (`exists_liar`). So there is no short refutation.
-/
namespace RandomFrege
open Finset Filter Topology Real ProofSystems ProofSystems.Frege

/-- A CNF that satisfies the hypotheses, in the form that the liar uses. -/
abbrev toSparse (κ : Constants) (Φ : CNF ℕ) {k : ℕ} (wide : 2 ≤ k) (vars : #Φ.vars ≤ 2 ^ (κ.c * k)) (width : Width Φ k)
    (overlap : Overlap Φ κ.q) (degree : Degree Φ (2 ^ k * k ^ κ.c)) : SparseCNF κ where
  Var := Φ.vars
  Clause := Φ.toFinset
  vars C := {v | v.1 ∈ C.1.vars}
  falsifying C v := (v.1, false) ∈ C.1
  k := k
  two_le_k := wide
  card_vars C := Eq.trans (card_bij (fun v _ => v.1) (by simp) (fun _ _ _ _ => Subtype.ext)
    fun v hv => ⟨⟨v, mem_biUnion.2 ⟨C, C.2, hv⟩⟩, by simpa, rfl⟩) (width C (List.mem_toFinset.1 C.2)).2
  logarithmic := by simpa
  overlap C D ne := le_trans (card_le_card_of_injOn Subtype.val (fun v hv => by simpa using hv) fun _ _ _ _ => Subtype.ext)
    (overlap C (List.mem_toFinset.1 C.2) D (List.mem_toFinset.1 D.2) fun eq => ne (Subtype.ext eq))
  degree v := le_trans (card_le_card_of_injOn (t := {C ∈ Φ.toFinset | v.1 ∈ C.vars}) Subtype.val
    (fun C hC => mem_filter.2 ⟨C.2, by simpa using hC⟩) fun _ _ _ _ => Subtype.ext) (by exact_mod_cast degree v)

/-- **Theorem 1.2, with everything measured by the width.** -/
theorem hard_for_large_width (F : System) (a c d q : ℕ) : ∃ k₀, ∀ k ≥ k₀, ∀ Φ : CNF ℕ,
    #Φ.vars ≤ 2 ^ (c * k) → Width Φ k → Overlap Φ q → Degree Φ (2 ^ k * k ^ c) →
      ∀ lines, RefutesInDepth F d Φ lines → 2 ^ (a * k) < distinctSubformulas lines := by
  obtain ⟨γ, L, t, reduction⟩ := short_refutation_catches F a d
  let κ : Constants := { q := q + 1, c, γ, L, q_pos := q.succ_pos }
  obtain ⟨k₀, liar⟩ := exists_liar κ t
  refine ⟨k₀ + 20, fun k large Φ vars width overlap degree lines refutes => not_le.1 fun short => ?_⟩
  -- A short refutation gives a search that finds a violated clause in every labeling on which it meets no lie,
  obtain ⟨Gate, _, Γ, bounded, search, within, catches⟩ := reduction k (by omega) Φ lines width refutes short
  -- and the liar has a labeling on which it does neither.
  have overlap : Overlap Φ κ.q := fun C hC D hD ne => (overlap C hC D hD ne).trans q.le_succ
  obtain ⟨ℓ, noLie, satisfied⟩ := liar
    { Φ := toSparse κ Φ (by omega) vars width overlap degree, Gate, Γ, bounded, search, within } (by omega : k₀ ≤ k)
  obtain ⟨C, output, violated⟩ := catches ℓ noLie
  obtain ⟨v, hv, differs⟩ := satisfied C output
  obtain ⟨b, literal⟩ := Clause.mem_vars.1 (mem_filter.1 hv).2
  have isFalse := violated v
  cases b <;> cases value : ℓ.var v <;>
    simp_all only [ne_eq, false_eq_decide_iff, true_eq_decide_iff, not_true_eq_false, not_not]

/-- **Theorem 1.2.** -/
theorem sparse_CNFs_are_hard : SparseCNFsAreHard := by
  intro F ε a c d q pos
  -- Since `log n ≤ e k`, the bounds in terms of `n` give bounds in terms of `k`.
  obtain ⟨e, he⟩ := exists_nat_ge (1 / ε)
  have epos : 0 < e := Nat.cast_pos.1 ((one_div_pos.2 pos).trans_le he)
  obtain ⟨k₀, hard⟩ := hard_for_large_width F (a * e) (e + 2 * c) d q
  filter_upwards [eventually_le_log ((k₀ + e : ℕ) / ε), eventually_le_log 0, eventually_gt_atTop 0]
    with n large nonneg npos k wide Φ vars width overlap degree lines refutes
  have large : k₀ + e ≤ k := Nat.cast_le.1 (((div_le_iff₀' pos).1 large).trans wide)
  have log : logb 2 n ≤ (e * k : ℕ) :=
    calc logb 2 n ≤ 1 / ε * k := by rwa [one_div_mul_eq_div, le_div_iff₀' pos]
      _ ≤ _ := by push_cast; gcongr
  have size : n ≤ 2 ^ (e * k) := by exact_mod_cast (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 npos)).1 log
  have polylog : logb 2 n ^ c ≤ k ^ (e + 2 * c) := by
    have : (e * k) ^ c ≤ k ^ (e + 2 * c) :=
      calc _ ≤ (k * k) ^ c := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) c
        _ = k ^ (2 * c) := by rw [← sq, ← pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    exact (pow_le_pow_left₀ nonneg log c).trans (by exact_mod_cast this)
  have vars : #Φ.vars ≤ 2 ^ ((e + 2 * c) * k) :=
    (vars.trans size).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega)))
  have many := hard k (by omega) Φ vars width overlap (fun v => (degree v).trans (by gcongr)) lines refutes
  have many : n ^ a < distinctSubformulas lines := (Nat.pow_le_pow_left size a).trans_lt (by rwa [← pow_mul', ← mul_assoc])
  exact ⟨many, many.trans_le (distinctSubformulas_le_proofSize lines)⟩

/-- **Theorem 1.1.** -/
theorem random_CNFs_are_hard : RandomCNFsAreHard := by
  intro F a c d k m hk hm
  obtain ⟨ε, pos, wide⟩ := Asymptotics.isBigO_iff''.1 hk.isBigO_symm
  obtain ⟨q, sparse⟩ := sparse_likely hk.isBigO hm
  refine RandomCNF.tendsto_one_mono sparse ?_
  filter_upwards [sparse_CNFs_are_hard F ε a (c + 3) d q pos, wide, eventually_le_log 0]
    with n hard wide nonneg ω ⟨unsatisfiable, overlap, degree⟩
  rw [norm_of_nonneg nonneg, norm_of_nonneg (Nat.cast_nonneg _)] at wide
  exact ⟨unsatisfiable, fun lines refutes =>
    (hard _ wide _ (card_vars_overNat _) (width_sample ω) overlap degree lines refutes).2⟩

/-- The width `⌊log n⌋` and `n²` clauses are in the range of Theorem 1.1. -/
theorem example_in_range : (fun n => (Nat.log 2 n : ℝ)) =Θ[atTop] (fun n => logb 2 n) ∧
    ∀ᶠ n : ℕ in atTop, 2 ^ Nat.log 2 n * n ≤ n ^ 2 ∧ ((n ^ 2 : ℕ) : ℝ) ≤ 2 ^ Nat.log 2 n * n * logb 2 n ^ 1 := by
  have above (n : ℕ) : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
  refine ⟨(Asymptotics.isBigO_iff.2 ⟨1, ?_⟩).antisymm (Asymptotics.isBigO_iff.2 ⟨2, ?_⟩), ?_⟩ <;>
    filter_upwards [eventually_le_log 2, eventually_le_log 0, eventually_gt_atTop 0] with n large nonneg pos
  · simpa [abs_of_nonneg nonneg] using natLog_two_le_logb n
  · have := (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 pos)).2 (above n)
    rw [norm_of_nonneg nonneg, norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast at this
    linarith
  · refine ⟨sq n ▸ Nat.mul_le_mul_right n (Nat.pow_log_le_self 2 pos.ne'), ?_⟩
    calc _ = (n * n : ℝ) := by push_cast; ring
      _ ≤ 2 ^ (Nat.log 2 n + 1) * n := mul_le_mul_of_nonneg_right (above n) n.cast_nonneg
      _ = 2 ^ Nat.log 2 n * n * 2 ^ 1 := by ring
      _ ≤ _ := by gcongr

/-- **The example on the front page.** -/
theorem quadratically_many_clauses_are_hard : QuadraticallyManyClausesAreHard :=
  fun F a d => random_CNFs_are_hard F a 1 d _ _ example_in_range.1 example_in_range.2

end RandomFrege
