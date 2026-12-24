import Superquadratic.Messages
import Superquadratic.Contradiction
import Superquadratic.Hiding.Regular
/-!
# A proof needs many nonlocal lines

If a refutation had few nonlocal lines on average, then almost all outcomes would be good, and short reports would describe
all the inferences that matter. By the lemma on short messages, the reports could then be made to depend on the selected
entries alone. Different parts of the cylinder could be shown different tables, and no inference would notice.
-/
namespace Superquadratic

section
variable [Parameters] {π : Refutation} {C : ℕ}

/-- If few lines are nonlocal on average, then almost all tables, seeds and indices are good. -/
theorem good_likely (pos : 0 < C) (big : 105 * C * (21 * μ + 4 + 105 * C) ≤ r) (short : π.length < N ^ 3)
    (regular : ((unif World).pr fun W => ¬W.Regular) ≤ 1 / (3 * C)) (few : meanNonlocal π ≤ (q : ℝ) / r) :
    ((unif (World × Indices)).pr fun ω => ¬Good π ω.1 ω.2) ≤ 1 / C := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pow_pos u_pos)
  have hC : (0 : ℝ) < C := Nat.cast_pos.2 pos
  rw [← pr_unif_fst (Ξ := Indices)] at regular
  have markov : ((unif (World × Indices)).pr fun ω => (q : ℝ) < (nonlocalLines π ω.1 ω.2.toFinset).card) ≤ 1 / (3 * C) :=
    have le : 3 * C ≤ r := le_trans (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))) big
    calc _ ≤ meanNonlocal π / q := Law.pr_gt_le _ (fun _ => Nat.cast_nonneg _) hq
      _ ≤ 1 / r := (div_le_iff₀ hq).2 (few.trans_eq (by ring))
      _ ≤ 1 / (3 * C) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
  have stays : ((unif (World × Indices)).pr fun ω => ¬StaysFirst π ω.1 ω.2) ≤ 1 / (3 * C) := by
    rw [pr_unif_prod]
    refine Law.ex_le_const _ fun W => (staysFirst_likely (by omega) (big.trans r_le_u) short W).trans_eq ?_
    push_cast
    field_simp
    norm_num
  refine (Law.pr_le_add _ fun ω bad => ?_).trans
    ((add_le_add regular ((Law.pr_or_le _ _ _).trans (add_le_add markov stays))).trans_eq (by field_simp; norm_num))
  by_contra none
  simp only [not_or, not_not, not_lt, Nat.cast_le] at none
  exact bad ⟨none.1, none.2.1, none.2.2⟩

/-- The renumbered tables are uniform and independent of the seeds. So the seeds and the reference indices can be fixed
without making an event more likely. -/
theorem exists_seeds_and_references (E : World → Indices → Prop) : ∃ (σ : Seeds) (ref : References),
    ((unif (Outcome Index Word)).pr fun ω => E (worldOf σ ω.1) (ref, ω.2)) ≤
      (unif (World × Indices)).pr fun ω => E ω.1 ω.2 := by
  let split : (Seeds × References) × Outcome Index Word ≃ World × Indices :=
    { toFun := fun ((σ, ref), V, i) => (worldOf σ V, ref, i)
      invFun := fun ((T, σ), ref, i) => ((σ, ref), renumbered T σ.2, i)
      left_inv := fun _ => by simp only [worldOf, renumbered_renumbered]
      right_inv := fun _ => by simp only [worldOf, renumbered_renumbered] }
  rw [← pr_unif_equiv split, pr_unif_prod (Ξ := Seeds × References)]
  exact Prod.exists.1 (Law.exists_le_ex (unif (Seeds × References)) fun fixed =>
    (unif (Outcome Index Word)).pr fun ω => E (worldOf fixed.1 ω.1) (fixed.2, ω.2))

end

/-- **The first statement of the introduction** (Section 13). Up to a small power of N, a refutation of moderate length has
on average at least m^(1/8) nonlocal lines. -/
theorem many_nonlocal_lines : for_large_b ∀ π : Refutation, π.length < N ^ 3 → (q : ℝ) / r < meanNonlocal π := by
  obtain ⟨C, pos, short_messages⟩ :=
    short_messages (Option ({J : Finset (Fin 7) // J.card ≤ 2} × {C : Finset (Fin 7) // C.card ≤ 1}))
  filter_upwards [large_κ, large_μ_pos, regular_likely (ε := 1 / (3 * C)) (by positivity),
    polylog_le_r (fun _ => 105 * C * (25 + 105 * C)) 1, polylog_le_r (fun _ => 147) 1,
    constant_le_r fun _ => 12 * (2 + area)] with _ hκ hμ regular bigC bigμ bigArea π short
  rw [pow_one] at bigC bigμ
  replace bigC : 105 * C * (21 * μ + 4 + 105 * C) ≤ r :=
    le_trans (by rw [mul_assoc _ _ μ]; exact Nat.mul_le_mul_left _ (by nlinarith)) bigC
  refine lt_of_not_ge fun few => ?_
  obtain ⟨σ, ref, fixed⟩ := exists_seeds_and_references fun W ι => ¬Good π W ι
  -- Each report has at most Q = q u³ = m^(1/8) / u bits.
  have hQ : r ≤ q * u ^ 3 :=
    r_le_u.trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos u_pos)))
  have long : C * (q * u ^ 3) ^ 8 ≤ Fintype.card Index :=
    have le : C ≤ u ^ 8 := le_trans (le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
      (bigC.trans (r_le_u.trans (Nat.le_self_pow (by omega) _)))
    calc C * (q * u ^ 3) ^ 8 ≤ u ^ 8 * (q * u ^ 3) ^ 8 := Nat.mul_le_mul_right _ le
      _ = _ := by rw [card_index, m_eq, q, ← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
  have bounded {M : Message Index Word} (h : HasBits M.send (q * u ^ 3)) : M.Bounded (q * u ^ 3) :=
    h.mono (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  obtain ⟨B, good, most, determined⟩ := short_messages Index Word (q * u ^ 3)
    (fun | none => firstReport π σ ref | some (J, C) => report π σ ref J C) {ω | Good π (worldOf σ ω.1) (ref, ω.2)}
    (r_pos.trans_le hQ)
    (by rw [card_word, N_eq_two_pow, ← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    long (fixed.trans (good_likely pos bigC short regular few))
    fun
      | none => ⟨Nat.zero_le _, bounded ((hasBits_firstReport σ ref short).mono (by omega))⟩
      | some (J, C) => ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add J.2 C.2),
          bounded (hasBits_report σ ref short (by omega) J C.2)⟩
  exact false_of_reports_determined good most (determined none) fun J C two one => determined (some (⟨J, two⟩, ⟨C, one⟩))

end Superquadratic
