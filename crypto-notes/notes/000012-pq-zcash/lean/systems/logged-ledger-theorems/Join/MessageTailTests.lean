import Join.ColumnKnowledgeLemmas
/-! The tail of message 2 and the first two tests; the late term. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

theorem Pr_fst {α β : Type} [Fintype α] [Fintype β] (E : α → Prop) : Pr (fun z : α × β => E z.1) ≤ Pr E := by
  simpa using Pr_prod_le (E := fun z : α × β => E z.1) (Bad := E) zero_le_one le_rfl (fun _ _ => Pr_le_one _)
    fun _ h => (Pr_false fun _ => h).le
theorem Pr_snd {α β : Type} [Fintype α] [Fintype β] (E : β → Prop) : Pr (fun z : α × β => E z.2) ≤ Pr E :=
  Pr_prod_le' (Pr_nonneg _) fun _ => le_rfl
theorem Evades.fst {L P E E' : Type} [Field L] [Fintype P] [Fintype E] [Fintype E'] {dl : E → P → L} {ε : ℝ}
    (h : Evades dl ε) : Evades (fun θ : E × E' => dl θ.1) ε := fun err he c =>
  (Pr_fst fun θ => ∑ p, dl θ p * err p = c).trans (h err he c)
theorem Evades.mono {L P E : Type} [Field L] [Fintype P] [Fintype E] {dl : E → P → L} {ε ε' : ℝ}
    (h : Evades dl ε) (le : ε ≤ ε') : Evades dl ε' := fun err he c => (h err he c).trans le
theorem Pr_root {L : Type} [Field L] [Fintype L] {p : L[X]} (h : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) :
    Pr (fun ξ => p.eval ξ = 0) ≤ n / Fintype.card L :=
  Pr_le_of_card (le_trans (card_le_card fun _ a => Multiset.mem_toFinset.2 ((mem_roots h).2 (mem_filter.1 a).2))
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hn)))

section
variable {L S : Type} [Field L] [Fintype L] [Fintype S] (o : S ↪ L) (e f v : S → L)
abbrev Tail (L S : Type) [Field L] := (S → L) × (S → L) × L[X]
def brk (tl : Tail L S) : S ⊕ S ⊕ S → L :=
  Sum.elim (tl.1 - e) (Sum.elim (tl.2.1 - f) fun σ => tl.2.2.eval (o σ) - v σ)
/-- The degree of H, the first test with coins z.1, the second at z.2. -/
def tests (tl : Tail L S) (z : (S ⊕ S ⊕ S → L) × L) : Prop := tl.2.2.natDegree ≤ 2 * Fintype.card S - 2 ∧
  ∑ p, z.1 p * brk o e f v tl p = 0 ∧
  (Lagrange.interpolate univ o tl.1).eval z.2 * (Lagrange.interpolate univ o tl.2.1).eval z.2 = tl.2.2.eval z.2
noncomputable def honT : Tail L S := (e, f, Lagrange.interpolate univ o e * Lagrange.interpolate univ o f)
theorem prod_deg : (Lagrange.interpolate univ o e * Lagrange.interpolate univ o f).natDegree ≤ 2 * Fintype.card S - 2 := by
  have i : ∀ w, (Lagrange.interpolate univ o w).natDegree ≤ Fintype.card S - 1 := fun w =>
    natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le w o.injective.injOn)
  have := i e; have := i f
  exact natDegree_mul_le.trans (by omega)
theorem prod_at (σ) : (Lagrange.interpolate univ o e * Lagrange.interpolate univ o f).eval (o σ) = e σ * f σ := by
  rw [eval_mul, Lagrange.eval_interpolate_at_node _ o.injective.injOn (mem_univ σ),
    Lagrange.eval_interpolate_at_node _ o.injective.injOn (mem_univ σ)]
/-- The honest tail is a function of the parts and passes for all coins. -/
theorem tests_hon (h : ∀ σ, v σ = e σ * f σ) (z) : tests o e f v (honT o e f) z :=
  ⟨prod_deg o e f, sum_eq_zero fun p _ => mul_eq_zero_of_right _ (by
    rcases p with σ | σ | σ
    exacts [sub_self _, sub_self _, sub_eq_zero.2 ((prod_at o e f σ).trans (h σ).symm)]), eval_mul.symm⟩
theorem tests_sound (h : ¬ ∀ σ, v σ = e σ * f σ) (tl) :
    Pr (tests o e f v tl) ≤ (max 2 (2 * Fintype.card S - 2) : ℕ) / Fintype.card L := by
  by_cases b : brk o e f v tl = 0
  · by_cases dg : tl.2.2.natDegree ≤ 2 * Fintype.card S - 2
    swap
    · exact (Pr_false fun _ a => dg a.1).trans_le (by positivity)
    have e1 : tl.1 = e := funext fun σ => sub_eq_zero.1 (congrFun b (.inl σ))
    have e2 : tl.2.1 = f := funext fun σ => sub_eq_zero.1 (congrFun b (.inr (.inl σ)))
    have ne : Lagrange.interpolate univ o e * Lagrange.interpolate univ o f - tl.2.2 ≠ 0 := fun z => h fun σ => by
      rw [← prod_at o e f σ, sub_eq_zero.1 z]; exact (sub_eq_zero.1 (congrFun b (.inr (.inr σ)))).symm
    refine (Pr_mono fun z a => ?_).trans ((Pr_snd _).trans (Pr_root ne ((natDegree_sub_le _ _).trans
      ((max_le (prod_deg o e f) dg).trans (le_max_right _ _)))))
    rw [eval_sub, eval_mul, ← a.2.2, e1, e2, sub_self]
  · have ev := evades_free (L := L) (P := S ⊕ S ⊕ S) _ b 0
    refine (Pr_mono fun z a => a.2.1).trans ((Pr_fst fun ζ : S ⊕ S ⊕ S → L => ∑ p, ζ p * brk o e f v tl p = 0).trans
      (le_trans (by convert ev) ?_))
    gcongr
    exact_mod_cast le_trans (by norm_num) (le_max_left 2 _)
end

end LoggedLedger.ApprovalProof
