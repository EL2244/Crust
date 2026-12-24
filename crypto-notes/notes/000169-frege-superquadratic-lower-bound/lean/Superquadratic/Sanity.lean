import Mathlib
import Shared.ProofSystems.Frege.Shoenfield
import Shared.ProofSystems.Frege.SimulatesResolution
import Superquadratic.Balancing.Exhaustive
import Superquadratic.FewerConnectives
import Superquadratic.UpperBounds
/-!
# The statements are not empty

A lower bound would say nothing if no system could prove the tautologies, and an upper bound would say nothing if no system
were complete.
-/
namespace Superquadratic
open ProofSystems.Frege Filter
attribute [local irreducible] tseitin

/-- Shoenfield's calculus, with rules that define the other connectives, is complete and proves every τₙ. -/
theorem exists_complete_system :
    ∃ (F : System) (basis : _), F.Complete basis ∧ .and ∈ basis ∧ ∀ κ n, ∃ lines, F.Proof (family κ n) lines := by
  have complete := shoenfield_complete (basis := [.const false, .const true, .not, .and, .or, .imp]) (by simp) (by simp)
  refine ⟨_, _, complete, by simp, fun κ n => (complete.proves ?_ (@tautology_τ ⟨κ, _⟩)).imp fun _ => And.left⟩
  induction @τ ⟨κ, _⟩ <;> simp [Formula.Over, *]

/-- `Hard` can fail: for each κ, it fails for some exponent. So these tautologies give no superpolynomial bound. -/
theorem not_hard_for_every_exponent {κ : ℕ} (pos : 0 < κ) : ∃ c, ¬Hard c (family κ) := by
  obtain ⟨F, basis, complete, and_mem, -⟩ := exists_complete_system
  obtain ⟨d, short⟩ := polynomial_proofs κ pos F basis complete and_mem
  refine ⟨d, fun hard => ?_⟩
  obtain ⟨n, ⟨lines, proof, -, size, -⟩, small, long⟩ := (short.and (hard.small.and (hard.long_proofs F))).exists
  have := long _ lines (.refl _) proof
  rw [Real.rpow_natCast] at this
  exact (size.trans (Nat.pow_le_pow_left small d)).not_gt (mod_cast this)

/-- `Denies` covers other ways of writing the constraints, such as the paper's with only ¬ and ∧. -/
theorem denies_rewritten [Parameters] {rewritten : List (Formula Variable)} (nonempty : rewritten ≠ [])
    (small : ∀ C' ∈ rewritten, C'.size ≤ r)
    (same : ∀ C' ∈ rewritten, ∃ C ∈ constraints, C'.vars ⊆ C.vars ∧ ∀ x, C'.eval x = C.eval x) :
    Denies (tseitin rewritten) constraints r := by
  obtain ⟨meaning, size, terms⟩ := denies_tseitin nonempty r_pos small
  refine ⟨meaning, size, fun D hD => ?_⟩
  obtain ⟨short, C', hC', vars', contradicts⟩ := terms D hD
  obtain ⟨C, hC, vars, equivalent⟩ := same C' hC'
  exact ⟨short, C, hC, List.Subset.trans vars' vars, fun x holds => contradicts x ((equivalent x).trans holds)⟩

/-- The empty system is not complete. -/
theorem not_complete_nil (basis) : ¬System.Complete [] basis := by
  intro complete
  obtain ⟨lines, ⟨derived, mem⟩, -⟩ := complete.proves (A := (∼(.var 0) ⋎ .var 0 : Formula ℕ))
    ⟨complete.or_mem, ⟨complete.not_mem, trivial⟩, trivial⟩ (by simp [Formula.Tautology, Formula.eval])
  obtain ⟨_, infers, -⟩ := derived.exists_premises _ mem
  generalize (∼(.var 0) ⋎ .var 0 : Formula ℕ) = A at infers
  cases infers <;> contradiction

/-- The law of excluded middle, and a system in which it is an axiom. -/
def excludedMiddle : Formula ℕ := .var 0 ⋎ ∼(.var 0)
@[inherit_doc excludedMiddle]
def onlyExcludedMiddle : System := [⟨[], excludedMiddle, by simp [Entails, excludedMiddle, Formula.eval]⟩]

theorem proof_excludedMiddle : onlyExcludedMiddle.Proof excludedMiddle [excludedMiddle] :=
  ⟨.cons .nil (.rule (r := onlyExcludedMiddle[0]) .var (.head _)) (List.Subset.refl _), .head _⟩

/-- An axiom of four symbols needs more than three symbols, and not more than four. -/
theorem needsMoreThan_excludedMiddle :
    NeedsMoreThan onlyExcludedMiddle excludedMiddle 3 ∧ ¬NeedsMoreThan onlyExcludedMiddle excludedMiddle 4 := by
  refine ⟨fun A lines perm proof => ?_, fun h => ?_⟩
  · exact_mod_cast show 3 < proofSize lines from (size_eq_of_perm perm).ge.trans (size_le_proofSize proof.2)
  · exact (h _ _ (.refl _) proof_excludedMiddle).ne (mod_cast rfl)

/-- A term with four literals, a double negation and a conjunction of clauses are not 3-DNFs. -/
theorem not_is3DNF : ∀ A ∈ [.var 0 ⋏ .var 1 ⋏ .var 2 ⋏ .var 3, ∼∼(.var 0), (excludedMiddle ⋏ excludedMiddle)],
    ¬Is3DNF A := by
  simp [Is3DNF, terms, conjuncts, excludedMiddle, Formula.disjuncts, Formula.literal]

/-- A formula that denies satisfiable constraints is not a tautology. -/
theorem Denies.not_tautology {V : Type} {A : Formula ℕ} {cs : List (Formula V)} {r : ℕ} (h : Denies A cs r)
    {x : V → Bool} (holds : ∀ C ∈ cs, C.eval x = true) : ¬A.Tautology := by
  obtain ⟨meaning, -, terms⟩ := h
  intro tautology
  obtain ⟨D, hD, true⟩ := (Formula.eval_iff_disjuncts _ A).1 (tautology fun v => (meaning v).eval x)
  obtain ⟨-, C, hC, -, contradicts⟩ := terms D hD
  exact Bool.noConfusion (true.symm.trans ((Formula.eval_subst ..).symm.trans (contradicts x (holds C hC))))

/-- `Denies` can fail for a tautology. -/
theorem not_denies_excludedMiddle : for_large_b ¬Denies excludedMiddle constraints r := by
  filter_upwards [proofs_are_large onlyExcludedMiddle, large_κ, constant_le_r fun _ => 4] with _ large hκ four denies
  have := large _ _ denies (four.trans (Nat.le_mul_of_pos_left _ N_pos)) proof_excludedMiddle
  rw [eighth_root_eq hκ, ← mul_assoc, mul_div_cancel_right₀ _ (mod_cast (Nat.pow_pos u_pos).ne')] at this
  refine (show N ^ 2 * u ^ (κ / 8 - 10) < 4 from mod_cast this).not_ge ((four.trans r_le_u).trans ?_)
  exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos N_pos))

/-- The constraints are not unsatisfiable for a trivial reason: (Tables) and the constraints of any one zone hold
together. -/
theorem zone_satisfiable : for_large_b ∀ z : Zone, ∃ v : Variable → Bool,
    (∀ j, (tablesConstraint j).eval v = true) ∧ ∀ x a, x.zone = z → (siteConstraint x a).eval v = true := by
  filter_upwards [regular_likely (ε := 1 / 2) (by norm_num)] with _ likely z
  obtain ⟨W, regular⟩ : ∃ W : World, W.Regular := by
    by_contra! none
    rw [Law.pr_eq_one _ none] at likely
    norm_num at likely
  exact ⟨_, regular.satisfies_tables _, fun x a hx => regular.satisfies_site (ζ := ⟨z, 0, 0⟩) hx a⟩

/-- The constraints have a balanced refutation, so Proposition 8.3 and `few_nonlocal_lines` speak of something. -/
theorem exists_refutation : for_large_b Nonempty Refutation := by
  choose c balance using balance_refutation clauseRules
  filter_upwards [constant_le_r fun _ => c s, constant_le_r fun _ => 13, mul_size_bound_le 1, large_κ]
    with _ fan_in large polylog hκ
  have vars (A : Formula Variable) : A.vars.length ≤ A.size := by
    induction A <;> simp [Formula.vars, Formula.size] <;> omega
  rw [one_mul] at polylog
  have each (C) (hC : C ∈ constraints) : C.vars.length ≤ (42 * μ + 9) ^ 33 := (vars C).trans (size_constraint_le hC)
  obtain ⟨lines, derived, refutes, short⟩ := exists_derivation_of_short_lines r_pos constraints_unsatisfiable fun C hC =>
    (each C hC).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans polylog)
  have total : (constraints.flatMap Formula.vars).length ≤ N * r :=
    calc _ ≤ (area + 1) * N * (42 * μ + 9) ^ 33 := by
          rw [List.length_flatMap, ← length_constraints]
          exact (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 each)).trans (by simp)
      _ ≤ N * (45 * (area + 1) * (42 * μ + 9) ^ 33) := by
          generalize (42 * μ + 9) ^ 33 = n
          nlinarith [Nat.zero_le (N * (area + 1) * n)]
      _ ≤ N * r := Nat.mul_le_mul_left _ polylog
  refine (balance s r_pos ((Nat.mul_le_mul_right r fan_in).trans u_eq.ge) derived refutes fun A hA =>
    (short A hA).trans ?_).nonempty
  calc _ ≤ 13 * (N * r) := by have := Nat.le_mul_of_pos_left r N_pos; omega
    _ ≤ r * (N * r) := Nat.mul_le_mul_right _ large
    _ = r ^ (14 * κ + 2) := by rw [N_eq, u, ← pow_mul]; ring
    _ ≤ r ^ s := Nat.pow_le_pow_right r_pos (by unfold s; omega)

open UpperBounds in
/-- A system whose rules have no ∨ proves no disjunction. For such systems the bound is `fewer_connectives`. -/
theorem not_proof_or {F : System} {basis : List Connective} (missing : .or ∉ basis)
    (within : ∀ R ∈ F, ∀ C ∈ R.conclusion :: R.premises, C.Over basis) (A B : Formula ℕ) (lines) :
    ¬F.Proof (A ⋎ B) lines := by
  rintro ⟨derived, mem⟩
  have restricted : F.Proof (.var 0) (lines.map (restrict basis 0)) :=
    ⟨derived.map _ fun _ _ infers => ⟨_, infers_restrict within infers, List.Subset.refl _⟩,
      List.mem_map.2 ⟨_, mem, ite_eq_right missing⟩⟩
  exact nomatch restricted.tautology fun _ => false

/-- Each of the four smallest sets of connectives has a spelling. -/
theorem exists_spelling : ∀ basis ∈ [[.not, .and], [.not, .or], [.not, .imp], [.imp, .const false]],
    ∃ σ : Spelling, σ.Over basis := by
  let p : Formula (Fin 2) := .var 0
  let q : Formula (Fin 2) := .var 1
  let o : Formula (Fin 2) := .const false
  have make (basis) (not : Formula Unit) (and or imp : Formula (Fin 2))
      (h : (not.vars.Nodup ∧ and.vars.Nodup ∧ or.vars.Nodup ∧ imp.vars.Nodup) ∧ (∀ x, not.eval x = !x ()) ∧
        ∀ x, and.eval x = (x 0 && x 1) ∧ or.eval x = (x 0 || x 1) ∧ imp.eval x = (!x 0 || x 1))
      (within : not.Over basis ∧ and.Over basis ∧ or.Over basis ∧ imp.Over basis) : ∃ σ : Spelling, σ.Over basis :=
    ⟨⟨not, and, or, imp, h.1, h.2.1, fun x => (h.2.2 x).1, fun x => (h.2.2 x).2.1, fun x => (h.2.2 x).2.2⟩, within⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨make _ ∼(.var ()) (p ⋏ q) ∼(∼p ⋏ ∼q) ∼(p ⋏ ∼q) (by decide) (by simp [p, q, Formula.Over]),
    make _ ∼(.var ()) ∼(∼p ⋎ ∼q) (p ⋎ q) (∼p ⋎ q) (by decide) (by simp [p, q, Formula.Over]),
    make _ ∼(.var ()) ∼(p ⇒ ∼q) (∼p ⇒ q) (p ⇒ q) (by decide) (by simp [p, q, Formula.Over]),
    make _ (.var () ⇒ .const false) ((p ⇒ q ⇒ o) ⇒ o) ((p ⇒ o) ⇒ q) (p ⇒ q) (by decide)
      (by simp [p, q, o, Formula.Over])⟩

/-- For each spelling, a system in its language proves the respelled τₙ: respell the rules of Shoenfield's calculus. -/
theorem exists_system_for_spelling (σ : Spelling) {basis : List Connective} (within : σ.Over basis) :
    ∃ F : System, (∀ R ∈ F, ∀ C ∈ R.conclusion :: R.premises, C.Over basis) ∧
      ∀ κ n, ∃ lines, F.Proof (σ.apply (family κ n)) lines := by
  have complete := shoenfield_complete (basis := [.not, .and, .or]) (by simp) (by simp)
  let respelled (R : Rule) : Rule := ⟨R.premises.map σ.apply, σ.apply R.conclusion, fun x h =>
    (σ.eval_apply _ x).trans (R.sound x fun B hB => (σ.eval_apply B x).symm.trans (h _ (List.mem_map_of_mem hB)))⟩
  refine ⟨(shoenfield [.not, .and, .or]).map respelled, List.forall_mem_map.2 fun R hR => ?_, fun κ n => ?_⟩
  · exact (List.forall_mem_map (l := R.conclusion :: R.premises)).2 fun C hC =>
      σ.over_apply within ((complete.rules_over R hR C hC).mono (by simp))
  · have tautology : (family κ n).Tautology := @tautology_τ ⟨κ, _⟩
    obtain ⟨lines, ⟨derived, mem⟩, -⟩ := complete.proves (UpperBounds.over_family κ n) tautology
    refine ⟨lines.map σ.apply, derived.map _ fun _ _ infers => ?_, List.mem_map_of_mem mem⟩
    cases infers with
    | hypothesis none => exact none.elim
    | @rule R τ hR =>
      rw [σ.apply_subst]
      exact ⟨_, .rule (r := respelled R) _ (List.mem_map_of_mem hR), by simp [respelled, σ.apply_subst, Function.comp_def]⟩

/-- **Theorem 7.3** for Tseitin's encoding of the respelled constraints. With the spelling over ¬ and ∧, they have the
paper's connectives. -/
theorem exact_bound_respelled (σ : Spelling) (F : System) : for_large_b (tseitin (constraints.map σ.apply)).Tautology ∧
    NeedsMoreThan F (tseitin (constraints.map σ.apply)) ((N : ℝ) ^ 2 * (m : ℝ) ^ (1 / 8 : ℝ) / (u : ℝ) ^ 10) := by
  filter_upwards [proofs_are_large F, mul_size_bound_le σ.cost] with _ large polylog
  refine ⟨tautology_tseitin fun v => ?_, fun A lines perm => ?_⟩
  · obtain ⟨C, hC, fails⟩ := constraints_unsatisfiable v
    exact ⟨_, List.mem_map_of_mem hC, (σ.eval_apply C v).trans fails⟩
  have nonempty : constraints.map σ.apply ≠ [] := by simpa using constraints_ne_nil
  have each : ∀ C' ∈ constraints.map σ.apply, C'.size ≤ σ.cost * (42 * μ + 9) ^ 33 := List.forall_mem_map.2 fun C hC =>
    (σ.size_apply_le C).trans (Nat.mul_le_mul_left _ (size_constraint_le hC))
  refine large A lines (Denies.of_perm (denies_rewritten nonempty (fun C' hC' => (each C' hC').trans ?_)
    (List.forall_mem_map.2 fun C hC => ⟨C, hC, σ.vars_apply C, σ.eval_apply C⟩)) perm) ((size_eq_of_perm perm).trans_le ?_)
  · exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))).trans polylog
  · calc _ ≤ 45 * ((area + 1) * N * (σ.cost * (42 * μ + 9) ^ 33)) := (size_tseitin_le nonempty).trans
          (Nat.mul_le_mul_left _ ((proofSize_le each).trans_eq (by rw [List.length_map, length_constraints])))
      _ = N * (σ.cost * (45 * (area + 1) * (42 * μ + 9) ^ 33)) := by generalize (42 * μ + 9) ^ 33 = n; ring
      _ ≤ N * r := Nat.mul_le_mul_left _ polylog

/-- The conjunction of the formulas pᵢ ∨ ¬pᵢ for i ≤ k. -/
def excludedMiddles : ℕ → Formula ℕ
  | 0 => .var 0 ⋎ ∼(.var 0)
  | k + 1 => excludedMiddles k ⋏ (.var (k + 1) ⋎ ∼(.var (k + 1)))

open UpperBounds in
/-- **The footnote of Section 1.** Under 2k negations, this conjunction has a proof with O(k) lines. -/
theorem few_lines_under_negations {F : System} {basis} (hF : F.Complete basis) (and_mem : .and ∈ basis) :
    ∃ c, ∀ k, ∃ lines, F.Proof (Formula.not^[2 * k] (excludedMiddles k)) lines ∧ (∀ L ∈ lines, L.Over basis) ∧
      lines.length ≤ c * (k + 1) := by
  obtain ⟨c, imitates⟩ := exists_imitates ⟨basis, hF, and_mem⟩ 100
  have ax (C args) (h : IsScheme C) : ∃ s, Provable 100 s 1 (fill C args) :=
    ⟨_, .ax (isAxiom_fill C args h) le_rfl one_pos⟩
  have mp {t t' A B} : (∃ s, Provable 100 s t (A ⇒ B)) → (∃ s, Provable 100 s t' A) → ∃ s, Provable 100 s (t + t' + 1) B :=
    fun ⟨s, h⟩ ⟨s', h'⟩ =>
      ⟨max s s', .mp (h.mono (le_max_left ..) le_rfl) (h'.mono (le_max_right ..) le_rfl) (Nat.lt_succ_self _)⟩
  have conjunction (k) : ∃ s, Provable 100 s (2 * k + 1) (excludedMiddles k) := by
    induction k with
    | zero => exact ax (X 0 ⋎ ∼(X 0)) [.var 0] (by decide +kernel)
    | succ k ih =>
      exact (mp (ax (X 0 ⇒ X 0 ⋏ (X 1 ⋎ ∼(X 1))) [excludedMiddles k, .var (k + 1)] (by decide +kernel)) ih).imp
        fun _ h => h.mono le_rfl (by omega)
  have negations (k j) : ∃ s, Provable 100 s (2 * k + 1 + 2 * j) (Formula.not^[2 * j] (excludedMiddles k)) := by
    induction j with
    | zero => exact conjunction k
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (mp (ax (X 0 ⇒ ∼∼(X 0)) [_] (by decide +kernel)) ih).imp fun _ h => h.mono le_rfl (by omega)
  have basic (k j) : (Formula.not^[j] (excludedMiddles k)).Over [.not, .and, .or] := by
    induction j with
    | zero =>
      induction k with
      | zero => simp [excludedMiddles, Formula.Over]
      | succ k ih => exact ⟨by simp, ih, by simp [Formula.Over]⟩
    | succ j ih => rw [Function.iterate_succ_apply']; exact ⟨by simp, ih⟩
  refine ⟨c * 4, fun k => ?_⟩
  obtain ⟨s, provable⟩ := negations k k
  obtain ⟨lines, proof, length, -⟩ := imitates.proof (basic k _) provable
  obtain ⟨lines', proof, within, -, same⟩ :=
    proof_within hF ((basic k _).mono (by simp [hF.not_mem, hF.or_mem, and_mem])) proof
  exact ⟨lines', proof, within, same.trans_le (length.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left c (by omega)))⟩

/-- **Section 5.** For the exponent 2.017, the cylinder has more than 10^90000 sites. -/
theorem enormous_cylinder (b : ℕ) : 10 ^ 90000 < Fintype.card (@Site ⟨1840, b⟩) := by
  rw [@card_site ⟨1840, b⟩]
  exact (by decide +kernel : 10 ^ 90000 < @area ⟨1840, 0⟩)

end Superquadratic
