import RandomFrege.Main
import Shared.ProofSystems.Derivation.Basic
/-!
# Proofs of the negation

Lower bounds for Frege systems are often stated for proofs of the tautology `¬C₁ ∨ ⋯ ∨ ¬Cₘ`. Such a proof gives a
refutation that is not much longer, so Theorem 1.1 holds in that form too.
-/
namespace RandomFrege
open Filter Topology Real ProofSystems ProofSystems.Frege ProofSystems.RandomCNF

/-- The disjunction of the negations of some clauses of `Φ`, with any parentheses. -/
inductive Negation (Φ : CNF ℕ) : Formula ℕ → Prop
  | clause {A : Formula ℕ} {C} : C ∈ Φ → A.IsClause C → Negation Φ A.not
  | or {S T : Formula ℕ} : Negation Φ S → Negation Φ T → Negation Φ (S.or T)

/-- From `A` infer `¬¬A`, from `¬A` and `¬B` infer `¬(A ∨ B)`, and from `A` and `¬A` infer `0`. -/
def negationRules : System :=
  [⟨[.var 0], .not (.not (.var 0)), by intro x; simp [Formula.eval]⟩,
   ⟨[.not (.var 0), .not (.var 1)], .not (.or (.var 0) (.var 1)), by intro x; simp [Formula.eval]⟩,
   ⟨[.var 0, .not (.var 0)], .const false, by intro x; simp [Formula.eval]⟩]

theorem Negation.depth_le {Φ : CNF ℕ} {T : Formula ℕ} (h : Negation Φ T) : T.depth ≤ 2 := by
  refine Formula.depth_le_of_disjuncts ?_
  induction h with
  | clause _ isClause => exact List.forall_mem_singleton.2 isClause.depth_le
  | or _ _ ihS ihT => exact List.forall_mem_append.2 ⟨ihS, ihT⟩

/-- The clauses refute their negation in a few shallow lines. -/
theorem Negation.derive {F : System} {Φ : CNF ℕ} {T : Formula ℕ} (h : Negation Φ T) :
    ∃ lines, Derivation ((negationRules ++ F).Infers fun A => ∃ C ∈ Φ, A.IsClause C) lines ∧ T.not ∈ lines ∧
      lines.length ≤ T.size ∧ ∀ A ∈ lines, A.size ≤ T.size + 1 ∧ A.depth ≤ 2 := by
  induction h with
  | @clause A C mem isClause =>
    have := A.size_pos
    have := isClause.depth_le
    exact ⟨[A.not.not, A], .cons (.cons .nil (.hypothesis ⟨C, mem, isClause⟩) (by simp))
      (.rule (r := negationRules[0]) (fun _ => A) (by simp)) (List.Subset.refl _), by simp, by simp [Formula.size]; omega,
      by simp [Formula.size, Formula.depth]; omega⟩
  | @or S T hS hT ihS ihT =>
    obtain ⟨l₁, derivation₁, mem₁, length₁, small₁⟩ := ihS
    obtain ⟨l₂, derivation₂, mem₂, length₂, small₂⟩ := ihT
    refine ⟨(S.or T).not :: (l₁ ++ l₂), (derivation₁.append derivation₂).cons
      (.rule (r := negationRules[1]) (fun v => if v = 0 then S else T) (by simp))
      (by simp [negationRules, Formula.subst, mem₁, mem₂]), by simp, by simp [Formula.size]; omega,
      List.forall_mem_cons.2 ⟨⟨le_rfl, (hS.or hT).depth_le⟩, List.forall_mem_append.2 ⟨fun A hA => ?_, fun A hA => ?_⟩⟩⟩
    · exact (small₁ A hA).imp_left fun h => h.trans (by simp [Formula.size]; omega)
    · exact (small₂ A hA).imp_left fun h => h.trans (by simp [Formula.size]; omega)

/-- A proof of the negation of size `s` gives a refutation of size at most `(s + 1)²`, with three more rules. -/
theorem refutation_of_proof {F : System} {Φ : CNF ℕ} {T : Formula ℕ} {lines d} (negation : Negation Φ T)
    (proof : F.Proof T lines) (shallow : ∀ A ∈ lines, A.alternations ≤ d) :
    ∃ lines', RefutesInDepth (negationRules ++ F) (max d 2) Φ lines' ∧ proofSize lines' ≤ (proofSize lines + 1) ^ 2 := by
  obtain ⟨more, derivation, mem, length, small⟩ := negation.derive (F := F)
  have old : Derivation ((negationRules ++ F).Infers fun A => ∃ C ∈ Φ, A.IsClause C) lines :=
    proof.1.mono fun _ _ step => by
      cases step with
      | hypothesis h => exact h.elim
      | rule σ hr => exact .rule σ (List.mem_append_right _ hr)
  refine ⟨.const false :: (more ++ lines), ⟨⟨(derivation.append old).cons
    (.rule (r := negationRules[2]) (fun _ => T) (by simp)) (by simp [negationRules, Formula.subst, mem, proof.2]), by simp⟩,
    List.forall_mem_cons.2 ⟨Nat.zero_le _, List.forall_mem_append.2 ⟨fun A hA => ?_, fun A hA => ?_⟩⟩⟩, ?_⟩
  · exact A.alternations_le_depth.trans ((small A hA).2.trans (le_max_right ..))
  · exact (shallow A hA).trans (le_max_left ..)
  · have := proofSize_le fun A hA => (small A hA).1
    have := size_le_proofSize proof.2
    have : more.length * (T.size + 1) ≤ proofSize lines * (proofSize lines + 1) := by gcongr; omega
    simp only [proofSize_cons, proofSize_append, Formula.size]
    nlinarith

/-- **Theorem 1.1 for proofs of the negation.** -/
theorem negations_have_no_short_proofs (F : System) (a c d : ℕ) {k m : ℕ → ℕ}
    (hk : (fun n => (k n : ℝ)) =Θ[atTop] fun n => logb 2 n)
    (hm : ∀ᶠ n in atTop, 2 ^ k n * n ≤ m n ∧ (m n : ℝ) ≤ 2 ^ k n * n * logb 2 n ^ c) :
    Tendsto (fun n => prob n (k n) (m n) fun Φ => ∀ T lines, Negation (overNat Φ) T → F.Proof T lines →
      (∀ A ∈ lines, A.alternations ≤ d) → n ^ a < proofSize lines) atTop (𝓝 1) := by
  refine tendsto_one_mono (random_CNFs_are_hard (negationRules ++ F) (2 * a + 1) c (max d 2) k m hk hm) ?_
  filter_upwards [eventually_ge_atTop 4] with n large ω ⟨_, hard⟩ T lines negation proof shallow
  obtain ⟨lines', refutes, size⟩ := refutation_of_proof negation proof shallow
  have long := (hard _ refutes).trans_le size
  have pos : 0 < n ^ a := by positivity
  rw [pow_succ, pow_mul'] at long
  by_contra! short
  have : (proofSize lines + 1) ^ 2 ≤ (2 * n ^ a) ^ 2 := by gcongr; omega
  nlinarith

end RandomFrege
