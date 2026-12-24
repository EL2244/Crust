import Superquadratic.UpperBounds.Names
/-!
# Few lines give a short extended Frege proof

This is Statman's observation. An inference reaches only a constant distance into its lines. Give a name to each formula
that it reaches, and define that name by the names of the immediate subformulas. The inference then takes a constant number of
symbols, however long its lines were. At the end, the name of the goal is unfolded.
-/
namespace Superquadratic.UpperBounds
open ProofSystems.Frege
variable {F : System} {goal A : Formula ℕ} {k c n s t : ℕ}

/-- Ordinary lines continue an extended derivation. -/
theorem extend_by_derives {Γ old : List (Formula ℕ)} (h : F.Derives (·.size ≤ s) Γ A n)
    (hold : ExtendedDerivation F goal old) (given : Γ ⊆ old) :
    ∃ new, ExtendedDerivation F goal new ∧ A :: old ⊆ new ∧ proofSize new ≤ proofSize old + n * s := by
  induction h generalizing old with
  | mem h => exact ⟨old, hold, by simp [given h], by omega⟩
  | step σ rule premises size _ ih =>
    obtain ⟨new, hnew, sub, cost⟩ := ih (hold.infer (.rule σ rule) (List.Subset.trans premises given))
      (List.cons_subset_cons _ given)
    exact ⟨new, hnew, by grind, by rw [proofSize_cons] at cost; rw [add_mul]; omega⟩

namespace Naming

/-- A follows from the definitions by small tautologies and modus ponens, with at most n symbols in all. -/
inductive Reaches (ν : Naming) (k : ℕ) : ℕ → Formula ℕ → Prop
  | definition {n : ℕ} {C : Formula ℕ} : C ∈ ν.named → Reaches ν k n (ν.definition C)
  | ax {n : ℕ} {A : Formula ℕ} : IsAxiom k A → A.size ≤ n → Reaches ν k n A
  | mp {n n₁ n₂ : ℕ} {A B : Formula ℕ} :
      Reaches ν k n₁ (A ⇒ B) → Reaches ν k n₂ A → n₁ + n₂ + (A ⇒ B).size ≤ n → Reaches ν k n B

variable {ν : Naming}

theorem Reaches.mono {n' : ℕ} (h : ν.Reaches k n A) (hn : n ≤ n') : ν.Reaches k n' A := by
  cases h with
  | definition hC => exact .definition hC
  | ax isAxiom size => exact .ax isAxiom (size.trans hn)
  | mp h₁ h₂ le => exact .mp h₁ h₂ (le.trans hn)

theorem Reaches.extend (hF : Imitates F k c) (h : ν.Reaches k n A) {old} (hold : ExtendedDerivation F goal old)
    (defined : ∀ C ∈ ν.named, plain (ν.definition C) ∈ old) :
    ∃ new, ExtendedDerivation F goal new ∧ plain A :: old ⊆ new ∧ proofSize new ≤ proofSize old + c * (c * n) := by
  induction h generalizing old with
  | definition hC => exact ⟨old, hold, by simp [defined _ hC], by omega⟩
  | ax isAxiom size =>
    obtain ⟨new, hnew, sub, cost⟩ := extend_by_derives (hF.ax isAxiom) hold (List.nil_subset _)
    exact ⟨new, hnew, sub, cost.trans (by gcongr)⟩
  | @mp n n₁ n₂ A B _ _ le ih₁ ih₂ =>
    obtain ⟨l₁, h₁, sub₁, cost₁⟩ := ih₁ hold defined
    obtain ⟨l₂, h₂, sub₂, cost₂⟩ := ih₂ h₁ fun C hC => sub₁ (.tail _ (defined C hC))
    rw [List.cons_subset] at sub₁ sub₂
    obtain ⟨new, hnew, sub, cost⟩ := extend_by_derives (hF.mp A B) h₂ (by simp [sub₂.1, sub₂.2 sub₁.1])
    have := Nat.mul_le_mul_left c (Nat.mul_le_mul_left c le)
    simp only [mul_add] at this
    exact ⟨new, hnew, List.Subset.trans (List.cons_subset_cons _ (List.Subset.trans sub₁.2 sub₂.2)) sub, by omega⟩

/-- A small consequence of a few definitions. -/
theorem reaches_of_definitions {U : List (Formula ℕ)} (hU : U ⊆ ν.named) (small : A.size + 14 * U.length ≤ k)
    (valid : ∀ x, (∀ C ∈ U, x (ν.number C) = (ν.body C).eval x) → A.eval x = true) :
    ν.Reaches k ((U.length + 1) * k) A := by
  induction U generalizing A with
  | nil => exact .ax ⟨ℕ, A, .var, fun x => valid x (by simp), small, A.subst_var⟩ (by simpa using small)
  | cons C U ih =>
    rw [List.cons_subset] at hU
    rw [List.length_cons] at small ⊢
    have := ν.size_definition_le C
    have size : (ν.definition C ⇒ A).size + 14 * U.length ≤ k := by rw [Formula.size]; omega
    refine (ih hU.2 size fun x hx => ?_).mp (.definition (n := 0) hU.1) (by rw [add_mul _ 1 k]; simp only [add_mul]; omega)
    have := fun h => valid x (List.forall_mem_cons.2 ⟨h, hx⟩)
    simp only [definition, iff, Formula.eval]
    revert this
    cases x (ν.number C) <;> cases (ν.body C).eval x <;> simp

/-- Each line becomes a name, at a constant cost. -/
theorem reaches_name {K : ℕ} (hK : 14 * k + 100 ≤ K) (h : Provable k s t A) : ∃ U : List (Formula ℕ),
    U.length ≤ (k + 1) * t ∧ ∀ ν : Naming, U ⊆ ν.named → ν.Reaches K ((k + 3) * K * t) (ν.name A) := by
  induction h with
  | @ax t _ isAxiom _ pos =>
    obtain ⟨ι, C, σ, valid, size, rfl⟩ := isAxiom
    have length : (C.subformulas.map (Formula.subst σ)).length ≤ k := by rwa [List.length_map, Formula.length_subformulas]
    refine ⟨_, length.trans (by nlinarith), fun ν hU => ?_⟩
    refine (reaches_of_definitions hU (by rw [Formula.size]; omega) fun x hx => ?_).mono
      (le_trans (Nat.mul_le_mul_right K (by omega)) (Nat.le_mul_of_pos_right _ pos))
    rw [← valid fun v => x (ν.number (σ v))]
    rw [List.forall_mem_map] at hx
    clear * - hx
    induction C <;> simp_all [Formula.subformulas, Formula.subst, Formula.eval, body, or_imp]
  | @mp t t₁ t₂ A B _ _ lt ih₁ ih₂ =>
    obtain ⟨U₁, length₁, reaches₁⟩ := ih₁
    obtain ⟨U₂, length₂, reaches₂⟩ := ih₂
    have split (a : ℕ) : a * t₁ + a * t₂ + a ≤ a * t := by rw [← mul_add]; exact Nat.mul_le_mul_left a lt
    refine ⟨[A ⇒ B] ++ U₁ ++ U₂, by have := split (k + 1); simp; omega, fun ν hU => ?_⟩
    simp only [List.append_subset] at hU
    have step : ν.Reaches K (2 * K) (ν.name (A ⇒ B) ⇒ ν.name A ⇒ ν.name B) :=
      reaches_of_definitions hU.1.1 (by simp [Formula.size]; omega) fun x hx => by
        simp only [Formula.eval, hx _ (.head _), body, Bool.not_or_self]
    refine (step.mp (reaches₁ ν hU.1.2) le_rfl).mp (reaches₂ ν hU.2) ?_
    have := split ((k + 3) * K)
    have := add_mul k 3 K
    simp only [Formula.size]; omega

/-- The name of a formula is equivalent to it. This costs the total size of its subformulas. -/
theorem reaches_iff (hk : 100 ≤ k) (named : A.subformulas ⊆ ν.named) (vars : ∀ v ∈ A.vars, v ≤ ν.goal.vars.sum) :
    ν.Reaches k (200 * (A.size * nesting A)) (ν.name A ⇔ A) := by
  have own : ν.Reaches k 0 (ν.definition A) := .definition (named A.mem_subformulas_self)
  induction A using Op.induction with
  | var v => simpa [definition, body, vars v (.head _), nesting] using own
  | const a => exact own
  | not A ih =>
    replace named := (List.cons_subset.1 named).2
    have step := Reaches.ax (ν := ν) ((isAxiom_fill nameNot [ν.name ∼A, ν.name A, A]).mono hk) le_rfl
    refine (step.mp own le_rfl).mp (ih named vars (.definition (named A.mem_subformulas_self))) ?_
    simp [iff, Formula.subst, Formula.size, nesting, mul_add, add_mul]; omega
  | binary op A B ihA ihB =>
    rw [Op.subformulas_apply, List.cons_subset, List.append_subset] at named
    rw [Op.vars_apply, List.forall_mem_append] at vars
    specialize ihA named.2.1 vars.1 (.definition (named.2.1 A.mem_subformulas_self))
    specialize ihB named.2.2 vars.2 (.definition (named.2.2 B.mem_subformulas_self))
    have step := Reaches.ax (ν := ν) ((isAxiom_fill (nameBinary op) [ν.name (op.apply A B), ν.name A, A, ν.name B, B]
      (isScheme_nameBinary op)).mono hk) le_rfl
    have := Nat.mul_le_mul_left A.size (le_max_left (nesting A) (nesting B))
    have := Nat.mul_le_mul_left B.size (le_max_right (nesting A) (nesting B))
    cases op <;> refine ((step.mp own le_rfl).mp ihA le_rfl).mp ihB ?_ <;>
      simp [iff, Formula.subst, Formula.size, nesting, mul_add, add_mul] <;> omega

end Naming

/-- **A proof with t lines gives an extended Frege proof** whose size is linear in t and in the total size of the
subformulas of the goal. -/
theorem exists_extendedProof (hF : IsComplete F) (k : ℕ) : ∃ c, ∀ {s t A}, A.Over [.not, .and, .or] → Provable k s t A →
    ∃ lines, ExtendedProof F A lines ∧ proofSize lines ≤ c * (t + A.size * (nesting A + 1)) := by
  obtain ⟨K, hK⟩ : ∃ K, 14 * k + 100 ≤ K := ⟨_, le_rfl⟩
  obtain ⟨c, imitates⟩ := exists_imitates hF K
  refine ⟨(k + 2) * 52 + c * (c * ((k + 3) * K + 250)), fun {s t A} basic h => ?_⟩
  obtain ⟨U, length, reaches⟩ := Naming.reaches_name hK h
  let ν : Naming := ⟨A, U ++ A.subformulas⟩
  obtain ⟨M, hM⟩ : ∃ M, t + A.size * (nesting A + 1) = M := ⟨_, rfl⟩
  rw [hM]
  rw [mul_add] at hM
  have step := Naming.Reaches.ax (ν := ν)
    ((isAxiom_fill (X 0 ⇔ X 1 ⇒ X 0 ⇒ X 1) [ν.name A, A]).mono (k' := K) (by omega)) le_rfl
  have unfolded := ν.reaches_iff (k := K) (by omega) (List.subset_append_right _ _) (List.single_le_sum (by simp))
  have total : ν.Reaches K (((k + 3) * K + 250) * M) A :=
    (step.mp unfolded le_rfl).mp (reaches ν (List.subset_append_left _ _)) (by
      have := Nat.mul_le_mul_left ((k + 3) * K) (show t ≤ M by omega)
      have := A.size_pos
      rw [add_mul _ 250]
      simp [iff, Formula.subst, Formula.size]; omega)
  obtain ⟨old, hold, defined, size⟩ := ν.exists_definitions F
  obtain ⟨new, hnew, sub, cost⟩ := total.extend imitates hold defined
  have few : ν.named.length ≤ (k + 2) * M := by
    have := Nat.mul_le_mul_left (k + 1) (show t ≤ M by omega)
    rw [List.length_append, Formula.length_subformulas, Nat.succ_mul (k + 1)]; omega
  refine ⟨new, ⟨hnew, sub (by simp [plain_eq_self basic])⟩, cost.trans ?_⟩
  exact (Nat.add_le_add_right (size.trans (Nat.mul_le_mul_right 52 few)) _).trans_eq (by ring)

end Superquadratic.UpperBounds
