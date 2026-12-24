import Shared.ProofSystems.Derivation.Basic
import Superquadratic.Definitions.ExtendedFrege
/-!
# Proofs stay within the language of the system

The rules of a system do not look inside a subformula whose main connective is foreign to them. So a new variable can take
its place, and the proof becomes no longer.
-/
namespace Superquadratic.UpperBounds
open ProofSystems ProofSystems.Frege
variable {F : System} {basis : List Connective} {p : ℕ} {A : Formula ℕ} {lines : List (Formula ℕ)}

/-- Replaces every maximal subformula whose main connective is not in the basis by the variable p. -/
def restrict (basis : List Connective) (p : ℕ) : Formula ℕ → Formula ℕ
  | .var v => .var v
  | .const c => if .const c ∈ basis then .const c else .var p
  | .not A => if .not ∈ basis then ∼(restrict basis p A) else .var p
  | .and A B => if .and ∈ basis then restrict basis p A ⋏ restrict basis p B else .var p
  | .or A B => if .or ∈ basis then restrict basis p A ⋎ restrict basis p B else .var p
  | .imp A B => if .imp ∈ basis then restrict basis p A ⇒ restrict basis p B else .var p

theorem over_restrict (A : Formula ℕ) : (restrict basis p A).Over basis := by
  fun_induction restrict basis p A <;> simp [Formula.Over, *]

theorem size_restrict_le (A : Formula ℕ) : (restrict basis p A).size ≤ A.size := by
  fun_induction restrict basis p A <;> simp only [Formula.size] <;> omega

theorem vars_restrict (A : Formula ℕ) : (restrict basis p A).vars ⊆ p :: A.vars := by
  fun_induction restrict basis p A <;> simp only [Formula.vars] <;> grind

theorem restrict_subst {C : Formula ℕ} (h : C.Over basis) (σ : ℕ → Formula ℕ) :
    restrict basis p (C.subst σ) = C.subst fun v => restrict basis p (σ v) := by
  induction C <;> simp_all [Formula.Over, Formula.subst, restrict]

theorem restrict_eq_self (h : A.Over basis) : restrict basis p A = A := by
  simpa [restrict] using restrict_subst (p := p) h .var

theorem proofSize_restrict_le (lines : List (Formula ℕ)) : proofSize (lines.map (restrict basis p)) ≤ proofSize lines := by
  induction lines with
  | nil => exact le_rfl
  | cons A _ ih => exact Nat.add_le_add (size_restrict_le A) ih

theorem infers_restrict (within : ∀ R ∈ F, ∀ C ∈ R.conclusion :: R.premises, C.Over basis) {premises line}
    (h : F.Infers (fun _ => False) premises line) :
    F.Infers (fun _ => False) (premises.map (restrict basis p)) (restrict basis p line) := by
  cases h with
  | hypothesis none => exact none.elim
  | @rule R σ hR =>
    rw [restrict_subst (within R hR _ (.head _)), List.map_map,
      List.map_congr_left fun C hC => (Function.comp_apply ..).trans (restrict_subst (within R hR C (.tail _ hC)) σ)]
    exact .rule _ hR

/-- A proof of a formula of the language can be written in the language. -/
theorem proof_within (hF : F.Complete basis) (hA : A.Over basis) (h : F.Proof A lines) :
    ∃ lines', F.Proof A lines' ∧ (∀ L ∈ lines', L.Over basis) ∧ proofSize lines' ≤ proofSize lines ∧
      lines'.length = lines.length :=
  ⟨lines.map (restrict basis 0),
    ⟨h.1.map _ fun _ _ infers => ⟨_, infers_restrict hF.rules_over infers, List.Subset.refl _⟩,
      restrict_eq_self (p := 0) hA ▸ List.mem_map_of_mem h.2⟩,
    List.forall_mem_map.2 fun L _ => over_restrict L, proofSize_restrict_le _, List.length_map _⟩

/-- The same for extended Frege proofs. -/
theorem extendedProof_within (hF : F.Complete basis) (and_mem : .and ∈ basis) (hA : A.Over basis)
    (h : ExtendedProof F A lines) :
    ∃ lines', ExtendedProof F A lines' ∧ (∀ L ∈ lines', L.Over basis) ∧ proofSize lines' ≤ proofSize lines := by
  obtain ⟨p, new⟩ := Infinite.exists_notMem_finset (lines.flatMap Formula.vars).toFinset
  rw [List.mem_toFinset] at new
  refine ⟨lines.map (restrict basis p), ⟨?_, restrict_eq_self (p := p) hA ▸ List.mem_map_of_mem h.2⟩,
    List.forall_mem_map.2 fun L _ => over_restrict L, proofSize_restrict_le _⟩
  replace h := h.1
  induction h with
  | nil => exact .nil
  | infer _ infers earlier ih =>
    exact .infer (ih fun mem => new (List.mem_append_right _ mem)) (infers_restrict hF.rules_over infers)
      (List.map_subset _ earlier)
  | @name earlier v B _ fresh ih =>
    have ne : v ≠ p := fun eq => new (List.mem_append_left _ (by simp [iff, Formula.vars, eq]))
    have kept (C) (hC : v ∉ C.vars) : v ∉ (restrict basis p C).vars := fun mem => by
      simpa [ne, hC] using vars_restrict C mem
    rw [List.map_cons, show restrict basis p (iff (.var v) B) = iff (.var v) (restrict basis p B) by
      simp [iff, restrict, hF.not_mem, hF.or_mem, and_mem]]
    simp only [List.forall_mem_cons] at fresh
    refine .name v _ (ih fun mem => new (List.mem_append_right _ mem)) ?_
    simp only [List.forall_mem_cons, List.forall_mem_map]
    exact ⟨fresh.1, kept _ fresh.2.1, fun C hC => kept C (fresh.2.2 C hC)⟩

end Superquadratic.UpperBounds
