import Shared.ProofSystems.CuttingPlanes
import Shared.ProofSystems.Resolution.Simulation
/-!
# Cutting planes is sound, and simulates resolution

Every syntactic refutation is a semantic one, and both systems refute exactly the unsatisfiable CNFs.
-/
namespace ProofSystems.CuttingPlanes
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {Φ : CNF V} {lines : List (Inequality V)} {x : V → Bool}

/-- The inequality of a clause says the same as the clause. -/
@[simp] theorem holds_ofClause {C : Clause V} : (ofClause C).Holds x ↔ C.Holds x := by
  have count : ∑ v, (ofClause C).coeff v * (x v).toInt + ∑ v, (if (v, false) ∈ C then (1 : ℤ) else 0)
      = ∑ v, if (v, x v) ∈ C then (1 : ℤ) else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by cases x v <;> simp [ofClause]
  have : (ofClause C).Holds x ↔ 1 ≤ ∑ v, if (v, x v) ∈ C then (1 : ℤ) else 0 := by
    rw [← count]; exact sub_le_iff_le_add
  rw [this]
  constructor
  · intro h
    by_contra hx
    rw [sum_eq_zero fun v _ => ite_eq_right fun hv => hx ⟨_, hv, rfl⟩] at h
    omega
  · rintro ⟨⟨v, b⟩, hl, hb⟩
    refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> simp) (mem_univ v))
    simp only at hb
    simp [hb, hl]

theorem Axiom.holds {I : Inequality V} (h : Axiom Φ I) (hx : Φ.Holds x) : I.Holds x := by
  cases h with
  | clause h => exact holds_ofClause.2 (hx _ h)
  | nonneg v => cases h : x v <;> simp [Inequality.Holds, h]
  | le_one v => cases h : x v <;> simp [Inequality.Holds, h]

/-- A cutting planes refutation is a semantic refutation, with the same lines. -/
theorem Refutation.semantic (h : Refutation Φ lines) : SemanticRefutation Φ lines := by
  refine ⟨?_, h.2⟩
  rw [← List.map_id lines]
  refine h.1.map id fun ps K hr => ?_
  cases hr with
  | given h => exact ⟨[], .given h, by simp⟩
  | add I J =>
    refine ⟨[I, J], .implied fun x hI hJ => ?_, by simp⟩
    simpa only [id, Inequality.Holds, add_mul, sum_add_distrib] using add_le_add hI hJ
  | multiply I hc =>
    refine ⟨[I, I], .implied fun x hI _ => ?_, by simp⟩
    simpa only [id, Inequality.Holds, mul_assoc, mul_sum] using mul_le_mul_of_nonneg_left hI hc.le
  | @divide a b c hc =>
    refine ⟨[⟨fun v => c * a v, b⟩, ⟨fun v => c * a v, b⟩], .implied fun x hI _ => ?_, by simp⟩
    simp only [id, Inequality.Holds, mul_assoc, ← mul_sum] at hI ⊢
    exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul hc (by linarith))

/-- **Soundness.** -/
theorem SemanticRefutation.sound (h : SemanticRefutation Φ lines) : ¬Φ.Satisfiable := by
  rintro ⟨x, hx⟩
  have := h.1.forall_mem (P := (·.Holds x)) (fun ps K hr hps => by
    cases hr with
    | given h => exact h.holds hx
    | implied h => exact h x (hps _ (by simp)) (hps _ (by simp))) _ h.2
  simp [Inequality.Holds, contradiction] at this

theorem Refutation.sound (h : Refutation Φ lines) : ¬Φ.Satisfiable := h.semantic.sound

theorem ofClause_cons_true {C : Clause V} {v : V} (h : (v, true) ∉ C) : ofClause ((v, true) :: C) =
    ⟨fun u => (ofClause C).coeff u + if u = v then 1 else 0, (ofClause C).bound + 0⟩ := by
  ext u
  · by_cases hu : u = v <;> simp [ofClause, hu, h]; omega
  · simp [ofClause]

theorem ofClause_cons_false {C : Clause V} {v : V} (h : (v, false) ∉ C) : ofClause ((v, false) :: C) =
    ⟨fun u => (ofClause C).coeff u + if u = v then -1 else 0, (ofClause C).bound + -1⟩ := by
  have split (u : V) : (if (u, false) ∈ (v, false) :: C then (1 : ℤ) else 0) =
      (if (u, false) ∈ C then 1 else 0) + if u = v then 1 else 0 := by
    by_cases hu : u = v <;> simp [hu, h]
  ext u
  · by_cases hu : u = v <;> simp [ofClause, hu, h]; omega
  · simp only [ofClause, split, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; omega

theorem imitation (Φ : CNF V) : Resolution.Imitation Φ (Infers Φ) (fun _ => 1) ofClause 2 2 where
  congr A C h := by simp only [ofClause, h]
  clause C h := (DerivableAtCost.infer₀ (.given (.clause h))).mono (by decide)
  add_literal C l h := by
    obtain ⟨v, _ | _⟩ := l
    · rw [ofClause_cons_false h]
      exact .infer₂ (a := 0) (Infers.add (ofClause C) ⟨_, _⟩) (.of_mem (.head _)) (.infer₀ (.given (.le_one v)))
    · rw [ofClause_cons_true h]
      exact .infer₂ (a := 0) (Infers.add (ofClause C) ⟨_, _⟩) (.of_mem (.head _)) (.infer₀ (.given (.nonneg v)))
  cut C v ht hf := by
    -- The sum of the premises says that twice the sum of the literals of `C` is at least 1.
    have add : Infers Φ [ofClause ((v, true) :: C), ofClause ((v, false) :: C)]
        ⟨fun u => 2 * (ofClause C).coeff u, 2 * (ofClause C).bound - 1⟩ := by
      refine cast (congrArg _ ?_) (Infers.add (Φ := Φ) (ofClause ((v, true) :: C)) (ofClause ((v, false) :: C)))
      rw [ofClause_cons_true ht, ofClause_cons_false hf]
      ext u <;> dsimp only
      · split <;> ring
      · ring
    have divide := Infers.divide (Φ := Φ) (ofClause C).coeff (2 * (ofClause C).bound - 1) (c := 2) (by decide)
    rw [show (2 * (ofClause C).bound - 1 + 2 - 1) / 2 = (ofClause C).bound by omega] at divide
    exact .infer₁ (a := 1) divide (.infer add (by simp))

/-- Cutting planes simulates resolution, with a number of lines for each step that is linear in the number of variables. -/
theorem _root_.ProofSystems.Resolution.Refutation.toCuttingPlanes {R : CNF V} (h : Resolution.Refutation Φ R) :
    ∃ lines, CuttingPlanes.Refutation Φ lines ∧ lines.length ≤ (8 * Fintype.card V + 2) * R.length := by
  obtain ⟨lines, hd, hmem, hlen⟩ := (imitation Φ).refutation (literals := univ.toList) (by simp) h
  refine ⟨lines, ⟨hd, by simpa [ofClause, contradiction] using hmem⟩, ?_⟩
  rw [sum_map_one] at hlen
  exact hlen.trans (Nat.mul_le_mul_right _ (by simp; omega))

theorem refutable_iff : (∃ lines, Refutation Φ lines) ↔ ¬Φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.sound, fun h => let ⟨_, h⟩ := Resolution.refutable_iff.2 h; h.toCuttingPlanes.imp fun _ h => h.1⟩

end ProofSystems.CuttingPlanes
