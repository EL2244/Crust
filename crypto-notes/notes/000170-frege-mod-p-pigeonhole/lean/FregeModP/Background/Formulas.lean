import FregeModP.Definitions.ProofSystem
import Shared.ProofSystems.Derivation.Basic
/-! # Induction on formulas, substitution, and soundness -/
namespace FregeModP
open ProofSystems
variable {p : ℕ} {U V W α : Type}

theorem le_sum_map (f : α → ℕ) {l : List α} {a : α} (h : a ∈ l) : f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem foldr_max_le {f : α → ℕ} {l : List α} {d : ℕ} : (l.map f).foldr max 0 ≤ d ↔ ∀ a ∈ l, f a ≤ d := by
  induction l <;> grind

namespace Formula

@[induction_eliminator]
theorem induction {P : Formula p V → Prop} (var : ∀ v, P (var v)) (const : ∀ b, P (const b))
    (not : ∀ A, P A → P (not A)) (or : ∀ A B, P A → P B → P (or A B)) (and : ∀ A B, P A → P B → P (and A B))
    (mod : ∀ r args, (∀ A ∈ args, P A) → P (mod r args)) (A : Formula p V) : P A :=
  Formula.rec (motive_2 := fun l => ∀ A ∈ l, P A) var const not or and mod (by simp) (by simp +contextual) A

theorem size_pos (A : Formula p V) : 0 < A.size := by cases A <;> simp [size]

theorem depth_mod_le {r : ZMod p} {args : List (Formula p V)} {d : ℕ} :
    (mod r args).depth ≤ d + 1 ↔ ∀ A ∈ args, A.depth ≤ d := by
  rw [depth, Nat.add_le_add_iff_right, foldr_max_le]

theorem eval_subst (x : W → Bool) (σ : V → Formula p W) (A : Formula p V) :
    (A.subst σ).eval x = A.eval fun v => (σ v).eval x := by
  induction A with
  | mod r args ih =>
    simp only [subst, eval, List.map_map]
    rw [List.map_congr_left (f := eval x ∘ subst σ) ih]
  | _ => simp [subst, eval, *]

theorem subst_subst (σ : U → Formula p V) (τ : V → Formula p W) (A : Formula p U) :
    (A.subst σ).subst τ = A.subst fun u => (σ u).subst τ := by
  induction A with
  | mod r args ih => simpa [subst] using ih
  | _ => simp [subst, *]

@[simp] theorem eval_literal (x : V → Bool) (l : Literal V) :
    (literal l : Formula p V).eval x = true ↔ x l.1 = l.2 := by
  obtain ⟨v, _ | _⟩ := l <;> simp [literal, eval]

theorem eval_disjuncts (x : V → Bool) (A : Formula p V) : A.eval x = true ↔ ∃ B ∈ A.disjuncts, B.eval x = true := by
  induction A with
  | or A B ihA ihB => simp only [eval, disjuncts, Bool.or_eq_true, ihA, ihB, List.mem_append, or_and_right, exists_or]
  | _ => simp [disjuncts]

theorem IsClause.eval_iff {A : Formula p V} {C : Clause V} (h : A.IsClause C) (x : V → Bool) :
    A.eval x = true ↔ C.Holds x := by
  rcases h with ⟨rfl, rfl⟩ | h
  · simp [eval, Clause.Holds]
  · rw [eval_disjuncts]
    simp only [h, List.mem_map, exists_exists_and_eq_and, eval_literal, Clause.Holds]

end Formula

theorem ModAxiom.eval {A : Formula p V} (h : ModAxiom A) (x : V → Bool) : A.eval x = true := by
  cases h with
  | zero => simp [Formula.eval]
  | nonzero r h => simp [Formula.eval, h.symm]
  | step r args A => cases h : A.eval x <;> simp [Formula.iff, Formula.eval, h, eq_sub_iff_add_eq]

theorem ModAxiom.subst {A : Formula p V} (h : ModAxiom A) (σ : V → Formula p W) : ModAxiom (A.subst σ) := by
  cases h with
  | zero => simpa [Formula.subst] using ModAxiom.zero
  | nonzero r h => simpa [Formula.subst] using ModAxiom.nonzero r h
  | step r args A =>
    simpa [Formula.subst, Formula.iff] using ModAxiom.step r (args.map (Formula.subst σ)) (A.subst σ)

/-- An assignment that satisfies the hypotheses satisfies every line. -/
theorem System.sound {F : System p} {H : Formula p V → Prop} {lines : List (Formula p V)} {x : V → Bool}
    (h : Derivation (F.Infers H) lines) (hx : ∀ A, H A → A.eval x = true) : ∀ A ∈ lines, A.eval x = true := by
  refine h.forall_mem fun premises A infers ih => ?_
  cases infers with
  | hypothesis h => exact hx A h
  | modAxiom h => exact h.eval x
  | @rule r σ _ =>
    rw [Formula.eval_subst]
    exact r.sound _ fun B hB => Formula.eval_subst x σ B ▸ ih _ (List.mem_map_of_mem hB)

/-- Only unsatisfiable CNFs have refutations. -/
theorem System.Refutation.unsatisfiable {F : System p} {Φ : CNF V} {d : ℕ} {lines : List (Formula p V)}
    (h : F.Refutation Φ d lines) : ¬Φ.Satisfiable := by
  rintro ⟨x, hx⟩
  simpa [Formula.eval] using
    System.sound (x := x) h.derivation (fun A ⟨C, hC, hA⟩ => (hA.eval_iff x).2 (hx C hC)) _ h.false_mem

/-- A refutation remains one if there are more clauses, or if a larger depth is allowed. -/
theorem System.Refutation.mono {F : System p} {Φ Ψ : CNF V} {d d' : ℕ} {lines : List (Formula p V)}
    (h : F.Refutation Φ d lines) (hΦ : Φ ⊆ Ψ) (hd : d ≤ d') : F.Refutation Ψ d' lines := by
  refine ⟨h.derivation.mono fun _ _ infers => ?_, h.false_mem, fun A hA => (h.depth_le A hA).trans hd⟩
  cases infers with
  | hypothesis h => exact .hypothesis (h.imp fun C hC => ⟨hΦ hC.1, hC.2⟩)
  | modAxiom h => exact .modAxiom h
  | rule σ h => exact .rule σ h

theorem length_le_proofSize (lines : List (Formula p V)) : lines.length ≤ proofSize lines :=
  (List.length_map _).ge.trans (List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun A _ => A.size_pos))

end FregeModP
