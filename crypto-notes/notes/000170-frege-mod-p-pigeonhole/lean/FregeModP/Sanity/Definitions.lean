import FregeModP.Statements
import FregeModP.Background.Indicators
import FregeModP.Background.Subformulas
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Subspaces
/-! # The definitions mean what the paper says, also where it words them differently -/
noncomputable section
namespace FregeModP
open ProofSystems Module Formula
variable {p : ℕ} {V W Ω : Type}

/-- For parity gates the exponent is 1/12. -/
theorem ε_two : ε 2 = 1 / 12 := by
  rw [ε, show ((2 : ℕ) + 2 : ℝ) = 2 ^ 2 by norm_num, Real.logb_two_two_pow]
  norm_num

/-- Size, depth and value of MOD₁(x₀, x₁ ∨ x₂ ∨ ¬x₀) ∨ (x₁ ∧ ¬(x₂ ∧ 1)), with a parity gate. -/
theorem formula_example :
    let A : Formula 2 (Fin 3) := or (mod 1 [var 0, or (var 1) (or (var 2) (not (var 0)))])
      (and (var 1) (not (and (var 2) (const true))))
    A.size = 15 ∧ A.depth = 3 ∧ A.eval ![false, true, true] = true ∧ A.eval ![true, true, true] = false := by
  simp [size, depth, eval, isOr, isAnd]
  decide

/-- From a formula and its negation, infer 0. -/
def Rule.contradiction (p : ℕ) : Rule p := ⟨[var 0, not (var 0)], const false, fun x => by simp [eval]⟩

/-- The lines x, ¬x and 0 refute the clauses x and ¬x, in depth 0 and size 4. -/
theorem refutation_example (p : ℕ) :
    System.RefutesInSize [.contradiction p] ([[(0, true)], [(0, false)]] : CNF ℕ) 0 4 := by
  refine ⟨[const false, not (var 0), var 0], ⟨?_, .head _, by simp [depth]⟩, by simp [proofSize, size]⟩
  have last := System.Infers.rule (F := [.contradiction p])
    (Hypothesis := fun A => ∃ C ∈ ([[(0, true)], [(0, false)]] : CNF ℕ), A.IsClause C) (fun _ => var 0) (.head _)
  simp only [Rule.contradiction, List.map, subst] at last
  refine ((Derivation.nil.cons (.hypothesis ?_) (List.nil_subset _)).cons (.hypothesis ?_) (List.nil_subset _)).cons
    last (by simp)
  exacts [⟨_, .head _, .inr (by simp [disjuncts, literal, eq_comm])⟩,
    ⟨_, .tail _ (.head _), .inr (by simp [disjuncts, literal, eq_comm])⟩]

/-- The depth of a disjunction is one more than the largest depth of its disjuncts, and likewise for conjunctions. -/
theorem depth_le_succ_iff {s : Bool} {A : Formula p V} (gate : if s then A.isOr else A.isAnd) (d : ℕ) :
    A.depth ≤ d + 1 ↔ ∀ C ∈ A.operands s, C.depth ≤ d := by
  have single (B : Formula p V) (h : ¬if s then B.isOr else B.isAnd) : B.operands s = [B] := by
    cases B <;> cases s <;> simp_all [operands, isOr, isAnd]
  induction A with
  | or A B ihA ihB | and A B ihA ihB =>
    have := single A
    have := single B
    rw [depth]
    cases s <;> first | cases gate; done | (simp only [operands]; grind)
  | _ => cases s <;> cases gate

/-- ρ(k, k') = dim B_k - dim (B_k ∩ I_k'). -/
theorem Equations.rank_eq [Fact p.Prime] [Fintype Ω] (E : Equations p Ω) (k k' : ℕ) :
    E.rank k k' = finrank (ZMod p) (E.B k) - finrank (ZMod p) ↥(E.B k ⊓ E.I k') := by
  have := Submodule.finrank_map_add_finrank_inf_ker (E.I k').mkQ (E.B k)
  rw [Submodule.ker_mkQ] at this
  exact Nat.eq_sub_of_add_eq this

/-- **The rank counts the fakes that survive**, as Part I defines them. A list of points is a vector of multiplicities.
The fakes of degree `k'` are the lists over which every test sums to zero, and two lists are equal in degree `k` if
every function of that degree sums to zero over their difference. -/
theorem Equations.rank_eq_survivors [Fact p.Prime] [Fintype Ω] (E : Equations p Ω) (k k' : ℕ) :
    E.rank k k' = finrank (ZMod p) ((E.I k').perp.map (E.B k).perp.mkQ) := by
  have survivors := Submodule.finrank_map_add_finrank_inf_ker (E.B k).perp.mkQ (E.I k').perp
  rw [Submodule.ker_mkQ, inf_comm, ← Submodule.perp_sup] at survivors
  have := Submodule.finrank_add_finrank_perp (E.I k')
  have := Submodule.finrank_add_finrank_perp (E.B k ⊔ E.I k')
  have := Submodule.finrank_sup_add_finrank_inf_eq (E.B k) (E.I k')
  rw [E.rank_eq]
  omega

/-- An interpretation derives the clauses from the equations. So if these have a solution, the CNF is satisfiable. -/
theorem Equations.Interprets.satisfiable [Fact p.Prime] {E : Equations p Ω} {c : ℕ} {Φ : CNF V} (h : E.Interprets c Φ)
    {ω : Ω} (solution : ∀ f ∈ E.I c, f ω = 0) : Φ.Satisfiable := by
  obtain ⟨X, -, follows⟩ := h
  refine ⟨(X · ω), fun C hC => by_contra fun fails => ?_⟩
  let vanishing := LinearMap.ker (LinearMap.proj ω : (Ω → ZMod p) →ₗ[ZMod p] ZMod p)
  have literals : .span (ZMod p) {indicator p (X l.1 · = l.2) | l ∈ C} ≤ vanishing := Submodule.span_le.2 <| by
    rintro _ ⟨l, hl, rfl⟩
    exact (indicator_apply ..).trans (ite_eq_right fun h => fails ⟨l, hl, h⟩)
  exact one_ne_zero (α := ZMod p) <| sup_le (c := vanishing) solution
    (Submodule.mul_le.2 fun h _ g hg => mul_eq_zero_of_right (h ω) (literals hg)) (follows C hC)

/-! ## Further variables do not help -/

section
variable {σ : W → Formula p V} (atoms : ∀ w, (∃ v, σ w = var v) ∨ σ w = const false)
include atoms

/-- Substituting variables and constants does not change the shape of a formula. -/
theorem shape_subst (A : Formula p W) :
    (A.subst σ).size = A.size ∧ (A.subst σ).depth = A.depth ∧ (A.subst σ).isOr = A.isOr ∧
      (A.subst σ).isAnd = A.isAnd ∧ (A.subst σ).disjuncts = A.disjuncts.map (subst σ) := by
  induction A with
  | var w => rcases atoms w with ⟨v, h⟩ | h <;> simp [subst, h, size, depth, isOr, isAnd, disjuncts]
  | mod r args ih =>
    have sizes := List.map_congr_left (f := size ∘ subst σ) fun A hA => (ih A hA).1
    have depths := List.map_congr_left (f := depth ∘ subst σ) fun A hA => (ih A hA).2.1
    simp only [subst, size, depth, isOr, isAnd, disjuncts, List.map_map, sizes, depths, List.map_cons, List.map_nil,
      and_self]
  | _ => simp [subst, size, depth, disjuncts, *]; exact ⟨rfl, rfl⟩

end

/-- The lines of a refutation use the variables of the CNF. Allowing further variables `W` would change nothing, since
they can be set to 0. -/
theorem further_variables {F : System p} {Φ : CNF V} {d : ℕ} {S : ℝ} (bound : F.NeedsSize Φ d S) (f : V ↪ W) :
    F.NeedsSize (Φ.map fun C => C.map fun l => (f l.1, l.2)) d S := by
  obtain ⟨σ, atoms, inverse⟩ :
      ∃ σ : W → Formula p V, (∀ w, (∃ v, σ w = var v) ∨ σ w = const false) ∧ ∀ v, σ (f v) = var v := by
    classical
    exact ⟨fun w => if h : ∃ v, f v = w then var h.choose else const false, fun w => by dsimp only; split <;> simp,
      fun v => by simp⟩
  have literals (l : Literal V) : (literal (f l.1, l.2)).subst σ = literal l := by
    obtain ⟨v, _ | _⟩ := l <;> simp [literal, subst, inverse]
  rintro lines ⟨derivation, false_mem, depth_le⟩
  have same_size : proofSize (lines.map (subst σ)) = proofSize lines := by
    simp [proofSize, Function.comp_def, shape_subst atoms]
  refine same_size ▸ bound _ ⟨derivation.map _ fun premises A infers => ⟨_, ?_, List.Subset.refl _⟩,
    List.mem_map.2 ⟨_, false_mem, by rw [subst]⟩, by simpa [shape_subst atoms] using depth_le⟩
  cases infers with
  | hypothesis h =>
    obtain ⟨_, mem, clause⟩ := h
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 mem
    refine .hypothesis ⟨C, hC, clause.imp (fun h => by simp_all [subst]) fun h B => ?_⟩
    simp only [shape_subst atoms, List.mem_map, h, exists_exists_and_eq_and, literals]
  | modAxiom h => exact .modAxiom (h.subst σ)
  | rule τ hr => simpa [subst_subst, Function.comp_def] using System.Infers.rule (fun i => (τ i).subst σ) hr

end FregeModP
