import DepthHierarchy.Arithmetic.FalseClause
import DepthHierarchy.Arithmetic.Unprovable.Witnessing
import DepthHierarchy.Arithmetic.Unprovable.Collapse
import DepthHierarchy.Adversary.Ordering
/-!
# Induction at level `d + 1` cannot find a false clause after `d` lifts (Section 17.4)

Suppose that the search for a false clause of `η_d(a)` reduces to a problem `Q` that this theory proves total.

1. A fixed finite set of requests finds a solution of `Q` (`witnessing`).
2. Undoing the `d` lifts turns the quantifiers of levels `1` to `d` into shallow trees (`exists_evaluation`).
3. The adversary for the ordering principle can then meet all the requests (`ensure_all`).
4. The reduction turns the solution into a false clause, which the adversary never shows (`not_forces_solution`).

The paper obtains the first step from the witnessing theorem of Buss and Krajíček. Here it is proved directly, by building a model.
The files of the folder are best read in the order `Bounded`, `Forcing`, `Requests`, `Limit`, `Truth`, `Witnessing`, `Answers`,
`Collapse`.
-/
namespace DepthHierarchy.Arithmetic
open ProofSystems Complexity Unprovable

namespace Unprovable

theorem eval_of_reaches {V β : Type} {T : DecisionTree V β} {π b} {ξ : V → Bool} (h : Reaches T π b)
    (agree : ∀ l ∈ π, ξ l.1 = l.2) : T.eval ξ = b := by
  induction T with
  | leaf a => exact h
  | query y next ih =>
    obtain ⟨c, hc, h⟩ := h
    rw [DecisionTree.eval, agree _ hc]
    exact ih c h

/-- A locally consistent partial assignment can be completed so as to satisfy any one clause. -/
theorem exists_completion {τ : ThreeCNF} {π} (hπ : LocallyConsistent τ.toCNF π) (c : τ.Clause) :
    ∃ ξ : τ.Var → Bool, (∀ l ∈ π, ξ l.1 = l.2) ∧ ¬τ.Falsifies ξ c := by
  classical
  obtain ⟨⟨y, s⟩, hl, open_lit⟩ := hπ.safe _ (τ.clause_mem c)
  obtain ⟨j, hj⟩ := ThreeCNF.mem_clause.1 hl
  refine ⟨fun v => if (v, !s) ∈ π then !s else s, ?_, fun h => h j (by rw [hj]; exact ite_eq_right open_lit)⟩
  rintro ⟨v, b⟩ h
  have := hπ.one_value _ h
  cases b <;> cases s <;> simp_all

/-- No locally consistent partial assignment confirms a solution of `Q` and also determines the clause that it leads to. -/
theorem not_forces_solution {τ : ThreeCNF} {Q : Formula 2} {k ℓ b y : ℕ} (hQ : IsSigma 1 Q) (R : SearchReduction τ Q k) {π c L}
    (hπ : LocallyConsistent τ.toCNF π) (bits : ∀ x b, (Gate.bit x, b) ∈ L → Reaches (R.oracle x) π b)
    (input : Reaches R.input π b) (reaches : Reaches (R.solution y) π c) : ¬Forces ℓ L Q ![b, y] true := by
  intro forces
  obtain ⟨ξ, agree, satisfied⟩ := exists_completion hπ c
  rw [← eval_of_reaches reaches agree] at satisfied
  rw [← eval_of_reaches input agree] at forces
  refine satisfied (R.correct ξ y <| holds_iff_sat.2
    ((forces.sat (isBounded_of_inClass hQ) (Nat.le_zero.1 (rank_le_of_isSigma hQ)) fun x b h => ?_).2 rfl))
  rw [eval_of_reaches (bits x b h) agree]

/-- For `f` requests of size `s` and an input of `k` digits, the answers have at most `ℓ` digits. The widths and heights are
governed by one number `X`. Both are polynomial in `k`, so a larger power of `k` gives enough shares and enough points. -/
theorem exists_parameters {s f : ℕ} (hs : 1 ≤ s) (hf : f ≤ s) : ∃ e : ℕ, ∀ a k : ℕ, (k + 2) ^ e < a → ∃ ℓ X : ℕ,
    ℓ = (k + 2) ^ s ^ f ∧ k ≤ X ∧ f ≤ X ∧ ℓ * s ≤ X ∧ (ℓ + 2) ^ s ≤ X ∧ 2 ^ 18 * X ^ 3 ≤ a ∧ f * (X * (16 * X)) + 2 * k ≤ a / 2 := by
  refine ⟨(s ^ f + 1) * s * 21, fun a k large => ?_⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (k + 2) ^ s ^ f := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (ℓ * (k + 2)) ^ s := ⟨_, rfl⟩
  have kℓ : k + 2 ≤ ℓ := hℓ ▸ Nat.le_self_pow (Nat.pow_pos hs).ne' _
  have ℓsX : ℓ * s ≤ X := by
    rw [hX, Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.lt_pow_self (by omega)).le
  have kX : k + 2 ≤ X := by have := Nat.le_mul_of_pos_right ℓ hs; omega
  have fX : f ≤ X := by have := Nat.le_mul_of_pos_left s (show 0 < ℓ by omega); omega
  have wX : (ℓ + 2) ^ s ≤ X := hX ▸ Nat.pow_le_pow_left (by rw [Nat.mul_add]; omega) s
  have Xa : 2 ^ 18 * X ^ 3 ≤ a := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_succ (k + 2), ← hℓ, ← hX] at large
    calc 2 ^ 18 * X ^ 3 ≤ X ^ 18 * X ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 18)
      _ ≤ a := by rw [← Nat.pow_add]; exact large.le
  refine ⟨ℓ, X, hℓ, by omega, fX, ℓsX, wX, Xa, ?_⟩
  have := Nat.mul_le_mul_right (X * (16 * X)) fX
  have := Nat.le_self_pow (n := 3) (by omega) X
  have : X * (X * (16 * X)) = 16 * X ^ 3 := by ring
  omega

end Unprovable

/-- **Theorem 17.5.** A reduction from the search for a false clause of `η_d(a)` to a problem that is provably total at level
`d + 1` has complexity `a^Ω(1)`. -/
theorem no_short_reduction (d : ℕ) {Q : Formula 2} (hQ : IsSigma 1 Q) (total : ProvesTotal (d + 1) Q) :
    ∃ c : ℕ, ∀ a k : ℕ, SearchReduction (eta d a) Q k → a ≤ (k + 2) ^ c := by
  obtain ⟨F, solves⟩ := witnessing hQ total
  obtain ⟨s, hs, hF, small⟩ : ∃ s, 1 ≤ s ∧ F.card ≤ s ∧ ∀ x ∈ F, x.size ≤ s :=
    ⟨F.sup Name.size + F.card + 1, by omega, by omega, fun x hx => by have := Finset.le_sup (f := Name.size) hx; omega⟩
  obtain ⟨e, parameters⟩ := exists_parameters hs hF
  refine ⟨e, fun a k R => by_contra fun large => ?_⟩
  obtain ⟨ℓ, X, hℓ, kX, FX, ℓsX, wX, Xa, room⟩ := parameters a k (not_le.1 large)
  -- Collapse the quantifiers, and ask for the input `b`.
  obtain ⟨E⟩ := exists_evaluation R.oracle small (fun v => (R.oracle_shallow v).trans (by omega)) FX ℓsX wX Xa
  obtain ⟨H, S⟩ := OP.consistent a
  have shallow := (E.σ.depth_tree _).trans R.input_shallow
  obtain ⟨π₀, b, hπ₀, -, few₀, reads⟩ := ask S (E.σ.tree R.input) S.empty (by rw [List.length_nil]; omega)
  rw [List.length_nil] at few₀
  have b_short : b.size ≤ k := by
    obtain ⟨ξ, agree, -⟩ := exists_completion (E.preserves _ (consistent_answers S hπ₀)) ((R.solution 0).eval fun _ => true)
    exact eval_of_reaches ((E.σ.reaches_tree _ _ _).1 reads) agree ▸ R.input_short ξ
  -- Let the adversary meet the requests. Its answers confirm a solution `y`.
  obtain ⟨c, input, short, π, hπ, sub₀, few, met⟩ := ensure_all (d := d) (K := k + 2) S hπ₀ E.shallow (by omega)
    (b_short.trans (by omega)) hs (Nat.mul_le_mul_right _ wX) F small (by omega)
    fun x hx g hg => E.decides g (mem_layers_gates hx hg)
  obtain ⟨y, forces⟩ := solves ℓ _ c (hℓ ▸ short) (met π hπ (List.Subset.refl _))
  rw [input] at forces
  -- Ask which clause `y` leads to.
  obtain ⟨π', clause, hπ', sub, -, reaches⟩ := ask S (E.σ.tree (R.solution y)) hπ
    (by have := (E.σ.depth_tree _).trans (R.solution_shallow y); omega)
  exact not_forces_solution hQ R (E.preserves _ (consistent_answers S hπ'))
    (fun x b h => (E.inputs (.bit x) rfl _ b).1 (Reaches.mono h (answers_mono sub)))
    ((E.σ.reaches_tree _ _ _).1 (reads.mono (answers_mono (List.Subset.trans sub₀ sub)))) ((E.σ.reaches_tree _ _ _).1 reaches) forces

end DepthHierarchy.Arithmetic
