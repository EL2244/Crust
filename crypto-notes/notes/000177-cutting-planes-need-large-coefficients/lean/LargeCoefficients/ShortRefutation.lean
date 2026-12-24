import LargeCoefficients.ShortRefutation.Words
/-!
# The short refutation (Proposition 5.5)

With large coefficients, "the second value is at least the first" is one line. It is derived for one gate after another, in
`O(K)` lines each, and at the output it contradicts the formula.
-/
namespace LargeCoefficients.NumberCircuit
open ProofSystems CuttingPlanes Derives
variable {ι Γ : Type} {C : NumberCircuit ι Γ} {K b T : ℕ}

instance : Nonempty (Var ι Γ K) := ⟨Var.selector K false none⟩

/-- The line `Q_g - P_g ≥ 0`. -/
def claim (K : ℕ) (g : ι ⊕ Γ) : Form (Var ι Γ K) :=
  fun x => word (Var.value K true (some g)) x - word (Var.value K false (some g)) x

variable [DecidableEq ι] [DecidableEq Γ] {Φ : CNF (Var ι Γ K)} {known : Set (Form (Var ι Γ K))}

theorem reuse_claim {g : ι ⊕ Γ} (h : claim K g ∈ known) : Derives Φ known (claim K g) 0 (2 ^ K) :=
  reuse _ h (abs_word_sub_le _ _)

theorem two_pow_le_sq (K : ℕ) : (0 : ℤ) < 2 ^ K ∧ (2 : ℤ) ^ K ≤ (2 ^ K) ^ 2 :=
  ⟨by positivity, le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero⟩

/-- The claim for a gate follows from the claims for its arguments. -/
theorem derives_gate {g : Γ} (clauses : ∀ half, C.gateClauses K half g ⊆ Φ) (args : ∀ side, claim K (C.arg g side) ∈ known) :
    Derives Φ known (claim K (.inr g)) (700 * (K + 1)) (600 * (2 ^ K) ^ 2) := by
  have := two_pow_le_sq K
  have combine (σ) (h : ∀ side more, known ⊆ more →
      Derives Φ more (fun x => claim K (.inr g) x + 2 ^ K * lit σ (!side) x) (300 * (K + 1)) (600 * (2 ^ K) ^ 2)) :
      Derives Φ known (claim K (.inr g)) (700 * (K + 1)) (600 * (2 ^ K) ^ 2) :=
    ((h true _ .rfl).cut <| (h false _ (Set.subset_insert ..)).cut <|
      (of_cases (σ := σ) (by simp [claim])).weaken le_rfl (by omega)).weaken (by omega) le_rfl
  cases op : C.op g <;> simp only [gateClauses, op, conj_subset, List.append_subset] at clauses
  case add =>
    exact ((((of_adder (clauses false) true).add (of_adder (clauses true) false)).add (reuse_claim (args false))).add
      (reuse_claim (args true))).as (fun x => by simp [claim, sign]; ring) (by omega) (by omega)
  case max =>
    -- For the argument that the first half selects, `P_g ≤ P_arg ≤ Q_arg ≤ Q_g`.
    exact combine (Var.selector K false (some (.inr g))) fun side more sub =>
      (((ge_of_adder (clauses false side).1 (clauses false side).2).add (reuse_claim (sub (args side)))).add
        (le_of_adder (clauses true side).1)).as (fun x => by simp only [claim]; ring) (by omega) (by omega)
  case min =>
    -- The same chain, for the argument that the second half selects.
    exact combine (Var.selector K true (some (.inr g))) fun side more sub =>
      (((le_of_adder (clauses false side).1).add (reuse_claim (sub (args side)))).add
        (ge_of_adder (clauses true side).1 (clauses true side).2)).as
        (fun x => by simp only [claim]; ring) (by omega) (by omega)

theorem derives_node {g : ι ⊕ Γ} (clauses : C.nodeClauses K b g ⊆ Φ)
    (args : ∀ g' side, g = .inr g' → claim K (C.arg g' side) ∈ known) :
    Derives Φ known (claim K g) (700 * (K + 1)) (600 * (2 ^ K) ^ 2) := by
  have := two_pow_le_sq K
  obtain i | g := g
  · exact (of_bitwiseLE clauses).weaken (by omega) (by omega)
  · exact derives_gate (conj_subset.1 clauses) fun side => args g side rfl

/-- At the output, `T ≤ P_out ≤ Q_out ≤ T - 1`. -/
theorem derives_contradiction (pos : 0 < T) (fits : T < 2 ^ K) (clauses : C.outputClauses K T ⊆ Φ)
    (out : claim K C.out ∈ known) : Derives Φ known (fun _ => -1) (700 * (K + 1)) (600 * (2 ^ K) ^ 2) := by
  have := two_pow_le_sq K
  simp only [outputClauses, List.append_subset] at clauses
  obtain ⟨⟨⟨lower, above⟩, upper⟩, below⟩ := clauses
  exact (((((of_constant lower fits true).add (le_of_adder above)).add (reuse_claim out)).add (le_of_adder below)).add
    (of_constant upper (by omega) false)).as (fun x => by simp [claim, sign]; omega) (by omega) (by omega)

/-- **Proposition 5.5,** for any circuit: a refutation of linear length, with numbers of `2K + O(1)` bits. -/
theorem short_refutation [Fintype ι] [Fintype Γ] [Complexity.Coded ι] [Complexity.Coded Γ] (C : NumberCircuit ι Γ) (b : ℕ)
    (pos : 0 < T) (fits : T < 2 ^ K) : ∃ lines, Refutation (C.formula K b T) lines ∧ lines.length ≤ 700 * volume ι Γ K ∧
      ∀ I ∈ lines, (∀ v, |I.coeff v| < 2 ^ (2 * K + 11)) ∧ |I.bound| < 2 ^ (2 * K + 11) := by
  obtain ⟨nodes, output⟩ := List.append_subset.1 (List.Subset.refl (C.formula K b T))
  obtain ⟨lines, refutation, length, coefficients⟩ := Derives.refutation <| inOrder C.rank (claim K)
    (fun g _ earlier => derives_node (conj_subset.1 nodes g) fun g' side h => earlier _ (h ▸ C.acyclic g' side))
    fun _ all => derives_contradiction pos fits output (all _)
  have := two_pow_le_sq K
  refine ⟨lines, refutation, length.trans_eq (by rw [volume]; ring), fun I hI =>
    ⟨fun v => ((coefficients I hI).1 v).trans_lt ?_, (coefficients I hI).2.trans_lt ?_⟩⟩ <;>
  rw [pow_add, pow_mul'] <;> omega

end LargeCoefficients.NumberCircuit
