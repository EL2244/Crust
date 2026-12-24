import AaronsonAmbainis.KeyAgreement.Branches
import AaronsonAmbainis.KeyAgreement.Measurements
import AaronsonAmbainis.KeyAgreement.PairsOfOracles

/-!
# Reading the key from a quantum message

Fix the transcript. Let `a e H` be the branches of Alice's state with the oracle `H`, and `v k f H` those of Bob's message for
the key `k`. Alice decodes without the oracle and without error. So for different keys and any *two* oracles,
`⟨a(H), a(H')⟩ ⟨vₖ(H), vⱼ(H')⟩ = 0`. These are two functions of a pair of oracles with disjoint supports, and the first does
not vanish at `(H, H)` if the transcript can occur with `H`. A few queries therefore make the messages for different keys
orthogonal, for all the oracles that are still possible.
-/

noncomputable section
namespace AaronsonAmbainis
open Matrix Shared.Quantum
open scoped Kronecker Real

variable {Ω : ProductSpace} {R M Key E : Type} {F : Key → Type} [Fintype R] [Fintype M] {qA qB : ℕ}

/-- The messages that Bob might send for the key `k`, if the oracle is known to be in `C`. -/
def possibleMessages (v : ∀ k, F k → Ω → Ket M) (C : Set Ω) (k : Key) : Set (Ket M) := {w | ∃ f, ∃ H ∈ C, v k f H = w}

/-- Knowing that the oracle is in `C` is enough to make the messages for different keys orthogonal. -/
def RevealsKey (v : ∀ k, F k → Ω → Ket M) (C : Set Ω) : Prop :=
  ∀ k j, k ≠ j → ∀ u ∈ possibleMessages v C k, ∀ w ∈ possibleMessages v C j, braket u w = 0

/-- The queries of the attacker. -/
theorem exists_tree_revealsKey (a : E → Ω → Ket R) (v : ∀ k, F k → Ω → Ket M)
    (degree_a : ∀ e, DegreeAtMost qA (a e)) (degree_v : ∀ k f, DegreeAtMost qB (v k f))
    (orthogonal : ∀ k j, k ≠ j → ∀ e e' f f' H H', braket (a e H) (a e' H') * braket (v k f H) (v j f' H') = 0) :
    ∃ t : QueryTree Ω (Set Ω), t.DepthAtMost (4 * π ^ 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2)) ∧
      ∀ H, H ∈ t.eval H ∧ ((∃ e, a e H ≠ 0) → RevealsKey v (t.eval H)) := by
  let α (z : Ω.pairs) (e : E) : ℂ := braket (a e (member false z)) (a e (member true z))
  let β (z : Ω.pairs) (p : {p : Sigma F × Sigma F // p.1.1 ≠ p.2.1}) : ℂ :=
    braket (v _ p.1.1.2 (member false z)) (v _ p.1.2.2 (member true z))
  have degree_α : DegreeAtMost (qA + qA) α := .family fun e => ((degree_a e).member false).braket ((degree_a e).member true)
  have degree_β : DegreeAtMost (qB + qB) β :=
    .family fun p => ((degree_v _ _).member false).braket ((degree_v _ _).member true)
  have disjoint (z) : α z = 0 ∨ β z = 0 := or_iff_not_imp_left.2 fun h =>
    have ⟨e, he⟩ := Function.ne_iff.1 h
    funext fun p => (mul_eq_zero.1 (orthogonal _ _ p.2 e e _ _ _ _)).resolve_left he
  choose t depth possible vanishes using exists_tree_for_pairs degree_α degree_β disjoint
  refine ⟨t, fun H => (depth H).trans_eq ?_, fun H => ⟨possible H, ?_⟩⟩
  · rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    push_cast
    congr 1 <;> ring
  · rintro ⟨e, he⟩ k j different _ ⟨f, x, hx, rfl⟩ _ ⟨f', y, hy, rfl⟩
    have nonzero : α (pair H H) ≠ 0 := fun h =>
      he (normSq_eq_zero.1 ((normSq_eq_re _).trans (congrArg Complex.re (congrFun h e))))
    exact congrFun (vanishes H nonzero x hx y hy) ⟨(⟨k, f⟩, ⟨j, f'⟩), different⟩

variable [DecidableEq R] [DecidableEq M] [Fintype Key] [DecidableEq Key] [Nonempty Key]

/-- Let Alice's measurement `D` always find the key `k` from her state `ρ` and the message `σ k`. Then a few queries lead to a
measurement of the message alone that always finds the key, and that does not disturb the joint state. -/
theorem exists_tree_measurement {cA cB : Prop} {ρ : Ω → Op R} {σ : Key → Ω → Op M} {D : Key → Op (R × M)}
    (alice : HasBranches qA cA ρ) (message : ∀ k, HasBranches qB cB (σ k)) (povm : IsPOVM D)
    (correct : ∀ H j k, j ≠ k → expectation (D j) (ρ H ⊗ₖ σ k H) = 0) :
    ∃ t : QueryTree Ω (Key → Op M), t.DepthAtMost (4 * π ^ 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2)) ∧
      ∀ H, ∑ j, (t.eval H j)ᴴ * t.eval H j = 1 ∧
        ∀ j k, ρ H ⊗ₖ conjugate (t.eval H j) (σ k H) = if j = k then ρ H ⊗ₖ σ k H else 0 := by
  obtain ⟨E, _, a, branch_a, sum_a⟩ := alice
  choose F _ v branch_v sum_v using message
  have wrong_key (H j k) (different : j ≠ k) (e f) : D j *ᵥ tensor (a e H) (v k f H) = 0 := by
    refine mulVec_eq_zero_of_impossible (povm.posSemidef j) (ψ := fun p : E × F k => tensor (a p.1 H) (v k p.2 H))
      (.trans (congrArg _ ?_) (correct H j k different)) (e, f)
    ext p q
    simp only [sum_a, sum_v, ketbra_tensor, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have orthogonal (k j) (different : k ≠ j) (e e' f f' H H') :
      braket (a e H) (a e' H') * braket (v k f H) (v j f' H') = 0 := by
    rw [← braket_tensor]
    refine orthogonal_of_distinguishable povm fun i => ?_
    by_cases h : i = k
    exacts [.inr (wrong_key H' i j (h.trans_ne different) e' f'), .inl (wrong_key H i k h e f)]
  choose t depth possible reveals using
    exists_tree_revealsKey a v (fun e => (branch_a e).degree) (fun k f => (branch_v k f).degree) orthogonal
  have measurement (C : Set Ω) : ∃ K : Key → Op M, ∑ j, (K j)ᴴ * K j = 1 ∧
      (RevealsKey v C → ∀ j k, ∀ w ∈ possibleMessages v C k, K j *ᵥ w = if j = k then w else 0) := by
    by_cases h : RevealsKey v C
    · exact (exists_measurement _ h).imp fun K hK => ⟨hK.1, fun _ => hK.2⟩
    · exact (exists_measurement (fun _ => ∅) (by simp)).imp fun K hK => ⟨hK.1, (absurd · h)⟩
  choose K complete reads using measurement
  refine ⟨t.map K, fun H => t.queries_map K H ▸ depth H, fun H => ?_⟩
  rw [t.eval_map]
  refine ⟨complete _, fun j k => ?_⟩
  by_cases zero : ρ H = 0
  · simp [zero]
  · rw [sum_a, sum_ketbra_eq_zero_iff, not_forall] at zero
    simp only [sum_v, conjugate_sum_ketbra, fun f => reads _ (reveals H zero) j k _ ⟨f, H, possible H, rfl⟩]
    split_ifs
    · rfl
    · rw [sum_ketbra_eq_zero_iff.2 fun _ => rfl, kronecker_zero]

end AaronsonAmbainis
