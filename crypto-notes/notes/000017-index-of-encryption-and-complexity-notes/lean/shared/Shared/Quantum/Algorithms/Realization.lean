import Shared.Quantum.Algorithms.Implementation

/-! # From Gram matrices to algorithms

Every sequence of Gram matrices that are linked by queries comes from an algorithm (Barnum, Saks and Szegedy). -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {K Q ι κ Out : Type} [Fintype Q] [DecidableEq Q] [Fintype ι] [Fintype κ] {O : K → Op Q} {q : ℕ} {G G' : K → K → ℂ}

omit [DecidableEq Q] in
/-- One step fits in every workspace that is large enough. -/
theorem QueryStep.exists_states (h : QueryStep O G G') :
    ∃ n, ∀ (W : Type) [Fintype W] [DecidableEq W], n ≤ Fintype.card W →
      ∃ χ : K → Ket (Q × W), gram χ = G ∧ gram (fun k => O k ⊗ₖ (1 : Op W) *ᵥ χ k) = G' := by
  obtain ⟨W₀, _, X, e, e'⟩ := h
  refine ⟨Fintype.card W₀, fun W _ _ hW => ?_⟩
  have split : W₀ ⊕ Fin (Fintype.card W - Fintype.card W₀) ≃ W := Fintype.equivOfCardEq (by simp [hW])
  refine ⟨fun k z => (split.symm z.2).elim (fun w => X w k) 0 z.1, ?_, ?_⟩ <;> ext k l <;>
    rw [gram, braket_eq_sum_snd, ← split.sum_comp, Fintype.sum_sum_type]
  · simp [e, ← Pi.zero_def]
  · simp [e', kronecker_one_mulVec, ← Pi.zero_def]

/-- In a large workspace, unitaries between the queries lead from any family with the first Gram matrix to any family with the
last. -/
theorem QuerySteps.exists_run (h : QuerySteps O q G G') :
    ∃ n, ∀ (W : Type) [Fintype W] [DecidableEq W], n ≤ Fintype.card W → ∀ φ ψ : K → Ket (Q × W), gram φ = G → gram ψ = G' →
      ∃ (U₀ : Op (Q × W)) (U : ℕ → Op (Q × W)), IsUnitary U₀ ∧ (∀ s, IsUnitary (U s)) ∧
        ∀ k, evolve (fun s => U s * O k ⊗ₖ (1 : Op W)) q *ᵥ U₀ *ᵥ φ k = ψ k := by
  induction q generalizing G' with
  | zero =>
    refine ⟨0, fun W _ _ _ φ ψ hφ hψ => ?_⟩
    obtain ⟨U₀, hU₀, e⟩ := exists_unitary_of_gram_eq (hφ.trans (Eq.trans h hψ.symm))
    exact ⟨U₀, fun _ => 1, hU₀, fun _ => isUnitary_one, fun k => by rw [evolve_zero, one_mulVec, e]⟩
  | succ q ih =>
    obtain ⟨M, before, last⟩ := h
    obtain ⟨n, run⟩ := ih before
    obtain ⟨m, states⟩ := last.exists_states
    refine ⟨n + m, fun W _ _ hW φ ψ hφ hψ => ?_⟩
    obtain ⟨χ, hχ, hχ'⟩ := states W (by omega)
    obtain ⟨U₀, U, hU₀, hU, e⟩ := run W (by omega) φ χ hφ hχ
    obtain ⟨V, hV, e'⟩ := exists_unitary_of_gram_eq (hχ'.trans hψ.symm)
    refine ⟨U₀, fun s => if s < q then U s else V, hU₀, fun s => ?_, fun k => ?_⟩
    · dsimp only; split_ifs; exacts [hU s, hV]
    · rw [evolve_succ_mulVec, evolve_congr (V := fun s => U s * O k ⊗ₖ (1 : Op W)) fun s hs => by simp only [ite_eq_left hs], e]
      simp only [lt_irrefl, ite_false, ← mulVec_mulVec, e']

/-- If `q` queries take a fixed state to `ψ k`, then an algorithm with `q` queries measures `ψ k`. -/
theorem Converts.exists_algorithm [Nonempty Q] [Nonempty κ] {φ : Ket ι} {ψ : K → Ket κ} (h : Converts O q (fun _ => φ) ψ)
    (hφ : IsState φ) (out : κ → Out) :
    ∃ A : QueryAlgorithm Q Out, A.queries = q ∧ ∀ k E, A.prob (O k) E = outcomeProb (ψ k) fun z => E (out z) := by
  classical
  obtain ⟨n, run⟩ := QuerySteps.exists_run h
  obtain ⟨x⟩ := ‹Nonempty Q›
  obtain ⟨z⟩ := ‹Nonempty κ›
  obtain ⟨U₀, U, hU₀, hU, e⟩ := run (κ × Fin (n + 1))
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact n.le_succ.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
    (fun _ => ket (x, z, 0)) (fun k => tensor (ket x) (tensor (ψ k) (ket 0)))
    (by ext; simp [gram, hφ.braket_self]) (by ext; simp [gram, braket_tensor])
  refine ⟨⟨κ × Fin (n + 1), q, U₀ *ᵥ ket (x, z, 0), hU₀.isState_mulVec (isState_ket _), U, hU, fun z => out z.2.1⟩, rfl,
    fun k E => (congrArg (outcomeProb · _) (e k)).trans ?_⟩
  have inner := outcomeProb_tensor (ψ k) (ket (0 : Fin (n + 1))) (fun z => E (out z)) fun _ => True
  have outer := outcomeProb_tensor (ket x) (tensor (ψ k) (ket (0 : Fin (n + 1)))) (fun _ => True) fun z => E (out z.1)
  simp only [true_and, and_true, outcomeProb_true, normSq_ket, one_mul, mul_one] at inner outer
  exact outer.trans inner

/-- An algorithm may apply `V k` to a fixed state and measure the result. -/
theorem QueryImplements.exists_algorithm [Nonempty Q] [Nonempty κ] {V : K → Matrix κ ι ℂ} (h : QueryImplements O V q)
    {φ : Ket ι} (hφ : IsState φ) (out : κ → Out) :
    ∃ A : QueryAlgorithm Q Out, A.queries = q ∧ ∀ k E, A.prob (O k) E = outcomeProb (V k *ᵥ φ) fun z => E (out z) :=
  (h.converts fun _ => φ).exists_algorithm hφ out

/-- A reduction: if `c` queries to `O k` implement the oracle `P k`, then an algorithm for `P` gives one for `O` with `c` times as
many queries. -/
theorem QueryAlgorithm.exists_substitute [Nonempty Q] {R : Type} [Fintype R] [DecidableEq R] (A : QueryAlgorithm R Out)
    {P : K → Op R} {c : ℕ} (h : QueryImplements O P c) :
    ∃ B : QueryAlgorithm Q Out, B.queries = c * A.queries ∧ ∀ k E, B.prob (O k) E = A.prob (P k) E :=
  have := A.start_isState.nonempty
  ((A.converts P A.queries).substitute h.converts).exists_algorithm A.start_isState A.output

end Shared.Quantum
