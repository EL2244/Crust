import DeterminantPCP.Verifier.Tests
import DeterminantPCP.Directions.Degree
import DeterminantPCP.Tests.Interpolation

/-! # The honest proof has degree 10 and passes every test (Section 8.2) -/

noncomputable section

namespace DeterminantPCP.Verifier

variable {F V ρ : Type} [Field F] [Fintype ρ] {A : V → F} {G : (Fin 3 → V) → ρ → F}

/-- The honest proof: three copies of `A`, and the Hadamard encoding of the certificate `G`. -/
def honest (A : V → F) (G : (Fin 3 → V) → ρ → F) (x : Place F V ρ) : Fin 4 → F :=
  ![A (x.1 0), A (x.1 1), A (x.1 2), x.2 ⬝ᵥ G x.1]

theorem honest_castSucc (x : Place F V ρ) : ∀ b : Fin 3, honest A G x b.castSucc = A (x.1 b)
  | 0 | 1 | 2 => rfl

theorem honest_last (x : Place F V ρ) : honest A G x 3 = x.2 ⬝ᵥ G x.1 := rfl

variable [AddCommGroup V] [Module F V]

/-- The honest proof has the degree of `G` plus that of `v`, which is 0 if `v` stays fixed and 1 if it moves. -/
theorem degreeAlong_honest {h : Place F V ρ} {d : ℕ} (hA : ∀ b, DegreeAlong F A 1 (h.1 b)) (hG : DegreeAlong F G 9 h.1)
    (hv : DegreeAlong F (fun x : Place F V ρ => x.2) d h) : DegreeAlong F (honest A G) (d + 9) h :=
  have block (b : Fin 3) : DegreeAlong F (fun x : Place F V ρ => A (x.1 b)) (d + 9) h :=
    .mono (.comp (LinearMap.proj b ∘ₗ LinearMap.fst F (Fin 3 → V) (ρ → F)) (hA b)) (by omega)
  .pi fun
    | 0 => block 0
    | 1 => block 1
    | 2 => block 2
    | 3 => hv.dotProduct (hG.comp (LinearMap.fst F (Fin 3 → V) (ρ → F)))

variable [Fintype F] [Finite V] {I : Identity F V ρ} {H : Law V}

variable (F ρ) in
/-- The directions of Theorem 8.2: each block moves in a direction of `H`, and `v` in any direction. -/
def directions (H : Law V) : Law (Place F V ρ) := (H.iid (Fin 3)).prod (unif (ρ → F))

/-- **Completeness.** -/
theorem completeness (large : 11 ≤ Fintype.card F) (solvable : I.HasLowDegreeSolution H) :
    ∃ f, (∀ h ∈ (directions F ρ H).support, DegreeAlong F f 10 h) ∧ violation (verifier I H) f = 0 := by
  obtain ⟨A, G, solved, hA, hG⟩ := solvable
  have low {h : Place F V ρ} {d} (mem : h.1 ∈ (H.iid (Fin 3)).support) :=
    degreeAlong_honest (h := h) (d := d) (fun b => hA _ (Law.mem_support_pi.1 mem b)) (hG _ (Law.mem_support_pi.1 mem))
  refine ⟨honest A G, fun h mem => low (Law.mem_support_prod.1 mem).1
    (DegreeAlong.linear (LinearMap.snd F (Fin 3 → V) (ρ → F))), ?_⟩
  refine (Law.ex_congr _ (forall_tests (violation · (honest A G) = 0) (fun b => ?_) ?_ ?_ (fun b => ?_) ?_)).trans
    (Law.ex_const _ _)
  · rw [violation_consistency]
    exact Law.pr_eq_zero _ fun p => not_not.2 (honest_castSucc p.1 b)
  · simp [violation_additivity, honest_last, add_dotProduct]
  · simp [violation_homogeneity, honest_last, smul_dotProduct]
  · rw [violation_degree]
    refine rejection_eq_zero large fun _ mem => ?_
    obtain ⟨h, hh, rfl⟩ := Law.mem_support_map.1 mem
    exact (low (h := (h, 0)) (d := 0) hh fun x => ⟨fun _ => x.2, by simp⟩).apply b
  · rw [violation_vanishing]
    refine Law.pr_eq_zero _ fun x => not_not.2 ?_
    simp only [honest_castSucc, honest_last, add_dotProduct, add_sub_cancel_left]
    exact solved x.1

end DeterminantPCP.Verifier
