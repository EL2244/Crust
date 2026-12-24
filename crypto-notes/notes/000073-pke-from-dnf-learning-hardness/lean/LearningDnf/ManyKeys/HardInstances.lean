import LearningDnf.Background.Minimax
import LearningDnf.ManyKeys.Instances
import ThreeXors.Background.Circuits.RunningDescriptions
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines
import ThreeXors.IndependentFactors.ShallowCircuit.LabelsOfSmallDepth
import ThreeXors.ThreeObjects.HintProblem.ReductionsBetweenHintProblems

/-! # A hard distribution of instances

The hint problem is hard only in the worst case. The paper deals with this by arranging that the new key has the same
distribution for all instances. We apply the minimax theorem instead, and let the distribution of the new key be whatever
it is. -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Pke.Keys Finset

variable {L : ℕ}

/-- If no solver finds the first hidden bit on all instances, then on some distribution this bit looks like its negation. -/
theorem exists_hard_distribution {R I P : Type} [Bits R] [Finite R] [Nonempty R] [Finite I] [Bits P] [Finite P] [Nonempty P]
    {φ : R × (I → F2) → I → P} {i₀ : I} (hard : ¬Solved φ i₀ (2 ^ (L + 2)) (1 / 2 ^ (L + 2))) :
    ∃ (Θ : Coins) (inst : Θ → R × (I → F2)), Alike L
      (law fun p : Θ × (I → F2 → P) => (((inst p.1).1, plant₂ (φ (inst p.1)) (inst p.1).2 p.2), (inst p.1).2 i₀ + 1))
      (law fun p : Θ × (I → F2 → P) => (((inst p.1).1, plant₂ (φ (inst p.1)) (inst p.1).2 p.2), (inst p.1).2 i₀)) := by
  let Solver := {A : R × (I → F2 → P) → F2 // HasCirc A (2 ^ (L + 2))}
  have : Nonempty Solver := ⟨⟨fun _ => 0, (IsProj.const 0).hasCirc⟩⟩
  obtain ⟨Θ, inst, bound⟩ := exists_hard_mixture (v := 1 / 2 + 1 / 2 ^ (L + 2)) (δ := 1 / 2 ^ (L + 2))
    (fun (A : Solver) (q : R × (I → F2)) => (unif (I → F2 → P)).pr fun Z => A.1 (q.1, plant₂ (φ q) q.2 Z) = q.2 i₀)
    (fun ⟨Ω, A, good⟩ => hard ⟨Ω, inferInstance, inferInstance, fun ω => (A ω).1, fun ω => (A ω).2,
      fun ρ c => (good (ρ, c)).trans (by rw [pr_unif_prod])⟩) (by positivity)
  refine ⟨Θ, inst, fun D circuit => ?_⟩
  let view (p : Θ × (I → F2 → P)) := ((inst p.1).1, plant₂ (φ (inst p.1)) (inst p.1).2 p.2)
  -- Guess the bit e, run the test, and keep the guess or flip it.
  have guess (e c : F2) : ((unif _).ex fun p => if D (view p, e) + c = (inst p.1).2 i₀ then 1 else 0) ≤
      1 / 2 + 1 / 2 ^ (L + 2) + (1 / 2 ^ (L + 2) : ℝ) := by
    rw [← Law.pr_eq, pr_unif_prod]
    exact bound ⟨fun x => D (x, e) + c, ((circuit.comp_proj (f := (·, e)) (by fun_prop)).op (· + ·)
      ((IsProj.const c).hasCirc (s := 0))).mono (by have := Nat.two_pow_pos L; rw [pow_succ, pow_succ]; omega)⟩
  have gap (c : F2) := (unif (Θ × (I → F2 → P))).ex_mono (φ := fun p =>
      1 + (if D (view p, (inst p.1).2 i₀ + c) = 1 then 1 else 0) - if D (view p, (inst p.1).2 i₀ + (c + 1)) = 1 then 1 else 0)
    (ψ := fun p => (if D (view p, c) + 1 = (inst p.1).2 i₀ then 1 else 0) +
      if D (view p, c + 1) + 0 = (inst p.1).2 i₀ then 1 else 0) fun p => by
      have two : (1 + 1 : F2) = 0 := rfl
      rcases F2.eq_zero_or_one ((inst p.1).2 i₀) with e | e <;> rcases F2.eq_zero_or_one c with rfl | rfl <;>
        rcases F2.eq_zero_or_one (D (view p, 0)) with e₀ | e₀ <;> rcases F2.eq_zero_or_one (D (view p, 1)) with e₁ | e₁ <;>
        simp [e, two, e₀, e₁]
  simp only [Law.ex_sub, Law.ex_add, Law.ex_const] at gap
  have gap₀ := gap 0
  have gap₁ := gap 1
  have quarter : (1 : ℝ) / 2 ^ L = 4 * (1 / 2 ^ (L + 2)) := by rw [pow_add]; field_simp; norm_num
  have := And.intro (And.intro (guess 0 0) (guess 0 1)) (And.intro (guess 1 0) (guess 1 1))
  simp only [show (1 + 1 : F2) = 0 from rfl, zero_add, add_zero, view] at gap₀ gap₁ this
  rw [pr_law, pr_law, Law.pr_eq, Law.pr_eq]
  exact abs_le.2 ⟨by linarith [this.1.1, this.1.2, this.2.1, this.2.2], by linarith [this.1.1, this.1.2, this.2.1, this.2.2]⟩

/-- Give every gate of the circuit two uniform labels. -/
theorem hardInstances_of_net {O I Γ κ : Type} [Finite O] [Fintype I] [Fintype Γ] [Fintype κ] {N : Net O I Γ (I × κ)}
    {φ : (O → F2) × (I → F2) → I → κ → F2} (computes : N.Computes fun o x q => φ (o, x) q.1 q.2) {i₀ : I}
    (hard : ¬Solved φ i₀ (2 ^ (L + 2)) (1 / 2 ^ (L + 2))) {nodes : ℕ} (few : Fintype.card (I ⊕ Γ) ≤ nodes) :
    Nonempty (HardInstances κ nodes L) := by
  obtain ⟨Θ, inst, alike⟩ := exists_hard_distribution hard
  obtain ⟨rank, earlier⟩ := computes.acyclic
  choose val gate output using fun θ : Θ => computes.value (inst θ).1 (inst θ).2
  have before (g : Γ) (w : I ⊕ Γ) (h : N.left g = w ∨ N.right g = w) : w.elim (fun _ => 0) (rank · + 1) < rank g + 1 := by
    cases w
    exacts [Nat.succ_pos _, Nat.succ_lt_succ (earlier _ _ h)]
  refine ⟨{
    Node := I ⊕ Γ, Known := O, few, first := .inl i₀
    rank := Sum.elim (fun _ => 0) (rank · + 1)
    left := Sum.elim (fun i β => .inr (N.out (i, β))) fun g _ => N.left g
    right := Sum.elim (fun i β => .inr (N.out (i, β))) fun g _ => N.right g
    rule := Sum.elim (fun _ _ d₀ _ _ => d₀) fun g β d₀ d₁ data => data.2 ((N.table g d₀ d₁).elim id data.1) β
    circuit := ?_
    acyclic := Sum.rec (fun _ _ => .inr fun _ _ _ _ _ => rfl) fun g _ => .inl ⟨before g _ (.inl rfl), before g _ (.inr rfl)⟩
    Secret := .of (Θ × (Γ → κ → F2))
    known := fun σ => (inst σ.1).1
    value := fun σ => Sum.elim (inst σ.1).2 (val σ.1)
    label := fun σ => Sum.elim (φ (inst σ.1)) σ.2
    follows := ?_
    hard := ?_ }⟩
  · rintro (i | g) β d₀ d₁
    · exact (IsProj.const d₀).hasCirc
    have entry : IsProj fun data : (O → F2) × (F2 → κ → F2) => (N.table g d₀ d₁).elim id data.1 := by
      cases N.table g d₀ d₁ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    have label (b : F2) : HasCirc (fun data : (O → F2) × (F2 → κ → F2) => data.2 b β) 0 := IsProj.hasCirc (by fun_prop)
    refine (((entry.hasCirc (s := 0)).ite (label 1) (label 0)).mono (by simp)).congr fun data => ?_
    rcases F2.eq_zero_or_one ((N.table g d₀ d₁).elim id data.1) with e | e <;> simp [e]
  · rintro σ (i | g) β Y active
    · exact (congrFun (output σ.1) (i, β)).symm
    · exact (congrArg (Y · β) (gate σ.1 g).symm).trans (congrFun active β)
  · -- The labels of the gates are a uniform matrix, independent of the instance.
    have independent (e : Θ → F2) :
        (law fun p : (Θ × (Γ → κ → F2)) × (I ⊕ Γ → F2 → κ → F2) =>
          (((inst p.1.1).1, plant₂ (Sum.elim (φ (inst p.1.1)) p.1.2) (Sum.elim (inst p.1.1).2 (val p.1.1)) p.2), e p.1.1)) =
        law fun p : (Θ × (I → F2 → κ → F2)) × (Γ → F2 → κ → F2) =>
          (((inst p.1.1).1, Sum.elim (plant₂ (φ (inst p.1.1)) (inst p.1.1).2 p.1.2) p.2), e p.1.1) := by
      let regroup : (Θ × (I → F2 → κ → F2)) × (Γ → F2 → κ → F2) × (Γ → κ → F2) ≃ (Θ × (Γ → κ → F2)) × (I ⊕ Γ → F2 → κ → F2) :=
        ⟨fun p => ((p.1.1, p.2.2), Sum.elim p.1.2 p.2.1), fun p => ((p.1.1, p.2 ∘ .inl), p.2 ∘ .inr, p.1.2), fun _ => rfl,
          fun p => Prod.ext rfl (Sum.elim_comp_inl_inr p.2)⟩
      rw [← law_equiv regroup, ← law_comp_snd fun q : Θ × (I → F2 → κ → F2) => law_plant₂ (P := κ → F2) (val q.1)]
      exact law_congr fun p => congrArg (fun Y => (((inst p.1.1).1, Y), e p.1.1)) (plant₂_sumElim _ p.2.2 _ _ p.1.2 p.2.1)
    have := Indist.law_prod' (X := fun p : (Θ × (I → F2 → κ → F2)) × (Γ → F2 → κ → F2) =>
        (((inst p.1.1).1, Sum.elim (plant₂ (φ (inst p.1.1)) (inst p.1.1).2 p.1.2) p.2), (inst p.1.1).2 i₀ + 1))
      (Y := fun p : (Θ × (I → F2 → κ → F2)) × (Γ → F2 → κ → F2) =>
        (((inst p.1.1).1, Sum.elim (plant₂ (φ (inst p.1.1)) (inst p.1.1).2 p.1.2) p.2), (inst p.1.1).2 i₀))
      fun Y => Indist.map_proj alike (f := fun q => ((q.1.1, Sum.elim q.1.2 Y), q.2)) (by fun_prop)
    rwa [← independent fun θ => (inst θ).2 i₀ + 1, ← independent fun θ => (inst θ).2 i₀] at this

/-- The hint problem with 2^u secret bits gives hard instances with polynomially many nodes, for labels of up to 2^u bits. -/
theorem hard_instances : ∃ c, ∀ (u L L' : ℕ) (κ : Type) [Fintype κ], 0 < u → Fintype.card κ ≤ 2 ^ u → Generic.HintIsHard u L' →
    L + 2 ≤ L' → Nonempty (HardInstances κ ((2 ^ u) ^ c) L) := by
  obtain ⟨k, universal⟩ := Kdm.exists_hasCirc_run
  refine ⟨6 * k + 20 + 1, fun u L L' κ _ pos short hard le => ?_⟩
  classical
  have two : 2 ≤ 2 ^ u := Nat.le_self_pow pos.ne' 2
  unfold Generic.HintIsHard at hard
  generalize 2 ^ u = M at *
  obtain ⟨cut⟩ : Nonempty (κ ↪ Fin M) := Function.Embedding.nonempty_of_card_le (by simpa using short)
  let φ (p : Notions.Description M (M ^ 3) (M * M) × V M) (i : Fin M) (β : κ) : F2 := Kdm.blocks (p.1.run p.2) i (cut β)
  have unsolved : ¬Solved φ ⟨0, by omega⟩ (2 ^ (L + 2)) (1 / 2 ^ (L + 2)) := fun solved =>
    hard <| ThreeXors.Bridge.hintSolved <| Solved.hintSolved (by omega) <|
      Solved.of_cut (π := fun (Y : V M) β => Y (cut β)) (by fun_prop) (law_restrict cut.injective)
        (solved.mono (Nat.pow_le_pow_right two_pos le)
          (by push_cast; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two le)))
  have circuit : HasCirc (fun p (q : Fin M × κ) => φ p q.1 q.2) ((M + M ^ 3 + M * M + 2) ^ k) :=
    IsProj.comp_circ (g := fun (Y : V (M * M)) (q : Fin M × κ) => Kdm.blocks Y q.1 (cut q.2))
      (IsProj.pi fun q => by simp only [Kdm.blocks, Notions.Bits.nth]; split <;> fun_prop) (universal M (M ^ 3) (M * M))
  have : Nontrivial (Fin M) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨N, computes⟩ := Split.exists_net' circuit
  refine hardInstances_of_net (φ := φ) computes unsolved ?_
  have gates : (M + M ^ 3 + M * M + 2) ^ k ≤ M ^ (6 * k) := pow_le_pow_mul (by monomial_bound two) k
  have others : M + 4 * (M + M ^ 3 + M * M) ^ 2 + M * Fintype.card κ ≤ M ^ 20 := by monomial_bound two
  have := Pke.pow_add_pow_le two (6 * k) 20
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  omega

end LearningDnf.ManyKeys
