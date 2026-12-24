import DeterminantPCP.Verifier.Completeness
import DeterminantPCP.Verifier.Soundness
import DeterminantPCP.Verifier.PolyTime

/-!
# A PCP for the identity

This is Theorem 8.2 with the solvability of an identity `Φ_A = ⟨Z, G⟩` in place of the satisfiability of a circuit.
It remains only to number the coordinates of a place, and to write out the directions and the constraints as lists.
-/

noncomputable section

namespace DeterminantPCP

open Complexity Verifier

/-- The directions of Theorem 8.2 are as evading as those of one block. -/
theorem Verifier.evading_directions {F V ρ : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype ρ]
    {H : Law V} {η : ℝ} (evading : Evading F H η) (large : 1 / Fintype.card F ≤ η) : Evading F (directions F ρ H) η :=
  (evading.iid _).prod (evading_unif.mono large)

/-- A numbering of the coordinates identifies the space of places with `F ^ m`. -/
def Verifier.coordinates (F : Type) [Field F] {κ ρ : Type} {m : ℕ} (φ : (Fin 3 × κ) ⊕ ρ ≃ Fin m) :
    Place F (κ → F) ρ ≃ₗ[F] (Fin m → F) :=
  (LinearEquiv.curry F F (Fin 3) κ).symm.prodCongr (.refl F (ρ → F)) ≪≫ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ F F).symm ≪≫ₗ .funCongrLeft F F φ.symm

/-- The coordinates can be numbered in polynomial time. -/
theorem Verifier.exists_coordinates (F : Type) [Field F] [Coded F] {α : Type} {e : α → Tree} {κ ρ : α → Type}
    [∀ a, Fintype (κ a)] [∀ a, Coded (κ a)] [∀ a, Fintype (ρ a)] [∀ a, Coded (ρ a)] (hκ : Listed e κ) (hρ : Listed e ρ) :
    ∃ (m : α → ℕ) (E : ∀ a, Place F (κ a → F) (ρ a) ≃ₗ[F] (Fin (m a) → F)),
      (∀ a, m a = 3 * Fintype.card (κ a) + Fintype.card (ρ a)) ∧
      PTime e m ∧ PTime (ext e fun a => Place F (κ a → F) (ρ a)) fun p => E p.1 p.2 := by
  have listed := ((Listed.const (Fin 3)).prod hκ).sum hρ
  obtain ⟨φ, -, hφ⟩ := listed.exists_equivFin
  refine ⟨_, fun a => coordinates F (φ a), fun a => by simp, .fintypeCard listed, ?_⟩
  show PTime _ fun (p : Σ a, Place F (κ a → F) (ρ a)) i => Sum.elim (fun k => p.2.1 k.1 k.2) p.2.2 ((φ p.1).symm i)
  polytime

/-- What the analysis needs from the size of the field. -/
theorem Verifier.large_enough {j : ℕ} (hj : 23 ≤ j) :
    2 ^ 21 ≤ 4 ^ j ∧ (1 : ℝ) / (4 ^ j : ℕ) ≤ 5 / 2 ^ j ∧ (5 : ℝ) / 2 ^ j ≤ 1 / 2 ^ 20 := by
  refine ⟨le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj), ?_, ?_⟩
  · push_cast
    gcongr <;> norm_num
  · calc (5 : ℝ) / 2 ^ j ≤ 5 / 2 ^ 23 := by gcongr; norm_num
      _ ≤ 1 / 2 ^ 20 := by norm_num

/-- **A PCP for the identity.** Suppose that from an input `a` one can list the space `F ^ κ`, the space `F ^ ρ` and
some evading directions, and compute the tables of an identity whose known functions have low degree. Then one can write
down a PCP for the claim that the identity has a solution. -/
theorem exists_system {F : Type} [Field F] [Fintype F] [Coded F] {j : ℕ} (hj : 23 ≤ j) (hF : Fintype.card F = 4 ^ j)
    {α : Type} {e : α → Tree} {κ ρ Ω : α → Type}
    [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]
    [∀ a, Fintype (ρ a)] [∀ a, DecidableEq (ρ a)] [∀ a, Coded (ρ a)]
    [∀ a, Fintype (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Coded (Ω a)]
    (hκ : Listed e κ) (hρ : Listed e ρ) (hΩ : Listed e Ω)
    (points : Listed e fun a => κ a → F) (vectors : Listed e fun a => ρ a → F)
    (direction : ∀ a, Ω a → κ a → F) (hdirection : PTime e direction)
    (evading : ∀ a, Evading F (law (direction a)) (5 / 2 ^ j))
    (I : ∀ a, Identity F (κ a → F) (ρ a)) (hP : PTime e fun a => (I a).P) (hZ : PTime e fun a => (I a).Z)
    (low : ∀ a, (I a).LowDegree (law (direction a))) :
    ∃ S : α → AlgebraicSystem F, PTime e S ∧ (PBound e fun a => Fintype.card F ^ (S a).dim) ∧ ∀ a,
      (S a).dim = 3 * Fintype.card (κ a) + Fintype.card (ρ a) ∧
      Evading F (S a).directions.random (5 / 2 ^ j) ∧
      (∀ i, (S a).constraints.random.map (·.point i) = unif (Fin (S a).dim → F)) ∧
      ((I a).HasLowDegreeSolution (law (direction a)) →
        ∃ f, (∀ i, DegreeAlong F f 10 ((S a).directions.item i)) ∧ ∀ i, ((S a).constraints.item i).Holds f) ∧
      ((∀ A G, ¬ (I a).SolvedBy A G) → ∀ f, 1 / 2 ^ 52 ≤ (S a).constraints.random.pr fun c => ¬ c.Holds f) := by
  obtain ⟨large, whole, mixes⟩ := hF ▸ large_enough hj
  have eleven : 11 ≤ Fintype.card F := le_trans (by norm_num) large
  obtain ⟨m, E, dimension, hm, hE⟩ := exists_coordinates F hκ hρ
  have triples := points.piConst (Fin 3)
  have hH : Explicit e fun a => law (direction a) := (Explicit.uniform hΩ).map hdirection.unlam
  obtain ⟨H, timeH, randomH⟩ : Explicit e fun a => (directions F (ρ a) (law (direction a))).map (E a) :=
    .map (.prod (.pi fun _ => hH) (.uniform vectors)) hE
  obtain ⟨S, timeS, randomS⟩ :
      Explicit e fun a => (verifier (I a) (law (direction a))).map (QuadraticConstraint.map (E a)) :=
    .map (explicit_verifier hκ hρ triples vectors eleven hH hP hZ) (by polytime)
  refine ⟨fun a => ⟨_, H a, S a⟩, by polytime, ?size, fun a => ⟨dimension a, ?evading, fun i => ?uniform, ?complete, ?sound⟩⟩
  case size =>
    exact (triples.prod vectors).pbound_card.of_le fun a => by
      rw [Nat.card_congr (E a).toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  case evading => exact randomH a ▸ (evading_directions (evading a) whole).map (E a)
  case uniform =>
    dsimp only
    rw [randomS, ← law_bijective (E a).bijective]
    exact congrArg (·.map (E a)) (uniformQueries (I a) _ i)
  case complete =>
    intro solvable
    obtain ⟨f, degree, passes⟩ := completeness eleven solvable
    refine ⟨fun y => f ((E a).symm y), fun i => ?_, fun i => ?_⟩
    · obtain ⟨h, mem, same⟩ := Law.mem_support_map.1 (randomH a ▸ (H a).item_mem_support i)
      exact DegreeAlong.comp (E a).symm.toLinearMap (by simpa [← same] using degree h mem)
    · obtain ⟨c, mem, same⟩ := Law.mem_support_map.1 (randomS a ▸ (S a).item_mem_support i)
      simpa [← same, QuadraticConstraint.Holds, QuadraticConstraint.map] using Law.pr_eq_zero_iff.1 passes c mem
  case sound =>
    refine fun unsolvable f => not_lt.1 fun accepted => ?_
    dsimp only at accepted
    rw [randomS] at accepted
    obtain ⟨A, G, solved⟩ := soundness (f := fun x => f (E a x)) large ((evading a).mono mixes) (low a) accepted
    exact unsolvable A G solved

end DeterminantPCP
