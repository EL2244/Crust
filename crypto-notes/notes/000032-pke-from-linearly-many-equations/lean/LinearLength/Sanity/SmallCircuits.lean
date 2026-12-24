import LinearLength.Attacks.Independence
import LinearLength.Background.Equations
import Shared.Cryptography.Indist

/-!
# On an expander, small circuits have no advantage at all

Any `R` of the equations are linearly independent, so their right-hand sides are exactly uniform. A circuit with fewer
than `R / 2` gates reads no more equations than that.
-/

noncomputable section

namespace LinearLength
open Complexity Finset

section
variable {E α : Type} [Finite E] [Bits α] {s : ℕ}

/-- A circuit with `s` gates reads at most `2 s + 1` entries of its input. -/
theorem exists_dependsOn {test : (E → α) → F2} (circuit : HasCirc test s) :
    ∃ S : Finset E, #S ≤ 2 * s + 1 ∧ DependsOn test S := by
  classical
  -- The gates read the entries in `S`. A wire depends on these, or it is an input wire and depends on one more.
  have wires {n W} (gates : AddGates (inputs (E → α)) n W) :
      ∃ S : Finset E, #S ≤ 2 * n ∧ ∀ w ∈ W, ∃ U : Finset E, #U ≤ 1 ∧ DependsOn w ↑(S ∪ U) := by
    induction gates with
    | start =>
      refine ⟨∅, le_rfl, ?_⟩
      rintro _ (⟨⟨e, t⟩, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨{e}, le_rfl, fun _ _ same => congrArg (bit t) (same e (by simp))⟩, ⟨∅, by simp, fun _ _ _ => rfl⟩]
    | gate op _ left right ih =>
      obtain ⟨S, few, reads⟩ := ih
      obtain ⟨U, one_left, left⟩ := reads _ left
      obtain ⟨V, one_right, right⟩ := reads _ right
      refine ⟨S ∪ U ∪ V, by linarith [card_union_le S U, card_union_le (S ∪ U) V], ?_⟩
      rintro w (rfl | old)
      · exact ⟨∅, by simp, fun _ _ same => congrArg₂ op (left (by grind)) (right (by grind))⟩
      · exact (reads w old).imp fun _ ⟨one, depends⟩ => ⟨one, depends.mono (by grind)⟩
  obtain ⟨n, size, W, gates, output⟩ := hasCirc_F2.1 circuit
  obtain ⟨S, few, reads⟩ := wires gates
  obtain ⟨U, one, depends⟩ := reads test output
  exact ⟨S ∪ U, by linarith [card_union_le S U], depends⟩

end

variable {K : Type} [Field K] [Finite K] {H : Triples} {R : ℝ} {S : Finset H.Edge}

/-- The left-hand sides of any `R` equations take independent uniform values on a uniform secret. -/
theorem left_sides_uniform (expands : H.Expands 1.55 R) (small : #S ≤ R) {c : S → Fin 3 → K}
    (nonzero : ∀ e i, c e i ≠ 0) :
    (law fun (x : H.Unknown → K) e => ∑ i, c e i * x (H.unknown e i)) = unif (S → K) := by
  classical
  let sides : (H.Unknown → K) →+ (S → K) := .mk' (fun x e => ∑ i, c e i * x (H.unknown e i)) fun x y =>
    funext fun e => by simp [mul_add, sum_add_distrib]
  refine law_of_surjective sides fun y => ?_
  obtain ⟨x, solves⟩ := exists_solution expands (c := fun e => if mem : e ∈ S then c ⟨e, mem⟩ else 1)
    (fun e i => by split_ifs <;> simp [nonzero]) (fun e => if mem : e ∈ S then y ⟨e, mem⟩ else 0) small
  exact ⟨x, funext fun e => by simpa [sides] using solves e e.2⟩

/-- Any `R` noisy equations have exactly the law of random ones, at every noise rate. -/
theorem few_equations_are_random (expands : H.Expands 1.55 R) (small : #S ≤ R) (η : ℝ) :
    ((noisyEquations H (nonzero K) η).map fun y (e : S) => y e) = (randomEquation (nonzero K)).iid S := by
  have still_uniform : (unif K).bind (corrupt η) = unif K := (Law.bind_comm (unif K) (coin η) _).trans <|
    (Law.bind_congr _ fun corrupted => by cases corrupted <;> simp).trans (Law.bind_const ..)
  simp only [noisyEquations_eq, equationsOf, Law.bind_map, Law.pi_map_comp _ Subtype.val_injective]
  simp only [noisyEquation_eq, randomEquation, Law.prod, Law.iid, Law.pi_bind]
  -- Fix the coefficients.
  refine (Law.bind_comm ..).trans (Law.bind_congr_support _ fun c drawn => ?_)
  rw [← still_uniform]
  simp only [Law.bind_map, Law.pi_bind]
  rw [← unif_pi, ← left_sides_uniform expands small (c := c) (by simpa [Law.mem_support_pi] using drawn)]
  rfl

/-- **On an expander, circuits with fewer than `R / 2` gates have advantage `0`.** -/
theorem looksRandom_of_expands [Bits K] (expands : H.Expands 1.55 R) {s : ℕ} (small : 2 * s + 1 ≤ R) (η : ℝ) :
    LooksRandom H (nonzero K) η s 0 := fun test circuit => by
  obtain ⟨S, few, depends⟩ := exists_dependsOn circuit
  obtain ⟨on_S, factors⟩ := dependsOn_iff_exists_comp.1 depends
  have accepts (η : ℝ) : (noisyEquations H (nonzero K) η).pr (test · = 1) =
      ((randomEquation (nonzero K)).iid S).pr (on_S · = 1) := by
    rw [← few_equations_are_random expands (le_trans (by exact_mod_cast few) small) η, factors]
    rfl
  rw [← noisyEquations_one, accepts, accepts, sub_self, abs_zero]

end LinearLength
