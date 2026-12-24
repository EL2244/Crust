import SecretSBoxes.Requirements
import SecretSBoxes.Scheme.Descriptions
import Bridges.ThreeXors.Circuits
import Shared.Probability.Part
import ThreeXors.Definitions.GeneralTheorem

/-!
# The hint problem is complete (Fact 6.7)

A solver for the hint problem guesses the first of `m` hidden bits, whatever circuit computes the labels. So it guesses any
chosen bit of a planted distribution: put that bit first, add dummy hidden bits, and write the parameter into the circuit.
-/

set_option backward.isDefEq.respectTransparency false -- `Fin 2` and `F2` are the same type
noncomputable section
namespace SecretSBoxes
open Complexity Cryptography Bridges
open Function (extend)

/-- A solver for the hint problem has the same advantage on any one hidden bit of a planted distribution. -/
theorem guess_hidden_bit {R I : Type} [Bits R] [Fintype I] {m s Z T : ℕ} (solved : ThreeXors.HintSolved m s Z)
    (μ : Law (R × (I → F2))) {φ : R × (I → F2) → I → Str m} (small : HasCirc φ T) (few : Fintype.card I ≤ m)
    (room : len R + 2 * T + m * m ≤ s) (q₀ : I) :
    ∃ A, HasCirc A Z ∧ 1 / 2 + 1 / (Z : ℝ) ≤ (planted μ φ).pr fun p => A p.1 = p.2 q₀ := by
  have pos : 0 < m := (Fintype.card_pos_iff.2 ⟨q₀⟩).trans_le few
  obtain ⟨place, first⟩ : ∃ place : I ↪ Fin m, place q₀ = ⟨0, pos⟩ :=
    let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (few.trans (Fintype.card_fin m).ge)
    ⟨e.trans (Equiv.swap (e q₀) ⟨0, pos⟩).toEmbedding, Equiv.swap_apply_left _ _⟩
  -- The dummy bits and their labels are zero.
  have flatten : IsProj fun (y : I → Str m) (k : Fin (m * m)) =>
      extend place y 0 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 :=
    .pi fun k => (IsProj.apply _).comp ((IsProj.apply _).comp (.extend place .id (.const 0)))
  obtain ⟨code, free, computes⟩ := exists_description (flatten.comp_circ
    (small.comp_proj (f := fun p : R × Str m => (p.1, fun q => p.2 (place q))) (by fun_prop))) pos room
  obtain ⟨r, (S : _ → (_ → F2) → Unit → F2), sizes, solves⟩ := solved
  let run (ω : Fin (r + 1)) (ρ : R) (Y : Fin m → F2 → Str m) : F2 :=
    S ω (Sum.elim (code ρ) fun i : Fin m × Fin 2 × Fin m => Y i.1 i.2.1 i.2.2) ()
  let A (c : Fin (r + 1) × (Fin m → F2 → Str m)) (p : R × (I → F2 → Str m)) : F2 :=
    run c.1 p.1 (extend place p.2 fun a b => if b = 0 then 0 else c.2 a b)
  suffices each : ∀ p, 1 / 2 + 1 / (Z : ℝ) ≤
      (unif _).ex fun c => (unif (I → Str m)).pr fun noise => A c (p.1, plant p.2 (φ p) noise) = p.2 q₀ by
    have average := (μ.const_le_ex each).trans_eq (Law.ex_comm _ _ _)
    obtain ⟨c, best⟩ := (unif _).exists_ex_le fun c => (planted μ φ).pr fun p => A c p.1 = p.2 q₀
    have padded : IsProj fun p : R × (I → F2 → Str m) => extend place p.2 fun a b => if b = 0 then 0 else c.2 a b :=
      .extend place IsProj.id.snd (.const _)
    have flat : IsProj fun (Y : Fin m → F2 → Str m) (i : Fin m × F2 × Fin m) => Y i.1 i.2.1 i.2.2 := by fun_prop
    exact ⟨A c, (IsProj.apply ()).comp_circ <| ((hasCircuit_iff (S c.1)).1 (sizes c.1)).comp_proj <|
      .sumElim (free.comp IsProj.id.fst) (flat.comp padded), average.trans best⟩
  rintro ⟨ρ, V⟩
  have advantage := (Rat.cast_le (K := ℝ)).2 (solves (code ρ) (extend place V 0 : Str m))
  replace advantage := advantage.trans_eq
    (((describes_finRange _).pairs_unif (((describes_bits m).tuples_unif 2).tuples_unif m)).prob_eq _)
  refine le_trans (by push_cast; rfl) (advantage.trans_eq ?_)
  refine (pr_unif_prod _).trans (Eq.trans (Law.ex_congr _ fun ω => ?_) (ex_unif_pair _).symm)
  have wrong_guesses : (law fun (z : I → F2 → Str m) q => z q (V q + 1)) = unif (I → Str m) :=
    law_of_surjective (AddMonoidHom.mk' (fun (z : I → F2 → Str m) q => z q (V q + 1)) fun _ _ => rfl)
      fun noise => ⟨fun q _ => noise q, rfl⟩
  refine (pr_unif_comp (law_extend (Ω := F2 → Str m) place.injective) _).symm.trans ((pr_unif_prod _).trans ?_)
  refine Law.ex_congr _ fun z => Eq.trans (Law.pr_congr _ fun z' => ?_) (pr_unif_comp wrong_guesses _)
  have target : ThreeXors.nth (k := m) (extend place V 0 : Str m) 0 = V q₀ :=
    (dite_eq_left pos).trans ((congrArg _ first.symm).trans (place.injective.extend_apply V 0 q₀))
  refine Eq.congr (congrArg (fun Y => S ω (Sum.elim (code ρ) Y) ()) (funext fun ⟨a, (b : F2), j⟩ => ?_)) target
  have label := computes ρ (extend place V 0) (finProdFinEquiv (a, j))
  rw [show (finProdFinEquiv (a, j)).val = a * m + j by simp [finProdFinEquiv, mul_comm, add_comm]] at label
  simp only [Equiv.symm_apply_apply, place.injective.extend_apply] at label
  refine (congrArg (fun y : F2 => if b = extend place V 0 a then y else extend place z' z a b j) label).trans ?_
  by_cases real : ∃ q, place q = a
  · obtain ⟨q, rfl⟩ := real
    by_cases right : b = V q
    · simp [place.injective.extend_apply, plant, right]
    · simp [place.injective.extend_apply, plant, right, F2.add_one_eq_of_ne right]
  · by_cases right : b = 0 <;> simp [Function.extend_apply' _ _ _ real, right]

end SecretSBoxes
