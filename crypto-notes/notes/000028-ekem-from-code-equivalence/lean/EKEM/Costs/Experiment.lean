import EKEM.FourCodes.Experiment
import EKEM.Straight.Subspaces

/-! # The cost of preparing an experiment -/

noncomputable section
namespace EKEM
open Complexity Problem
set_option synthInstance.maxSize 2048

variable {α : Type} [Bits α] {s t : ℕ}

theorem len_position : len (Fin (n + 1)) = 14 := by rw [Cryptography.len_fin, n_eq]; decide +kernel

theorem straight_resample (γ : Isometries (Fin ℓ → F)) : Straight (resample γ) (2 ^ 51) :=
  ((((Straight.free fun Z : Submodule F Long => Z).mapSubspace
    (.const (QuadraticSpace.Orthogonal.prod (1 : Isometries Moving) γ).linear) (by add_up [ℓ_def])).comap
    (.const (widen Moving fixedFrame)) (by add_up [D_def])).map_fst.congr fun Z => by
      rw [← QuadraticSpace.Orthogonal.smul_eq_map]; rfl).mono (by add_up [ℓ_def, D_def])

/-- The map that depends on the guess is looked up in a table. -/
theorem straight_triple (ν : Fin 2) (γ : Isometries (Fin ℓ → F)) :
    Straight (fun p : Submodule F Long × Fin (n + 1) × Bool =>
      (resample γ p.1).comap (guessFrame ν (pointer p.2.1 p.2.2)))
      (2 ^ 52) := by
  have input := Straight.free fun p : Submodule F Long × Fin (n + 1) × Bool => p
  have triple := ((straight_resample γ).comp (input.then_free (·.1))).comap
    ((input.then_free (·.2)).small (fun g => guessFrame ν (pointer g.1 g.2)) (by add_up [len_position]))
  exact triple.mono (by add_up [len_position])

theorem straight_experiment (ν β : Fin 2) (coins : ExperimentCoins) :
    Straight (fun x : (Submodule F Long × Submodule F Long) × Guess => experiment ν β x.2 coins x.1.1 x.1.2)
      (2 ^ 55) := by
  have input := Straight.free fun x : (Submodule F Long × Submodule F Long) × Guess => x
  have triples := ((straight_triple ν coins.1).comp (input.then_free fun x => (x.1.1, x.2.1, false))).pair
    ((straight_triple ν coins.1).comp (input.then_free fun x => (x.1.2, x.2.2)))
  have square : Straight (fun p : Triple × Triple => scramble coins.2 (arrange ν β p.1 p.2)) _ :=
    .pi fun i => .pi fun j =>
      ((Straight.free fun p : Triple × Triple => if fromFirst ν i j then p.1 else p.2).mapSubspace
        (.const (LinearMap.id.prodMap (form (padOf ν β i j))))).image _
        ((wordIsometry (coins.2.1 i j) (coins.2.2.1 i) (coins.2.2.2 j)).linear.prodMap .id).isLinear
  exact (square.comp triples).mono (by add_up)

end EKEM
