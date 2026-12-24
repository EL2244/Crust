import Homomorphic.Tables.Errors
import Shared.Probability.Fourier.Bias

/-! # The problem stays hard with fewer samples and with more noise -/

noncomputable section
namespace Homomorphic.HardToRecover
open Complexity Cryptography

variable {k n q S S' : ℕ} {η η' σ : ℝ}

theorem smaller (hard : HardToRecover k n q η S σ) (le : S' ≤ S) : HardToRecover k n q η S' σ :=
  fun A circ => hard A (circ.mono le)

theorem fewer (hard : HardToRecover k n q η S σ) {κ : Type} [Fintype κ] (le : Fintype.card κ ≤ q)
    {A : (κ → Str n × F2) → Str n} (circ : HasCirc A S) :
    ((unif (Str n)).ex fun s => ((sample k η s).iid κ).pr fun x => Recovers k (A x) s) ≤ σ := by
  let place (i : κ) : Fin q := (Fintype.equivFin κ i).castLE le
  have distinct : Function.Injective place := (Fin.castLE_injective le).comp (Fintype.equivFin κ).injective
  refine le_of_eq_of_le (Law.ex_congr _ fun s => ?_) (hard (fun x => A fun i => x (place i)) (circ.comp_proj (by fun_prop)))
  rw [Law.iid, ← Law.pi_map_comp (fun _ => sample k η s) distinct, Law.pr_map]

/-- Add noise to the labels, and fix it by averaging. -/
theorem more_noise (hard : HardToRecover k n q η S σ) (nonneg : 0 ≤ η) (le : η ≤ η') (half : η' ≤ 1 / 2) (size : S' + q ≤ S) :
    HardToRecover k n q η' S' σ := by
  intro A circ
  obtain ⟨p, -, -, sum⟩ := exists_bernoulli_add (ι := Fin q) nonneg le half
  have flip (e : Str q) : HasCirc (fun (x : Fin q → Str n × F2) i => ((x i).1, (x i).2 + e i)) q :=
    (HasCirc.pi_const fun i => (IsProj.hasCirc (s := 0) (by fun_prop)).prodMk
      (IsProj.op (· + ·) (by fun_prop) (by fun_prop))).mono (by simp)
  refine le_of_eq_of_le ?_ ((bernoulliBits (Fin q) p).ex_le_const fun e => hard _ ((circ.comp (flip e)).mono size))
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun s => ?_
  simp only [iid_sample, Law.pr_bind, Law.pr_map, sum, Pi.add_apply, add_assoc]
  exact Law.ex_comm _ _ _

end Homomorphic.HardToRecover
