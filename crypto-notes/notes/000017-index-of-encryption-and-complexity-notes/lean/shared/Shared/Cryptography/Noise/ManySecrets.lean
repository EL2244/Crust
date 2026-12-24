import Shared.Cryptography.Noise.Basic

/-! # One matrix with many secrets

A hybrid argument replaces the vectors `A sⱼ + eⱼ` one at a time. The reduction computes the other vectors itself. -/

noncomputable section
namespace Cryptography
open Complexity Matrix Function
open Fintype (card)

variable {R ι κ J : Type} [Ring R] [Fintype ι] [Fintype κ] [Fintype J] {S T a t : ℕ} {ε : ℝ}

/-- If `f x ω` and `g x ω` look alike given the public `x`, and both are easy to compute from `x`, then so do many copies
with the same `x` and independent coins. -/
theorem Noise.indist_copies {X Y Ω : Type} [Bits X] [Bits Y] {μ : Law X} {ρ : Law Ω} {f g : X → Ω → Y}
    (h : (ρ.bind fun ω => μ.map fun x => (x, f x ω)) ≈[T, ε] ρ.bind fun ω => μ.map fun x => (x, g x ω))
    (hf : ∀ ω, HasCirc (f · ω) t) (hg : ∀ ω, HasCirc (g · ω) t) (size : S + card J * t ≤ T) :
    ((ρ.iid J).bind fun ω => μ.map fun x => (x, fun j => f x (ω j))) ≈[S, card J * ε]
      (ρ.iid J).bind fun ω => μ.map fun x => (x, fun j => g x (ω j)) := by
  classical
  let mixed (U : Finset J) (x : X) (ω : J → Ω) (j : J) := if j ∈ U then f x (ω j) else g x (ω j)
  have hybrid := Indist.chain_insert (s := S) (e := fun _ => ε) (fun _ : J => 0)
    (H := fun U => (ρ.iid J).bind fun ω => μ.map fun x => (x, mixed U x ω)) (fun i U hi _ => ?_) Finset.univ
  · simpa [mixed] using hybrid
  rw [Law.iid, ← Law.pi_resample_one _ i, Law.bind_bind, Law.bind_bind]
  refine Indist.bind _ fun ω => ?_
  have circ : HasCirc (fun p : X × Y => (p.1, update (mixed U p.1 ω) i p.2)) (0 + card J * t) := by
    refine IsProj.id.fst.hasCirc.prodMk (HasCirc.pi_const fun j => ?_)
    by_cases hj : j = i
    · simpa [hj] using IsProj.id.snd.hasCirc
    by_cases hU : j ∈ U
    · simpa [hj, mixed, hU] using (hf (ω j)).comp_proj IsProj.id.fst
    · simpa [hj, mixed, hU] using (hg (ω j)).comp_proj IsProj.id.fst
  have before (x w) : mixed (insert i U) x (update ω i w) = update (mixed U x ω) i (f x w) :=
    funext fun j => by by_cases hj : j = i <;> simp [mixed, hj]
  have after (x w) : mixed U x (update ω i w) = update (mixed U x ω) i (g x w) :=
    funext fun j => by by_cases hj : j = i <;> simp [mixed, hj, hi]
  simpa only [Law.map_bind, Law.bind_map, Law.map_map, before, after] using h.map (s' := S) circ (by omega)

namespace NoisyEquations

/-- One matrix `A`, with the vectors `A sⱼ + eⱼ` for independent secrets and errors. -/
def manySamples (P : NoisyEquations R ι κ) (J : Type) [Fintype J] : Law (Matrix ι κ R × (J → ι → R)) :=
  P.matrix.bind fun A => ((P.secret.prod P.error).iid J).map fun ω => (A, fun j => A *ᵥ (ω j).1 + (ω j).2)

/-- **Many secrets** multiply the advantage by their number. -/
theorem DecisionHard.manySecrets [Finite R] [Bits R] {P : NoisyEquations R ι κ} (h : P.DecisionHard T ε)
    (ring : RingCirc R a) (size : S + card J * (a * card ι * (2 * card κ + 1)) ≤ T) :
    P.manySamples J ≈[S, card J * ε] P.matrix.prod (unif _) := by
  have key := Noise.indist_copies (ε := ε) (μ := P.matrix) (ρ := (P.secret.prod P.error).prod (unif (ι → R)))
    (f := fun A ω => A *ᵥ ω.1.1 + ω.1.2) (g := fun _ ω => ω.2) ?_ (fun ω => ?_) (fun ω => (IsProj.const _).hasCirc) size
  · rw [manySamples, unif_fun, ← Law.prod_map_snd (P.secret.prod P.error) (unif (ι → R))]
    conv_lhs => rw [← Law.prod_map_fst (P.secret.prod P.error) (unif (ι → R))]
    rw [Law.iid, Law.iid, Law.pi_map, Law.pi_map]
    exact (congrArg₂ (Indist _ _) (Law.bind_comm _ P.matrix _) (Law.bind_comm _ P.matrix _)).mp key
  · refine (congrArg₂ (Indist T ε) ?_ ?_).mp h
    all_goals exact Law.ext' fun φ => by simp [ex_sample, Law.ex_prod, Law.ex_comm _ P.matrix]
  · exact (ring.addVec (ring.mulVec (IsProj.id.hasCirc (s := 0)) ((IsProj.const _).hasCirc (s := 0)))
      ((IsProj.const _).hasCirc (s := 0))).mono (le_of_eq (by ring))

end NoisyEquations
end Cryptography
