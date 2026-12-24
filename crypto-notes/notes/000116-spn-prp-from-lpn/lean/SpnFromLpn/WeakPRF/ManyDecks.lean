import SpnFromLpn.WeakPRF.OneDeck
import Shared.Cryptography.Noise.Reductions

/-!
# The reduction (Section 7.4)

The samples are divided into batches, and each batch makes one deck under a plan of its own. The plans do not depend on the
samples, so the reduction is a small circuit.
-/

noncomputable section
namespace SpnFromLpn.Reduction
open Complexity Cryptography Matrix

variable {Γ ρ ι : Type} [Group Γ] [Fintype ρ] [Fintype ι] {m N t q : ℕ} {τ : (ρ → F2) → Γ}

/-- Divide the samples into `q` batches. -/
def split : Samples (Fin q × ι) N ≃ (Fin q → Samples ι N) where
  toFun s i := (of fun k => s.1 (i, k), fun k => s.2 (i, k))
  invFun s := (of fun p => (s p.1).1 p.2, fun p => (s p.1).2 p.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Given the secret, the batches are independent. -/
theorem sample_map_split (η : ℝ) : (iidEquations (Fin q × ι) (Fin N) (bernoulliBit η)).sample.map split =
    (unif (Str N)).bind fun σ => (batch ι η σ).iid (Fin q) := by
  let stack : (Fin q → Matrix ι (Fin N) F2) ≃ Matrix (Fin q × ι) (Fin N) F2 :=
    ⟨fun A => of fun p => A p.1 p.2, fun A i => of fun k => A (i, k), fun _ => rfl, fun _ => rfl⟩
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, NoisyEquations.ex_sample, Law.ex_comm]
  refine Law.ex_congr _ fun σ => (Law.ex_comm _ _ _).trans ?_
  simp only [iidEquations, batch, Law.iid]
  rw [Law.pi_uncurry, Law.pi_bind, Law.ex_map, Law.ex_bind]
  refine Law.ex_congr _ fun e => ?_
  rw [← law_pi_eq_pi, ← ex_unif_equiv stack]
  rfl

variable [Bits Γ]

/-- Dealing a deck takes an affine map, and then one table of constant size for each cut. -/
theorem deal_hasCirc (τ : (ρ → F2) → Γ) : ∃ K : ℕ, ∀ {ι : Type} [Fintype ι] {m N : ℕ} (p : Plan Γ ρ ι m),
    HasCirc (deal τ p (N := N)) (m * K + len (Samples (Fin m × ρ) N) * (len (Samples ι N) + 1)) := by
  classical
  refine ⟨Fintype.card (ρ → F2) * (len (ρ → F2) + 2 * len Γ), fun {ι _ m N} p => ?_⟩
  have sums : IsAffine fun s : Samples ι N => ((p.sums * s.1, p.flips + p.sums *ᵥ s.2) : Samples (Fin m × ρ) N) := by
    have vectors : IsAffine fun (s : Samples ι N) i k => ∑ l, p.sums i l * s.1 l k :=
      .pi fun i => .pi fun k => .sum _ fun l => .const_mul _ (Noise.isProj_entry IsProj.id.fst l k).isAffine
    have bits : IsAffine fun (s : Samples ι N) i => p.flips i + ∑ l, p.sums i l * s.2 l :=
      .pi fun i => .add (.const _) (.sum _ fun l => .const_mul _ ((IsProj.apply l).comp IsProj.id.snd).isAffine)
    exact vectors.prodMk bits
  have cuts : HasCirc (fun s : Samples (Fin m × ρ) N => input τ p.shuffles s.1 s.2) _ := .pi_const fun j =>
    ((HasCirc.table fun c : ρ → F2 => p.shuffles j * τ c).comp_proj
      (IsProj.pi fun i => (IsProj.apply (j, i)).comp IsProj.id.snd)).prodMk
      (IsProj.hasCirc (s := 0) (Noise.isProj_matrix fun i k => Noise.isProj_entry IsProj.id.fst (j, i) k))
  exact ((cuts.comp sums.hasCirc).prodMk (IsProj.hasCirc (s := 0) (.const p.announced))).mono (by simp)

/-- **An attack on the decks is an attack on LPN.** -/
theorem weaklyPseudorandom_of_plan [Finite Γ] (hτ : IsCut τ) {plan : Law (Plan Γ ρ ι m)} (good : CancelsNoise τ t plan)
    {s S : ℕ} (small : ∀ p : Plan Γ ρ ι m, HasCirc (deal τ p (N := N)) s) {η ε : ℝ} (low : Fintype.card ι * η ≤ 1 / 2)
    (hard : (iidEquations (Fin q × ι) (Fin N) (bernoulliBit η)).DecisionHard (S + q * s) ε) :
    WeaklyPseudorandom (shuffleAndCut τ N m) q S (ε + 2 * q / 2 ^ t) := by
  let decks (μ : Law (Fin q → Samples ι N)) := (plan.iid (Fin q)).bind fun p => μ.map fun s i => deal τ (p i) (s i)
  have independent (ν : Law (Samples ι N)) : decks (ν.iid (Fin q)) = (plan.bind fun p => ν.map (deal τ p)).iid (Fin q) := by
    rw [Law.iid, Law.iid, Law.pi_bind]
    exact Law.bind_congr _ fun p => (Law.pi_map _ fun i => deal τ (p i)).symm
  have secretFirst (μ : Str N → Law (Fin q → Samples ι N)) :
      decks ((unif _).bind μ) = (unif _).bind fun σ => decks (μ σ) := by
    simp only [decks, Law.bind_map]
    exact Law.bind_comm _ _ _
  have batches : ((unif (Str N)).bind fun σ => (batch ι η σ).iid (Fin q)) ≈[S + q * s, ε] (unif _).iid (Fin q) := by
    rw [← sample_map_split, ← unif_fun, ← law_bijective (split (q := q) (ι := ι) (N := N)).bijective, law, ← unif_prod_unif]
    exact Indist.map_proj hard <| IsProj.pi fun i =>
      (Noise.isProj_matrix fun k l => Noise.isProj_entry IsProj.id.fst (i, k) l).prodMk
        (IsProj.pi fun k => (IsProj.apply (i, k)).comp IsProj.id.snd)
  have alike : decks ((unif (Str N)).bind fun σ => (batch ι η σ).iid (Fin q)) ≈[S, ε] decks ((unif _).iid (Fin q)) :=
    Indist.bind _ fun p => batches.map (HasCirc.pi_const fun i => (small (p i)).comp_proj (IsProj.apply i)) (by simp)
  rw [independent, deal_uniform good, ← unif_fun] at alike
  have correct : Close (q * (2 / 2 ^ t)) (decks ((unif (Str N)).bind fun σ => (batch ι η σ).iid (Fin q)))
      ((law (shuffleAndCut τ N m)).bind (examples q)) := by
    rw [secretFirst, law_bind]
    refine Close.bind _ fun σ => ?_
    rw [independent, examples, law_pi_eq_pi fun (_ : Fin q) x => (x, shuffleAndCut τ N m σ x)]
    simpa only [Fintype.card_fin] using (deal_batch hτ good σ low).iid (Fin q)
  exact (correct.symm.indist.trans alike).mono le_rfl (le_of_eq (by ring))

end SpnFromLpn.Reduction
