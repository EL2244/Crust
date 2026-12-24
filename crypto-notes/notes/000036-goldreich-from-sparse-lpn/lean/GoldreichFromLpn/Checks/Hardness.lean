import GoldreichFromLpn.Background.Circuits
import GoldreichFromLpn.Statements
import Shared.Cryptography.Noise.Local

/-! # Checks on the notion of hardness

The distinguisher sees everything, the notion agrees with the paper's wording and with the shared library's, and it can
both hold and fail. -/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset Function Shared

/-- The bits that a circuit is given determine every position and every label. -/
theorem samples_faithful (n m k : ℕ) : Injective (bits : Samples n m k → _) := Faithful.inj

/-- The paper's wording: every family of circuits of polynomial size has an advantage of at most `ε n`, for all large
`n`. -/
theorem withAdvantage_iff_families {X : ℕ → Type} [∀ n, Bits (X n)] (μ ν : ∀ n [NeZero n], Law (X n)) (ε : ℕ → ℝ) :
    WithAdvantage ε (fun n S ε => ∀ [NeZero n], μ n ≈[S, ε] ν n) ↔ ∀ D : ∀ n, X n → F2, PolySize D →
      ∀ᶠ n in atTop, ∀ [NeZero n], |(μ n).pr (D n · = 1) - (ν n).pr (D n · = 1)| ≤ ε n := by
  constructor
  · rintro h D ⟨s, polynomial, circuit⟩
    obtain ⟨c, small⟩ := polyBounded_iff_eventually.1 polynomial
    filter_upwards [h c, small] with n h small _ using h _ ((circuit n).mono small)
  · intro h c
    have best (n : ℕ) : ∃ D : X n → F2, HasCirc D (n ^ c) ∧
        ((∀ [NeZero n], |(μ n).pr (D · = 1) - (ν n).pr (D · = 1)| ≤ ε n) → ∀ [NeZero n], μ n ≈[n ^ c, ε n] ν n) := by
      by_contra none
      refine none ⟨fun _ => 0, (IsProj.const 0).hasCirc, fun _ _ D circuit => by_contra fun wins => ?_⟩
      exact none ⟨D, circuit, fun le => (wins le).elim⟩
    choose D circuit enough using best
    exact (h D ⟨_, PolyBounded.id.pow c, circuit⟩).mono enough

variable {k m n S : ℕ} [NeZero n] {ε η : ℝ}

/-- Sparse LPN is the shared library's decision problem for the noisy XOR. -/
theorem lpn_iff_plantedLocal : (unif (Str n)).bind (lpnSamples k m η) ≈[S, ε] uniformSamples n m k ↔
    PseudorandomGiven ((plantedLocal (distinctTuples n m k) (noisyXor η)).map Prod.fst) S ε := by
  have same : (plantedLocal (distinctTuples n m k) (noisyXor η)).map Prod.fst =
      (unif (Str n)).bind (lpnSamples k m η) := by
    simp only [plantedLocal_noisyXor, incidence_mulVec, Law.bind_map]
    exact Law.bind_comm ..
  rw [pseudorandomGiven_plantedLocal, same, uniformSamples]

/-- The generator is its decision problem for the predicate `P`. -/
theorem goldreich_iff_plantedLocal (P : Str k → F2) :
    (unif (Str n)).bind (goldreichSamples P m) ≈[S, ε] uniformSamples n m k ↔
      PseudorandomGiven ((plantedLocal (distinctTuples n m k) fun z => .pure (P z)).map Prod.fst) S ε := by
  have same : (plantedLocal (distinctTuples n m k) fun z => .pure (P z)).map Prod.fst =
      (unif (Str n)).bind (goldreichSamples P m) := by
    rw [plantedLocal_pure]
    exact Law.bind_comm (distinctTuples n m k) (unif (Str n)) fun G x => .pure (G, localFunction P G x)
  rw [pseudorandomGiven_plantedLocal, same, uniformSamples]

theorem half_noise_is_hard : HalfNoiseIsHard := fun _ _ _ =>
  .of_forall fun _ _ => .of_eq ((Law.bind_congr _ lpnSamples_half).trans (Law.bind_const ..))

/-- Not every predicate is pseudorandom: a constant one fails with a single output. -/
theorem zero_not_pseudorandom (K : ℕ) : ¬GoldreichPseudorandom (fun _ : Str K => 0) (fun _ => 1) fun _ => 1 / 4 := by
  intro h
  obtain ⟨n, looks, ne⟩ := ((h 0).and (eventually_ne_atTop 0)).exists
  have : NeZero n := ⟨ne⟩
  have bound := looks (fun w : Samples n 1 K => w.2 0) (IsProj.hasCirc (by fun_prop))
  have fair : (unif (Str 1)).pr (· 0 = 1) = 1 / 2 := by
    rw [unif_fun, Law.pr_pi_apply (fun _ : Fin 1 => unif F2) 0 (· = 1)]
    simp [pr_unif_eq]
  norm_num [goldreichSamples, uniformSamples, localFunction, Law.pr_bind, Law.pr_prod, Law.pr_pure, fair] at bound

end GoldreichFromLpn
