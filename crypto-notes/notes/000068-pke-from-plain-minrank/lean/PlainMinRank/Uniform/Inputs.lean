import PlainMinRank.Rules.Monotone
import PlainMinRank.Garbling

/-!
# Two ways to make an input distribution

Each garbling in Sections 11 and 12 starts from noise that is already known to hide a uniform code. That code becomes the common
public part of the input distribution, and a short list of further elements is used to change the noise.
-/

namespace PlainMinRank.Uniform
open Complexity Noise Tests

variable {Ω Ω' ι V : Type} [Fintype ι] [AddCommGroup V] [Module F2 V] [Finite V] {𝒟 : Tests} {ε ε' : ℝ} {K k : ℕ}

omit [Module F2 V] [Finite V] in
/-- Coins can be fixed even if a few of their values are bad. -/
theorem near_bind_mostly {coins : Law Ω} {good : Ω → Prop} {μ ν : Ω → Law V} (hε : 0 ≤ ε)
    (rare : (coins.pr fun ω => ¬good ω) ≤ ε') (h : ∀ ω, good ω → 𝒟.Near ε (μ ω) (ν ω)) :
    𝒟.Near (ε + ε') (coins.bind μ) (coins.bind ν) := fun D hD a ha => by
  have range (ρ : Law V) : 0 ≤ (ρ.ex fun x => D (a x)) ∧ (ρ.ex fun x => D (a x)) ≤ 1 :=
    ⟨ρ.const_le_ex fun _ => (𝒟.bounded D hD _).1, ρ.ex_le_const fun _ => (𝒟.bounded D hD _).2⟩
  rw [Law.ex_bind, Law.ex_bind, ← Law.ex_sub]
  refine (coins.abs_ex_le _).trans ((coins.ex_le_add_pr (bad := fun ω => ¬good ω) hε (fun ω => ?_)
    fun ω hω => h ω (not_not.1 hω) D hD a ha).trans (by linarith))
  exact abs_sub_le_of_nonneg_of_le (range _).1 (range _).2 (range _).1 (range _).2

/-- How input distributions are made. The list `Z` may be shorter than `k`. -/
theorem hasUniformInput_of {K : Type} [Fintype K] {μ : Law Ω} (Z : (K → V) → Ω → ι → V) (Z₀ : (K → V) → Ω → V) (E : Ω → V)
    (ψ : Ω → ι → F2) (card : Fintype.card ι ≤ k) (eq : ∀ A ω, Z₀ A ω + codeword (Z A ω) (ψ ω) + E ω ∈ code A)
    (pad : 𝒟.Pseudorandom ε ((unif (K → V)).prod μ) (fun p => (p.1, Z p.1 p.2)) fun p => Z₀ p.1 p.2)
    (hZ : ∀ ω, Affine fun A => (Z A ω, Z₀ A ω) := by affine) : 𝒟.HasUniformInput ε K k (μ.map E) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le card
  have e : Fin (Fintype.card ι + d) ≃ ι ⊕ Fin d := Fintype.equivOfCardEq (by simp)
  refine ⟨Ω, μ, fun A ω i => Sum.elim (Z A ω) 0 (e i), Z₀, fun _ => E, fun ω i => Sum.elim (ψ ω) 0 (e i),
    fun ω => (hZ ω).trans (by affine), fun A ω => ?_, fun _ => rfl, pad.given⟩
  rw [codeword, Equiv.sum_comp e fun i => Sum.elim (ψ ω) 0 i • Sum.elim (Z A ω) 0 i]
  simpa [Fintype.sum_sum_type, codeword] using eq A ω

/-- A noisy codeword that consists of many parts is an input distribution. Its noise is any combination of the parts of the
noise in which the first has the coefficient 1. -/
theorem input_of_parts {μ : Law Ω} {E : Ω → Option ι → V} (h : 𝒟.HidesCode ε K (μ.map E)) (ψ : Ω → ι → F2)
    (card : Fintype.card ι ≤ k) :
    𝒟.HasUniformInput (2 * ε) (Fin K × Option ι) k (μ.map fun ω => E ω none + codeword (fun g => E ω (some g)) (ψ ω)) := by
  have parts := (Pseudorandom.image (hides_unif_iff.2 h) (.mk' (fun Y => (fun g => Y (some g), Y none)) fun _ _ => rfl)
    fun Y => ⟨fun g => g.elim Y.2 Y.1, rfl⟩).snd.given (σ' := fun x =>
      (fun c : Fin K × Option ι => x.1 c.1 c.2, fun g => (codeword x.1 x.2.1 + x.2.2) (some g)))
  have flat := law_of_onto (fun (A : Fin K → Option ι → V) (c : Fin K × Option ι) => A c.1 c.2) fun A => ⟨A.curry, rfl⟩
  convert hasUniformInput_of (𝒟 := 𝒟) (ε := 2 * ε) (K := Fin K × Option ι) (μ := (unif (Fin K → F2)).prod μ)
    (fun A ω g => codeword (fun c => A (c, some g)) ω.1 + E ω.2 (some g))
    (fun A ω => codeword (fun c => A (c, none)) ω.1 + E ω.2 none)
    (fun ω => E ω.2 none + codeword (fun g => E ω.2 (some g)) (ψ ω.2)) (fun ω => ψ ω.2) card (fun A ω => ?_)
    (parts.of_eq ?_) using 1
  · same_law
  · have part (g) : codeword (fun c => A (c, g)) ω.1 ∈ code A := code_le (fun c => self_mem_code A (c, g)) (codeword_mem _ _)
    convert add_mem (part none) (code_le (fun g => part (some g)) (codeword_mem _ (ψ ω.2))) using 1
    rw [← Pi.add_def, codeword_add_left]
    cancel_pairs
  · rw [← flat]
    same_law A s ω
    simp only [codeword, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]

/-- An element `Z₀` may be added to a noisy codeword, and a list `Z` published beside it, as long as the two reveal nothing about
the old noise. -/
theorem input_of_addition {μ : Law Ω} {E : Ω → V} (h : 𝒟.HidesCode ε K (μ.map E)) {μ' : Law Ω'} (Z : Ω' → ι → V)
    (Z₀ : Ω → Ω' → V) (ψ : Ω → Ω' → ι → F2) (card : Fintype.card ι ≤ k) {ρ : Law ((ι → V) × V)}
    (near : ∀ ω, 𝒟.Near ε' (μ'.map fun ω' => (Z ω', Z₀ ω ω')) ρ) :
    𝒟.HasUniformInput (2 * ε' + ε) (Fin K) k (μ.bind fun ω => μ'.map fun ω' => E ω + Z₀ ω ω' + codeword (Z ω') (ψ ω ω')) := by
  have ideal : 𝒟.Pseudorandom ε (((unif (Fin K → V)).prod ((unif (Fin K → F2)).prod (μ.map E))).prod ρ)
      (fun p => (p.1.1, p.2.1)) fun p => codeword p.1.1 p.1.2.1 + p.1.2.2 + p.2.2 :=
    .fix_right fun z _ => Pseudorandom.add (hides_unif_iff.2 h) (fun _ => z.2) (fun _ => rfl) (.const _) (by dsimp only; affine)
  have real := Near.bind (unif (Fin K → V)) fun A _ => .bind (unif (Fin K → F2)) fun s _ => .bind μ fun ω _ =>
    (near ω).map fun z => ((A, z.1), codeword A s + E ω + z.2)
  convert hasUniformInput_of (μ := (unif (Fin K → F2)).prod (μ.prod μ')) (fun _ ω => Z ω.2.2)
    (fun A ω => codeword A ω.1 + E ω.2.1 + Z₀ ω.2.1 ω.2.2)
    (fun ω => E ω.2.1 + Z₀ ω.2.1 ω.2.2 + codeword (Z ω.2.2) (ψ ω.2.1 ω.2.2)) (fun ω => ψ ω.2.1 ω.2.2) card
    (fun A ω => ⟨ω.1, by cancel_pairs⟩) (ideal.of_near real) using 1
  same_law

end PlainMinRank.Uniform
