import OneHardCode.Blocks.Hard

/-!
# Noisy samples, and the product of two noise rates

A sample is a uniform vector with a secret linear function of it. With probability `p` it is replaced by a uniform pair. If the
function has one bit, this is LPN with the noise rate `p / 2`. If it has many, all of them are wrong together.
-/

noncomputable section
namespace OneHardCode
open Complexity Fintype Function

variable {Ω Ω' X Y M K W V V' : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y] [Fintype M] [Fintype K] [Fintype W]
  [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup V'] [Module F2 V'] [Finite V'] {p q η ε δ : ℝ}

/-- A uniform element with probability `p`, and otherwise a sample of `μ`. -/
def noisy (p : ℝ) (μ : Law X) : Law X := (coin p).bind fun b => if b then unif X else μ

theorem ex_noisy (p0 : 0 ≤ p) (p1 : p ≤ 1) (μ : Law X) (φ : X → ℝ) :
    (noisy p μ).ex φ = p * (unif X).ex φ + (1 - p) * μ.ex φ := ex_coin p0 p1 _

/-- **Learning subspace with noise** is hard, with samples indexed by `M`, unknowns indexed by `K`, and values in `V`. -/
def NoisySamples (M K V : Type) [Fintype M] [Fintype K] [AddCommGroup V] [Module F2 V] [Finite V] (p ε : ℝ) : Prop :=
  ((unif (K → V)).bind fun Z => (noisy p (law fun v : K → F2 => (v, codeword Z v))).iid M) ∼[ε] unif _

/-- Process each sample with its own coins. -/
theorem Near.samplewise {ρ : Law Ω} {f : Ω → Law X} (h : (ρ.bind fun ω => (f ω).iid M) ∼[ε] unif _) (coins : Law Ω') (F : Ω' → X → Y)
    (linear : ∀ c, Affine (F c) := by affine) :
    (ρ.bind fun ω => (coins.bind fun c => (f ω).map (F c)).iid M) ∼[ε] (coins.bind fun c => (unif X).map (F c)).iid M := by
  refine (h.process (coins.iid M) (fun c x m => F (c m) (x m))
    fun c => .pi fun m => ((AffineIn.refl _).additive (fun x : M → X => x m) fun _ _ => rfl).map (linear _)).congr ?_ ?_ <;>
    simp only [Law.iid, Law.pi_bind, Law.pi_map, unif_fun M X]
  reorder

/-- Apply one map to each sample. -/
theorem Near.map_samples {ρ : Law Ω} {f : Ω → Law X} (h : (ρ.bind fun ω => (f ω).iid M) ∼[ε] unif _) (F : X → Y)
    (uniform : law F = unif Y) (linear : Affine F := by affine) : (ρ.bind fun ω => ((f ω).map F).iid M) ∼[ε] unif _ :=
  (h.samplewise (.pure ()) (fun _ => F) fun _ => linear).congr rfl ((congrArg (Law.iid · M) uniform).trans (unif_fun M _).symm)

/-- Apply one map to each sample, and replace some of the results by uniform ones. -/
theorem Near.noisy_samples {ρ : Law Ω} {f : Ω → Law X} (h : (ρ.bind fun ω => (f ω).iid M) ∼[ε] unif _) (p : ℝ) (F : X → Y)
    (linear : Affine F) : (ρ.bind fun ω => (noisy p ((f ω).map F)).iid M) ∼[ε] (noisy p (law F)).iid M := by
  have coins (μ : Law X) : (((coin p).prod (unif Y)).bind fun c => μ.map fun x => if c.1 then c.2 else F x) = noisy p (μ.map F) :=
    (coin p).bind_congr (f := fun b => (unif Y).bind fun y => μ.map fun x => if b then y else F x) fun b => by cases b <;> simp
  have := h.samplewise ((coin p).prod (unif Y)) fun c x => if c.1 then c.2 else F x
  simp only [coins] at this
  exact this

theorem noisy_map {F : X → Y} (uniform : law F = unif Y) (μ : Law X) : (noisy p μ).map F = noisy p (μ.map F) :=
  (coin p).bind_congr (f := fun b => (if b then unif X else μ).map F) fun b => by cases b; exacts [rfl, uniform]

namespace NoisySamples

theorem mono {ε' : ℝ} (h : NoisySamples M K V p ε) (le : ε ≤ ε') : NoisySamples M K V p ε' := Near.mono h le

theorem more_noise (h : NoisySamples M K V p ε) (p0 : 0 ≤ p) (le : p ≤ q) (q1 : q ≤ 1) : NoisySamples M K V q ε := by
  obtain ⟨r, ⟨r0, r1⟩, rfl⟩ : ∃ r ∈ Set.Icc 0 1, p + r * (1 - p) = q := (segment_eq_image' ℝ p 1).le (Icc_subset_segment ⟨le, q1⟩)
  refine (Near.noisy_samples h r (fun x => x) (.refl _)).congr
    (Law.bind_congr _ fun Z => congrArg (Law.iid · M) (Law.ext' fun φ => ?_))
    (Eq.trans (congrArg (Law.iid · M) (Law.ext' fun φ => ?_)) (unif_fun M _).symm) <;>
    simp only [Law.ex_map, ex_law, ex_noisy r0 r1, ex_noisy p0 (le.trans q1), ex_noisy (p0.trans le) q1] <;> ring

theorem shorter (h : NoisySamples M K V p ε) (le : dim V' ≤ dim V) : NoisySamples M K V' p ε := by
  obtain ⟨π, onto⟩ : ∃ π : V →+ V', Surjective π :=
    let ⟨embed, injective⟩ := finrank_le_iff_exists_linearMap.1 le
    let ⟨π, inverse⟩ := embed.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
    ⟨π.toAddMonoidHom, fun y => ⟨embed y, LinearMap.congr_fun inverse y⟩⟩
  have pair : (law fun x : (K → F2) × V => (x.1, π x.2)) = unif _ := law_onto (surjective_id.prodMap onto)
  have sample (Z : K → V) : (noisy p (law fun v => (v, codeword Z v))).map (fun x => (x.1, π x.2)) =
      noisy p (law fun v => (v, codeword (fun k => π (Z k)) v)) :=
    (noisy_map pair _).trans (congrArg _ (law_congr fun v => congrArg (Prod.mk v) (map_codeword π Z v)))
  exact (Near.map_samples h _ pair).congr ((Law.bind_congr _ fun Z => congrArg (Law.iid · M) (sample Z)).trans
    (congrArg (Law.bind · fun Z : K → V' => (noisy p (law fun v => (v, codeword Z v))).iid M)
      (law_onto (f := fun (Z : K → V) k => π (Z k)) onto.comp_left))) rfl

/-! ## The product lemma -/

/-- The public vector `x`, with its value under the secret `(s, s')`. -/
def withValue (s : K → F2) (s' : W → F2) (x : (K → F2) × (W → F2)) : (K → F2) × (W → F2) × F2 :=
  (x.1, x.2, codeword s x.1 + codeword s' x.2)

/-- A sample with the secret `Z`. With probability `P` its value has an error, which is drawn from `errors`. -/
def withErrors (P : ℝ) (errors : Law V) (Z : K → V) : Law ((K → F2) × V) :=
  ((coin P).prod (unif (K → F2))).bind fun c => errors.map fun x => (c.2, (if c.1 then x else 0) + codeword Z c.2)

variable {P : ℝ}

theorem ex_shear (Z : K → V) (φ : (K → F2) × V → ℝ) :
    ((unif (K → F2)).ex fun v => (unif V).ex fun y => φ (v, y + codeword Z v)) = (unif _).ex φ :=
  (ex_unif_pair fun x : (K → F2) × V => φ (x.1, x.2 + codeword Z x.1)).symm.trans <| ex_unif_comp
    (law_onto (f := fun x : (K → F2) × V => (x.1, x.2 + codeword Z x.1)) fun y => ⟨(y.1, y.2 - codeword Z y.1), by simp⟩) φ

theorem withErrors_unif (P0 : 0 ≤ P) (P1 : P ≤ 1) (Z : K → V) :
    withErrors P (unif V) Z = noisy P (law fun v => (v, codeword Z v)) := Law.ext' fun φ => by
  simp only [withErrors, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_coin P0 P1, ex_noisy P0 P1, ite_true, Bool.false_eq_true, ite_false,
    Law.ex_const, ex_shear, zero_add, ex_law]

/-- The hybrid in the middle can be read in two ways. On the left, the errors of long values are themselves noisy samples with the
secret `s'`. On the right are samples with the secret `(s, s')`, in which the second half of the public vector is a noisy function
of the first. -/
theorem withErrors_noisy (P0 : 0 ≤ P) (P1 : P ≤ 1) (η0 : 0 ≤ η) (η1 : η ≤ 1) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (rate : p * (1 - P * η) = P - P * η) (s : K → F2) (s' : W → F2) (Z : K → W → F2) :
    withErrors P (noisy η (law fun ξ => (ξ, codeword s' ξ))) (fun k => (Z k, s k + codeword s' (Z k))) =
      noisy (P * η) ((noisy p (law fun v => (v, codeword Z v))).map (withValue s s')) := Law.ext' fun φ => by
  have value (v : K → F2) : codeword (fun k => (Z k, s k + codeword s' (Z k))) v = (withValue s s' (v, codeword Z v)).2 := by
    have linear : codeword s' (codeword Z v) = codeword (fun k => codeword s' (Z k)) v := map_codeword (.mk' _ (codeword_add s')) Z v
    rw [withValue, linear]
    generalize codeword s' = f
    ext : 1 <;> simp only [codeword_def, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_add, Finset.sum_add_distrib]
  generalize (fun k => (Z k, s k + codeword s' (Z k))) = Z' at value
  have right (v) : (v, codeword Z' v) = withValue s s' (v, codeword Z v) := congrArg (Prod.mk v) (value v)
  have shifted (v ξ) : (v, (ξ, codeword s' ξ) + codeword Z' v) = withValue s s' (v, ξ + codeword Z v) := by
    simp only [value, withValue, Prod.mk_add_mk, codeword_add, add_left_comm]
  simp only [withErrors, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_coin P0 P1, ex_noisy (mul_nonneg P0 η0) (mul_le_one₀ P1 η0 η1),
    ex_noisy η0 η1, ex_noisy p0 p1, ite_true, Bool.false_eq_true, ite_false, Law.ex_const, ex_law, Law.ex_add, Law.ex_const_mul,
    zero_add, right, shifted, ex_shear Z' φ, ex_shear Z fun x => φ (withValue s s' x)]
  linear_combination
    (((unif _).ex fun v => φ (withValue s s' (v, codeword Z v))) - (unif _).ex fun x => φ (withValue s s' x)) * rate

/-- The secret and the public vectors may be written in two halves. -/
theorem of_halves (h : ((unif ((K → F2) × (W → F2))).bind fun s => (noisy p (law (withValue s.1 s.2))).iid M) ∼[ε] unif _) :
    NoisySamples M (K ⊕ W) F2 p ε := by
  let join (x : (K → F2) × (W → F2) × F2) := (Sum.elim x.1 x.2.1, x.2.2)
  have linear : Affine join := by unfold join; affine
  have joined : law join = unif _ := law_onto (fun y => ⟨(y.1 ∘ .inl, y.1 ∘ .inr, y.2), by simp [join]⟩) linear
  have halves : (law fun x : (K → F2) × (W → F2) => Sum.elim x.1 x.2) = unif _ :=
    law_onto fun y => ⟨(y ∘ .inl, y ∘ .inr), by simp⟩
  have sample (s : K → F2) (s' : W → F2) : (law (withValue s s')).map join = law fun v => (v, codeword (Sum.elim s s') v) := by
    rw [← law_comp halves, law_map]
    simp only [codeword_sumElim, Sum.elim_inl, Sum.elim_inr, join, withValue]
  have := h.map_samples join joined linear
  simp only [noisy_map joined, sample] at this
  rwa [NoisySamples, ← halves, law_bind]

/-- **The rates multiply** (Lemma 18.2). Long values with the rate `P / 2` and single bits with the rate `η` give single bits with the
rate `P η`. The hybrid argument adds errors in the public vectors, where they cannot be seen, until each hypothesis applies. -/
theorem product (long : NoisySamples M K ((W → F2) × F2) (P / 2) ε) (bits : NoisySamples M W F2 η δ)
    (P0 : 0 ≤ P) (P1 : P ≤ 1) (η0 : 0 ≤ η) (half : η ≤ 1 / 2) : NoisySamples M (K ⊕ W) F2 (P * η) (ε + δ + ε) := by
  have r1 := mul_le_mul_of_nonneg_left half P0
  obtain ⟨p, lower, p1, rate⟩ : ∃ p, P / 2 ≤ p ∧ p ≤ 1 ∧ p * (1 - P * η) = P - P * η :=
    have pos : 0 < 1 - P * η := by linarith
    ⟨_, (le_div_iff₀ pos).2 (by linarith [mul_nonneg P0 (mul_nonneg P0 η0)]), (div_le_one pos).2 (by linarith),
      div_mul_cancel₀ (P - P * η) pos.ne'⟩
  -- In the samples without error, the second half of the vector becomes a noisy function of the first.
  have first := Near.bind (unif ((K → F2) × (W → F2))) fun s _ =>
    Near.noisy_samples ((long.shorter (V' := W → F2) (by simp)).more_noise (by linarith) lower p1) (P * η) (withValue s.1 s.2)
      (by unfold withValue; affine)
  -- These are long values whose errors are samples with the secret `s'`. Replace the errors by uniform ones.
  let middle (s' : W → F2) (Z : K → (W → F2) × F2) := (withErrors P (noisy η (law fun ξ => (ξ, codeword s' ξ))) Z).iid M
  have second : ((unif _).bind fun Z => (unif _).bind fun s' => middle s' Z) ∼[δ]
      (unif (K → (W → F2) × F2)).bind fun Z => (noisy P (law fun v => (v, codeword Z v))).iid M :=
    Near.bind _ fun Z _ => withErrors_unif P0 P1 Z ▸
      Near.samplewise bits ((coin P).prod (unif (K → F2))) fun c x => (c.2, (if c.1 then x else 0) + codeword Z c.2)
  refine of_halves ((first.symm.trans (second.congr ?_ rfl)).trans (long.more_noise (by linarith) (by linarith) P1))
  have secrets (s' : W → F2) := law_onto (f := fun (x : (K → F2) × (K → W → F2)) k => (x.2 k, x.1 k + codeword s' (x.2 k)))
    fun Z => ⟨(fun k => (Z k).2 - codeword s' (Z k).1, fun k => (Z k).1), by simp⟩
  refine (Law.bind_comm _ _ _).trans ((Law.bind_congr _ fun s' => congrArg (Law.bind · (middle s')) (secrets s').symm).trans ?_)
  simp only [law_bind, middle, withErrors_noisy P0 P1 η0 (by linarith) (by linarith) p1 rate, unif_prod, Law.prod, Law.bind_bind,
    Law.bind_map]
  exact Law.bind_comm _ _ _

end NoisySamples
end OneHardCode
