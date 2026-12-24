import ShannonKEM.Bridge.Means
import ShannonKEM.Specification.Sampler.DistributionOfKey
import ShannonKEM.Statements.Classical
/-!
# The sampler, in terms of distributions

The sampler reaches every tuple of vectors of weight `t`, and none much more often than the uniform
distribution does.
-/
noncomputable section
namespace ShannonKEM.KEM.Bridge
variable {P : Params} {ℓ : ℕ}

abbrev Weighted (P : Params) : Type := OfWeight (Fin P.k ⊕ Fin P.k) P.t

theorem hasWeight_iff {e : P.SecretVector} : P.HasWeight e ↔ Nat.card {j // e j = 1} = P.t := by
  rw [Params.HasWeight, hammingNorm_eq_card_ones, card_filter_eq_card_subtype]

theorem nonempty_weighted (h : P.t ≤ P.k + P.k) : Nonempty (Weighted P) :=
  ⟨Slots.words8 (l := 1) h 0 0⟩

theorem iid_hasWeight [Nonempty (Weighted P)] (ℓ : ℕ) : ((unif P.SecretVector).cond P.HasWeight).iid
    (Fin ℓ) = law fun (e : Fin ℓ → Weighted P) i => (e i).1 := by
  have same : P.HasWeight = fun e => Nat.card {j // e j = 1} = P.t :=
    funext fun e => propext hasWeight_iff
  have one : (unif P.SecretVector).cond P.HasWeight = law fun e : Weighted P => e.1 := by
    have : Nonempty {e : P.SecretVector // Nat.card {j // e j = 1} = P.t} := ‹Nonempty (Weighted P)›
    rw [same]
    exact unif_cond_eq_law _
  rw [one]
  exact (law_pi_eq_pi fun (_ : Fin ℓ) (e : Weighted P) => e.1).symm

theorem pr_le_of_nearlyUniform {α β : Type} [Finite α] [Nonempty α] [Finite β]
    [Nonempty β] {ρ : ℚ} {φ : α → β} (h : Scheme.NearlyUniform ρ φ) (E : β → Prop) :
    (unif α).pr (fun a => E (φ a)) ≤ ρ * (unif β).pr E := by
  rw [← cast_Pr, ← cast_Pr, ← Rat.cast_mul]
  exact Rat.cast_le.2 (h (fun b => ind (E b)) fun _ => ind_nonneg _)

/-- For `ℓ` vectors, the density of the sampler is within `1 / D` of 1. -/
abbrev BiasFits (P : Params) (ℓ D : ℕ) : Prop :=
  8 ≤ P.t ∧ P.t ≤ P.k + P.k ∧ 0 < D ∧ ℓ * (P.t / 8) * (P.k + P.k) ^ 8 * (D + 1) ≤ 2 ^ 512

theorem sampler_onto (fits : BiasFits P ℓ 1) (e : Fin ℓ → P.SecretVector)
    (weight : ∀ i, P.HasWeight (e i)) : ∃ b, Slots.sampleVectors P.k ℓ P.t b = e := by
  obtain ⟨eight, ht, pos, room⟩ := fits
  have := nonempty_weighted ht
  let E (w : Fin ℓ → Weighted P) := (fun i => (w i).1) = e
  have possible : (0 : ℚ) < Pr E := (Rat.cast_pos (K := ℝ)).1 <| by
    rw [cast_Pr]
    exact pr_unif_pos ⟨fun i => ⟨e i, hasWeight_iff.1 (weight i)⟩, rfl⟩
  refine (unif _).exists_of_pr_pos ?_
  rw [← cast_Pr]
  exact Rat.cast_pos.2 (lt_of_lt_of_le (mul_pos (by norm_num) possible)
    (Slots.Groups.both eight ht pos room (fun w => ind (E w)) fun _ => ind_nonneg _).1)

theorem sampler_close {D : ℕ} (fits : BiasFits P ℓ D) :
    _root_.Close (1 / D) (law (Slots.sampleVectors P.k ℓ P.t))
      (((unif P.SecretVector).cond P.HasWeight).iid (Fin ℓ)) := by
  obtain ⟨eight, ht, pos, room⟩ := fits
  have := nonempty_weighted ht
  rw [iid_hasWeight]
  have above (E) : (law (Slots.sampleVectors P.k ℓ P.t)).pr E ≤
      (law fun (e : Fin ℓ → Weighted P) i => (e i).1).pr E + 1 / D := by
    refine (pr_le_of_nearlyUniform (φ := Slots.words8 ht) (ρ := (D + 1) / D)
      (fun f h => (Slots.Groups.both eight ht pos room f h).2) fun w => E fun i => (w i).1).trans ?_
    push_cast
    rw [add_div, div_self (Nat.cast_ne_zero.2 pos.ne'), add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (Law.pr_le_one _ _))
  intro E
  have below := above (¬ E ·)
  rw [Law.pr_not, Law.pr_not] at below
  exact abs_sub_le_iff.2 ⟨by linarith [above E], by linarith⟩

/-- The overlap test rejects a fraction `s` of the candidates, which raises the density by less than
1.1%. -/
abbrev RejectionFits (P : Params) (s : ℚ) : Prop :=
  8 ≤ P.t ∧ (P.t ≤ P.k + P.k ∧ P.ℓA * P.t * (P.k + P.k) * 268435457 ≤ 2 ^ 64 ∧ s ≤ 1 / 21) ∧
  0 ≤ s ∧ (268435457 / 268435456 : ℚ) ≤ 1011 / 1000 ∧
    268435457 / 268435456 + 268435457 / 268435456 * s * (1011 / 1000) ≤ 1011 / 1000

theorem key_density {s : ℚ} (rejection : Slots.RejectionBound (P.k + P.k) P.ℓA P.t P.overlap s)
    (fits : RejectionFits P s) (e : Fin P.ℓA → P.SecretVector) :
    (law fun x : Slots.Samples P.ℓA P.t => Slots.sampleKey P.k P.overlap x).mass e ≤
      1011 / 1000 * (((unif P.SecretVector).cond P.HasWeight).iid (Fin P.ℓA)).mass e := by
  have := nonempty_weighted fits.2.1.1
  obtain ⟨vectors, same, dense, -⟩ := Slots.keyed rejection fits.1 fits.2.1 fits.2.2
  rw [iid_hasWeight, law_congr same]
  exact (pr_le_of_nearlyUniform dense fun w => (fun i => (w i).1) = e).trans_eq
    (congrArg (· * _) (by norm_num))

end ShannonKEM.KEM.Bridge
