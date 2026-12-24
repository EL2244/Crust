import PlantedXor.FreshNoise.Beaver
import PlantedXor.FreshNoise.Inputs
import PlantedXor.FreshNoise.TopUp

/-!
# Independent noise (Lemma 15.3)

A decomposition is one noisy codeword with a code built around it. Garbling makes a code whose noise is fresh. Every
wire of the circuit adds some noise. The total has low rank, because the inputs are few and the many gates are given
decompositions with a much smaller error.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Garbling

set_option synthInstance.maxSize 2048

variable {D : ℕ} {α : Type} [Setting D α]

/-- **The goal of Section 2.** There is a code with at most `q ^ κ` generators, whose words are families of `q ^ d`
matrices of side `q ^ l`, such that a uniform codeword plus fresh noise of rank at most `q ^ e` looks uniform. -/
def HasNoisyCode (α : Type) [Setting D α] (d l κ e : ℕ) : Prop :=
  ∃ (K : α → Type) (_ : ∀ a, Coded (K a)) (_ : ∀ a, Fintype (K a)) (𝓛 : ∀ a, Law (K a → Family d l a)) (r : α → ℕ),
    Sized K κ ∧ PTime code r ∧ (∀ᶠ a in large α, r a ≤ q a ^ e) ∧
      HidesCodewords 𝓛 fun a => noiseFamily (q a ^ l) (q a ^ d) (r a)

/-- The noise of the inputs and the noise of the gates add up to one noise family. -/
theorem Garbling.noise_bind_idealOutput {I G K : Type} [Fintype I] [Fintype G] [Fintype K] {n m : ℕ}
    (simulate : Law (K → Fin m → Square n)) (r₁ r₂ : ℕ) :
    (((noiseFamily n m r₁).iid I).bind fun E => idealOutput I G simulate (noiseFamily n m r₂) (∑ i, E i)) =
      (finalCode I G simulate).bind fun L =>
        (noiseFamily n m (Fintype.card I * r₁ + Fintype.card G * r₂)).bind (addCodeword L) := by
  rw [noiseFamily_add, ← Finset.card_univ, ← Finset.card_univ, ← noiseFamily_sum, ← noiseFamily_sum]
  exact Law.bind_comm ((noiseFamily n m r₁).iid I) (finalCode I G simulate) _

/-- The noise of `q ^ i` inputs and of `q ^ g` gates has low rank in total. -/
theorem Garbling.total_noise_le {a : α} {I G E i g e₁ e₂ e : ℕ} (hI : I ≤ q a ^ i) (hG : G ≤ q a ^ g) (hE : E ≤ q a)
    (few : i + e₁ < e) (small : g + e₂ + 1 < e) : I * q a ^ e₁ + G * (E * q a ^ e₂) ≤ q a ^ e := calc
  _ ≤ q a ^ i * q a ^ e₁ + q a ^ g * (q a * q a ^ e₂) := by gcongr
  _ = q a ^ (i + e₁) + q a ^ (g + e₂ + 1) := by ring
  _ ≤ q a ^ (e - 1) + q a ^ (e - 1) := add_le_add (q_pow_le a (by omega)) (q_pow_le a (by omega))
  _ ≤ q a ^ (e - 1) * q a := by grw [← mul_two, two_le_q a]
  _ = q a ^ e := pow_sub_one_mul (by omega) _

/-- **Lemma 15.3.** The plaintext has `κ₁ + 6` digits, and the circuit has `q⁴` inputs and `q ^ (D (κ₁ + 6) + 4)` gates. The
coefficient vectors of the gates are not encrypted, so their length does not affect the size of the circuit. -/
theorem garbling {d l κ₁ κ₂ e₁ e₂ e : ℕ} (inputs : HasUniformError α d l κ₁ e₁) (gates : AllDecomposable α d l κ₂ e₂)
    (few : e₁ + 5 ≤ e) (small : e₂ + D * (κ₁ + 6) + 6 ≤ e) (admissible : κ₁ + 6 ≤ longest α) :
    HasNoisyCode α d l (D * (κ₁ + 6) + κ₂ + 6) e := by
  obtain ⟨triple, simulate₁, htriple, hsimulate₁, hides, error⟩ := inputs
  obtain ⟨L, E, ρ, simulate₂, gate⟩ := exists_hidesGate gates
  obtain ⟨C, hC, decodes⟩ := exists_decoder α (κ₁ + 6)
  have add : PAdd code fun a : α => Family d l a := by fast
  have uniform : PUniform code fun a : α => Family d l a := by fast
  -- The numbers of inputs, of gates, of the generators of one gate, and of slots.
  have hI := (Sized.digits (α := α) 2).prod (.digits 2)
  have hG := (Sized.fin (Setting.ptime_strings (α := α) (κ₁ + 6)) (.of_forall (strings_le _))).prod hI
  have hK := Sized.const_mul (α := α) L κ₂
  have filled := (hI.prod (.const F2)).prod (.digits κ₁)
  have slots : Sized (fun a : α => Slot (Fin (q a ^ 2) × Fin (q a ^ 2)) (Fin (q a ^ κ₁))) (κ₁ + 6) :=
    ⟨filled.listed.option, filled.card_le.mono fun a le =>
      Finite.card_option.trans_le (le.trans_lt (Nat.pow_lt_pow_right (two_le_q a) (by omega)))⟩
  -- Behind the garbled circuit, the errors of the inputs look uniform.
  have hρ := gate.sampled
  have hsimulate₂ := gate.sampled_simulate
  have hgates := hC.gates
  have hidden := gate.revealsOnlySum (fun a => (C a).ordered) hgates hC.rank hI.listed hK.listed add uniform
  have alike := errors_alike_uniform hC ⟨htriple, hsimulate₁, hides⟩ (by fast) (Sized.digits κ₁).listed add uniform slots
    ⟨by omega, admissible⟩ decodes hidden
  -- Together with the noise of the gates, these errors are one sample of fresh noise.
  refine ⟨_, inferInstance, inferInstance, fun a => finalCode (Fin (q a ^ 2) × Fin (q a ^ 2))
      (Fin (strings (κ₁ + 6) a) × Fin (q a ^ 2) × Fin (q a ^ 2)) (simulate₂ a),
    fun a => Nat.card (Fin (q a ^ 2) × Fin (q a ^ 2)) * q a ^ e₁ +
      Nat.card (Fin (strings (κ₁ + 6) a) × Fin (q a ^ 2) × Fin (q a ^ 2)) * (E * q a ^ e₂),
    ((((hI.mono (by omega)).sum hG).mono (by omega)).sum (hG.prod hK)).mono (by omega), by ptime, ?_, by fast, by fast,
    Hybrid.congr_eventually alike (error.mono fun a error _ => ?_) (.of_forall fun a _ => (unif_bind_idealOutput _ _).symm)⟩
  · filter_upwards [hI.card_le, hG.card_le, eventually_le_q E] with a hI hG hE
    exact total_noise_le hI hG hE (by omega) (by omega)
  · have noise : (triple a).map errorOf = noiseFamily (q a ^ l) (q a ^ d) (q a ^ e₁) :=
      (Law.map_congr _ fun t => funext (errorOf_apply t)).trans error
    simp only [noise, noise_bind_idealOutput, Nat.card_eq_fintype_card]

end PlantedXor
