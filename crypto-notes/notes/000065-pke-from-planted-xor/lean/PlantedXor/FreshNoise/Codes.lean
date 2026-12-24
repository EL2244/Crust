import PlantedXor.FreshNoise.Codewords
import PlantedXor.Hybrids.Many

/-!
# Codes whose noisy codewords look uniform

This is "the goal" of Section 2, a substitute for LPN. As with LPN, one noisy codeword is as good as many. The property
also survives if uniform generators are appended to the code.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset Function

section
variable {β : Type} {e : β → Tree} {K V : β → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (V a)]
  [∀ a, AddCommGroup (V a)] [∀ a, Module F2 (V a)] {L : ∀ a, K a → V a}

@[ptime] theorem ptime_codeword {s : ∀ a, K a → F2} (hV : PAdd e V) (hL : PTime e L) (hs : PTime e s) :
    PTime e fun a => codeword (L a) (s a) := by
  have hK := hL.listed
  simp only [codeword_apply]
  ptime

@[ptime] theorem papprox_addCodeword {v : ∀ a, V a} (hV : PAdd e V) (hL : PTime e L) (hv : PTime e v) :
    PApprox e fun a => addCodeword (L a) (v a) := by
  have hK := hL.listed
  unfold addCodeword
  ptime

@[ptime] theorem papprox_noisyCodeword {χ : ∀ a, Law (V a)} (hV : PAdd e V) (hχ : PApprox e χ) (hL : PTime e L) :
    PApprox e fun a => noisyCodeword (χ a) (L a) := by
  have hK := hL.listed
  unfold noisyCodeword
  ptime

end

variable {D : ℕ} {α : Type} [Setting D α] {K K' J V : α → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)]
  [∀ a, Coded (K' a)] [∀ a, Fintype (K' a)] [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (V a)]
  [∀ a, AddCommGroup (V a)] [∀ a, Module F2 (V a)] [∀ a, Finite (V a)]

/-- **The goal.** A uniform codeword plus fresh noise from `χ` looks uniform, even to someone who knows the generators,
which are drawn from `𝓛`. -/
structure HidesCodewords (𝓛 : ∀ a, Law (K a → V a)) (χ : ∀ a, Law (V a)) : Prop where
  sampled : PApprox code 𝓛
  sampled_noise : PApprox code χ
  alike : (fun a => (𝓛 a).bind fun L => (χ a).bind (addCodeword L)) ≈ₕ fun a => (𝓛 a).prod (unif (V a))

namespace HidesCodewords
variable {𝓛 : ∀ a, Law (K a → V a)} {χ : ∀ a, Law (V a)}

/-- Many noisy codewords of one code look uniform. This is why the noise has to be independent of the code. -/
theorem many (h : HidesCodewords 𝓛 χ) (hJ : Listed code J) (add : PAdd code V) (uniform : PUniform code V) :
    (fun a => (𝓛 a).bind fun L => ((noisyCodeword (χ a) L).iid (J a)).map fun W => (L, W)) ≈ₕ
      fun a => (𝓛 a).prod (unif (J a → V a)) := by
  have hχ := h.sampled_noise
  have many := Hybrid.iid_given (ρ := 𝓛) (fun a L => noisyCodeword (χ a) L) (fun a _ => unif (V a))
    (Hybrid.congr h.alike (fun _ _ => rfl) fun _ _ => rfl) hJ
  exact Hybrid.congr many (fun _ _ => rfl) fun a _ => by simp only [unif_fun, Law.prod]

theorem append (h : HidesCodewords 𝓛 χ) (hK : Listed code K) (hK' : Listed code K') (add : PAdd code V)
    (uniform : PUniform code V) : HidesCodewords (fun a => appendUniform (K' a) (𝓛 a)) χ := by
  have h𝓛 := h.sampled
  refine ⟨by fast, h.sampled_noise, Hybrid.use h.alike (fun a _ y => (unif (K' a → V a)).bind fun L' =>
    law fun s' : K' a → F2 => (fun k => Sum.elim y.1 L' k, y.2 + codeword L' s'))
    (.of_forall fun a _ => Law.ext' fun φ => ?_) (.of_forall fun a _ => Law.ext' fun φ => ?_)⟩
  · have halves : unif (K a ⊕ K' a → F2) = (unif (K a → F2)).bind fun s => (unif (K' a → F2)).map (Sum.elim s) := by
      rw [unif_fun, unif_fun, unif_fun]
      exact Law.pi_sumElim _
    simp only [appendUniform, addCodeword, Law.ex_bind, Law.ex_map, ex_law, halves]
    simp only [Law.ex_comm (unif (K' a → V a)), codeword_sumElim, Sum.elim_inl, Sum.elim_inr, add_right_comm]
  · have shift (L : K a ⊕ K' a → V a) (c : V a) := ex_unif_comp (law_add_right c) fun y => φ (L, y)
    simp only [appendUniform, Law.ex_bind, Law.ex_prod, ex_law]
    simp only [Law.ex_comm (unif (V a)), shift, Law.ex_const]

end HidesCodewords
end PlantedXor
