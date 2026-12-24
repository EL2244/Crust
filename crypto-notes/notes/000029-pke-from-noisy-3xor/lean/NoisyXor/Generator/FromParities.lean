import NoisyXor.Generator.Tilting
import NoisyXor.Levels
import Shared.Probability.Part

/-! # Noisy parities are a noisy local generator

Lay the `κ` blocks of the key side by side in one key, and drop the samples that are not needed. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter

variable {G : GateSet} {κ u m s d : ℕ} {μ ε : ℝ} {I X : Type} [Fintype I]

/-- The true value of a parity sample. -/
def parityValue (a : Fin κ → Str u) (x : Fin κ → Str u → F2) : F2 := ∑ h, x h (a h)

/-- Parity samples, as left sides and noisy right sides. -/
theorem parities_look_uniform (hard : paritySamples (Fin κ) μ u m ≈[G; s, ε] unif _) (few : Fintype.card I ≤ m) :
    LooksUniformGiven G s ε (unif (I → Fin κ → Str u)) (noisyValues μ parityValue) := by
  obtain ⟨pick⟩ : Nonempty (I ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  let split (v : Fin m → (Fin κ → Str u) × F2) := (fun i => (v (pick i)).1, fun i => (v (pick i)).2)
  have split_iid (out : (Fin κ → Str u) → Law F2) : ((joint (unif _) out).iid (Fin m)).map split =
      joint (unif (I → Fin κ → Str u)) fun a => Law.pi fun i => out (a i) := by
    rw [unif_fun I, ← joint_iid]
    exact congrArg (Law.map · unzip) (Law.pi_map_comp (fun _ : Fin m => joint (unif _) out) pick.injective)
  have real : (paritySamples (Fin κ) μ u m).map split = joint (unif _) (noisyValues μ parityValue) :=
    (Law.bind_congr _ fun x => split_iid fun a => (bernoulliBit μ).map (parityValue a x + ·)).trans (Law.bind_comm _ _ _)
  have ideal : (unif _).map split = (unif (I → Fin κ → Str u)).prod (unif (I → F2)) := by
    rw [unif_fun (Fin m), ← unif_prod_unif, unif_fun I F2]
    exact split_iid fun _ => unif F2
  rw [LooksUniformGiven, ← real, ← ideal]
  exact hard.map_proj (by simp only [split]; fun_prop)

/-- The same with the blocks placed inside a key with the positions `X`. -/
theorem exists_localMap_of_parities [Bits X] [Finite X] (place : Fin κ × Str u ↪ X)
    (hard : LooksUniformGiven G (s + Fintype.card I * tableSize (Fin κ → Str u) (Fin κ → X)) ε (unif (I → Fin κ → Str u))
      (noisyValues μ parityValue)) : ∃ F : Law (LocalMap κ X I), LooksUniformGiven G s ε F (noisyOutputs μ) := by
  let wire (a : I → Fin κ → Str u) : LocalMap κ X I := fun i => (fun h => place (h, a i h), fun z => ∑ h, z h)
  have blocks : (law fun (x : X → F2) h v => x (place (h, v))) = unif (Fin κ → Str u → F2) :=
    (law_comp (law_restrict (Ω := F2) place.injective) (Equiv.curry _ _ _)).trans (law_bijective (Equiv.bijective _))
  have outputs (a : I → Fin κ → Str u) : noisyValues μ parityValue a = noisyOutputs μ (wire a) := by
    rw [noisyValues, ← blocks]
    rfl
  have circ : HasCirc wire (Fintype.card I * tableSize (Fin κ → Str u) (Fin κ → X)) := .pi_const fun i =>
    ((HasCirc.table fun (a : Fin κ → Str u) h => place (h, a h)).comp_proj
      (IsProj.apply (δ := fun _ : I => Fin κ → Str u) i)).prodMk
      ((IsProj.const _).hasCirc (s := 0))
  have wired := IndistWith.map (s' := s) hard
    ((circ.comp_proj IsProj.id.fst).prodMk (IsProj.id.snd.hasCirc (s := 0))) le_rfl
  rw [funext outputs] at wired
  exact ⟨law wire, wired⟩

theorem generator_of_parities (hd : 0 < d) {e : ℕ} (he : 0 < e) :
    Gives (HardParities G κ μ d) (NoisyGenerator G κ μ (2 * d) e) := by
  refine ⟨2 * κ + 5, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * κ + 1), eventually_ge_atTop (2 * κ * (2 * d)),
    show ∀ᶠ v : ℕ in atTop, e * 2 ^ κ * v ≤ 2 ^ v by generalize e * 2 ^ κ = c; growth] with v large larger small L _ hard
  obtain ⟨u, rfl⟩ : ∃ u, v = u + κ := ⟨v - κ, by omega⟩
  have parities := hard u (Nat.div_le_of_le_mul (by nlinarith)) (L + (2 * (u + κ) + (2 * (κ * (u + κ)) + 2)) + 1)
    (by nlinarith)
  obtain ⟨place⟩ : Nonempty (Fin κ × Str u ↪ Fin (2 ^ (u + κ))) := Function.Embedding.nonempty_of_card_le <| by
    simpa [pow_add, mul_comm] using Nat.mul_le_mul_left (2 ^ u) (Nat.lt_two_pow_self (n := κ)).le
  refine exists_localMap_of_parities place ((parities_look_uniform parities ?_).mono ?_ ?_)
  · exact (Fintype.card_fin _).trans_le (stretch_add_le hd larger)
  · refine add_le_two_pow le_rfl (mul_le_two_pow ?_ (tableSize_le ?_ ?_))
    · exact (Fintype.card_fin _).trans_le (stretch_le _ _)
    · simpa [len_fun] using Nat.mul_le_mul_left κ (u.le_add_right κ)
    · simp [len_fun, len_positions]
  · refine one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos he (by omega)) ?_
    rw [pow_add, mul_right_comm] at small
    exact_mod_cast Nat.le_of_mul_le_mul_right small (Nat.two_pow_pos κ)

end NoisyXor
