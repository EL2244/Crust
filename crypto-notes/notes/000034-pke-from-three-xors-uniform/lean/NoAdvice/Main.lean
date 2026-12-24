import NoAdvice.Statements
import NoAdvice.Objects.FromLpn
import NoAdvice.Objects.FromParities
import NoAdvice.Translation.Conclusions
import NoAdvice.Translation.LocalFunctions
import NoAdvice.Translation.Lpn

/-! # The theorems

An inverter that trains on practice problems shows that each assumption on a local function makes noisy parities hard
(`Inverter`). Noisy parities, or standard LPN, give the three objects of Three XORs in a form that an algorithm can draw
(`Objects`). And the hybrid arguments of Three XORs need no advice once they are given such objects (`General`). -/

namespace NoAdvice.Paper
open Complexity Cryptography

theorem noisy_predicates : NoisyPredicates := by
  rintro k P distinct m c range ⟨z, z', ne⟩ stretch
  obtain ⟨D, _, _, P', rate⟩ := exists_die range
  have rates {z z'} (h : NoisyPredicate.mean P' z = NoisyPredicate.mean P' z') : P z = P z' :=
    Rat.cast_injective ((rate z).symm.trans (h.trans (rate z')))
  have reads : NoisyPredicate.Reads P' := ⟨z, z', mt rates ne⟩
  have rounds : RoundsTo (fun _ z => bernoulliBit (P z)) (fun _ => P') m c :=
    .of_eq fun _ z => by rw [law_eq_bernoulliBit, rate]
  refine ⟨.of_working (NoAdvice.KeyHidden.givesParities reads stretch.stretches).givesPublicKeys
    fun _ h => h.working rounds fun _ _ _ same => by rw [rates same], fun p range => ?_⟩
  obtain ⟨_, _, _, Q, null⟩ := exists_die fun _ : Unit => range
  exact .of_working (NoAdvice.OutputsHidden.givesParities reads (Q ()) stretch.stretches).givesPublicKeys
    fun _ h => h.working rounds (null ())

theorem noisy_outputs : NoisyOutputs := by
  rintro k P η distinct m c varies ⟨μ, low, range⟩ stretch
  obtain ⟨N, ν, below, rounds⟩ := exists_roundsTo P (η := η) (fun n => ⟨(range n).1, by linarith [(range n).2]⟩) m c
  replace below (u) := (below u).trans (range _).2
  have fair : noiseRate (id : F2 → F2) = 1 / 2 := (Pke.pr_unif_eq (1 : F2)).trans (by simp)
  obtain ⟨search, decision⟩ :=
    withNoise_givesParities (D := F2) (distinct := distinct) (c := 2 * c + 4) varies low below stretch.stretches
  exact ⟨.of_working search.givesPublicKeys fun _ h => h.working rounds fun u z z' same => by
      simp only [flipped, (mean_withNoise_eq_iff ((below u).trans_lt low) z z').1 same],
    .of_working (decision id fair).givesPublicKeys fun _ h => h.working rounds fair⟩

theorem sparse_lpn : SparseLpn := fun k η distinct m c pos =>
  noisy_outputs k (∑ j, · j) η distinct m c ⟨0, Pi.single ⟨0, pos⟩ 1, by simp⟩

/-- One-wayness is the search form without noise. -/
theorem main_theorem : MainTheorem := fun k P distinct m c stretch =>
  have search (varies) := (noisy_outputs k P 0 distinct m c varies ⟨0, by simp, by simp⟩ stretch).1
  ⟨fun hard => (search (hard 0).varies).1 fun j => (hard j).keyHidden,
    fun δ pos hard => (search hard.varies).2 δ pos hard.keyHidden⟩

theorem standard_lpn : StandardLpn := fun q pos => by
  obtain ⟨E, -, general⟩ := public_keys_of_three_objects
  obtain ⟨x, g, two, objects⟩ := lpn_givesThreeObjects pos E
  obtain ⟨j₀, general⟩ := general x
  exact (objects (j₀ + g ^ g)).imp fun C h a b ha hb low => .of_working
    (general _ (Nat.le_add_right ..) g two ((Nat.le_add_left ..).trans Nat.lt_two_pow_self.le) _
      (h _ _ (lowNoise low ha hb))) fun _ hard => hard.working low

end NoAdvice.Paper
