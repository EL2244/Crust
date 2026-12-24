import GoldreichFromLpn.Predicate.Reuse
import GoldreichFromLpn.Statements

/-! # The idea (Sections 1 and 2)

The generator cannot make the noise, and no function simply ignores it. But an error can be made to undo its own
damage. -/

namespace GoldreichFromLpn
open Complexity Cryptography Finset

theorem local_noise_is_not_rare : LocalNoiseIsNotRare := fun d f ⟨z, one⟩ => by
  simpa [mass_unif] using (unif (Str d)).mass_le_pr (E := (f · = 1)) one

theorem reuse_is_necessary : ReuseIsNecessary := by
  intro t s hs φ g unused tolerates c
  have flip (z : Str t) (u : Fin t) : g (z + Pi.single u 1) = g z := by
    simpa [unused, ← Pi.zero_def] using
      tolerates z [_] le_rfl (List.forall_mem_singleton.2 (.own u ⟨0, hs⟩ (unused u)))
  suffices ∀ z, g (z + c) = g z by simpa using this 0
  induction c using Pi.single_induction with
  | zero => simp
  | add v w first second => exact fun z => by rw [← add_assoc, second, first]
  | single u b => rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [flip]

/-- The two sensitive coordinates keep their samples. Each has a partner that reuses its sample, so that every error
moves the string one or two steps along its ring in Figure 1. -/
theorem four_bits_tolerate_one_error : FourBitsTolerateOneError := fun c => by
  obtain ⟨H, partner, outside, injective, safe, paired⟩ : ∃ (H : Finset (Fin 4)) (partner : Fin 4 → Fin 4),
      (∀ u ∈ H, partner u ∉ H) ∧ (∀ u v, partner u = partner v → u = v) ∧ (∀ v ∉ H, sort (c + Pi.single v 1) = sort c) ∧
      ∀ u ∈ H, sort (c + (Pi.single u 1 + indicator {partner u})) = sort c := by
    have ring : ∀ c, ∃ axis : Fin 4, let H : Finset (Fin 4) := {u | IsSensitive sort c {u}}
        (∀ u ∈ H, axis - u ∉ H) ∧ (∀ u v, axis - u = axis - v → u = v) ∧ (∀ v ∉ H, sort (c + Pi.single v 1) = sort c) ∧
        ∀ u ∈ H, sort (c + (Pi.single u 1 + indicator {axis - u})) = sort c := by decide +kernel
    exact (ring c).elim fun axis h => ⟨_, (axis - ·), h⟩
  obtain ⟨φ, kinds⟩ := exists_reuseMap (s := 1) H (fun d => {partner d.1})
    (fun d v mem => mem_singleton.1 mem ▸ outside _ d.1.2) fun d d' v mem mem' =>
      Prod.ext (Subtype.ext (injective _ _ ((mem_singleton.1 mem).symm.trans (mem_singleton.1 mem'))))
        (Subsingleton.elim ..)
  refine ⟨φ, fun
    | [], _, _ => by simp
    | [w], _, pattern => ?_⟩
  rcases kinds w (pattern w (by simp)) with ⟨d, rfl⟩ | ⟨v, mem, rfl⟩
  · simpa using paired _ d.1.2
  · simpa using safe v mem

end GoldreichFromLpn
