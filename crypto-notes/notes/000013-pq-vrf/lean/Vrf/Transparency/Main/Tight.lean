import Vrf.Transparency.Proof.AtOnce
import Vrf.Transparency.Proof.TightPlanted
import Vrf.Transparency.Main.Counts
/-! # The ideal permutation against many pairs -/
namespace Vrf.Transparency
open Common Labelling
theorem tight_weakPrf : Ideal.TightWeakPrf := Ideal.tightWeakPrf
theorem tight_many : Ideal.TightMany := Ideal.tightMany
theorem tight_planted : Ideal.TightPlanted := Ideal.tightPlanted
theorem tight_generation : Ideal.TightGeneration := Ideal.tightGeneration
theorem tight_planted_generation : Ideal.TightPlantedGeneration := Ideal.tightPlantedGeneration
theorem planted_count : Ideal.PlantedCount := by
  intro G X U Y Key Pub Z P K S R V N L rel Γ read pubs two test t g np nv ns d F law h
  refine Costs.iff.1 (.map _ ((trial_costs L law two t (o := fun | .pass (.inr (.inr _)) => 1 | _ => 0) (a := 0)
    (serve_costs L law two t (fun _ => rfl) ((Costs.iff.2 h).mono ?_ le_rfl) _)).mono ?_ le_rfl))
  · rintro (((c | c | c) | z) | _ | ⟨_, _, _ | _⟩ | _ | _) <;> simp [backWeight]
  · rintro (((c | c | c) | z) | _ | _) <;> simp [tellWeight]
end Vrf.Transparency
