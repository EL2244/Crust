import DecodingToLWE.LongLists.Hybrids

/-! # LPN samples with related secrets

Take independent secrets `h y`, and let sample `i` use the combination of them with the known coefficients `d i`. Under LPN,
all samples whose combination is not zero look uniform, whatever has been added to them. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {I N Y : Type} [Fintype I] [Fintype N] [Fintype Y] {β : Law 𝔽} {P P' : I → Prop}

/-- Sample `i` is an LPN sample for `secret i`, with noise from `β`, to which `message i` is added. The samples in `P` are uniform
instead. -/
def lpnSamples (β : Law 𝔽) (P : I → Prop) (secret : I → N → 𝔽) (message : I → 𝔽) : Law (Samples 𝔽 I N) :=
  joint (unif (Matrix I N 𝔽)) fun A => withNoise β P fun i => A i ⬝ᵥ secret i + message i

theorem lpnSamples_congr {secret secret' : I → N → 𝔽} {message message' : I → 𝔽} (same : ∀ i, P i ↔ P' i)
    (agree : ∀ i, ¬ P i → secret i = secret' i ∧ message i = message' i) :
    lpnSamples β P secret message = lpnSamples β P' secret' message' :=
  congrArg (joint _) (funext fun _ => withNoise_congr same fun i h => by rw [(agree i h).1, (agree i h).2])

theorem lpnSamples_all (all : ∀ i, P i) (secret : I → N → 𝔽) (message : I → 𝔽) : lpnSamples β P secret message = unif _ := by
  simp only [lpnSamples, withNoise_all all]
  exact joint_unif

/-- **A sample that involves a fresh secret looks uniform.** Each fresh secret is the seed of a pad for the samples that
involve it. -/
theorem related_secrets [Subroutines] {K a b : ℕ} (lpn : ProgramHard (uniformEquations 𝔽 I N (iid β I)).adv (K ^ b)) (two : 2 ≤ K)
    (hI : #I ≤ K ^ 20) (hN : #N ≤ K) (hY : #Y ≤ K) (loss : a + 60 ≤ b) (d : I → Y → 𝔽) (secret : I → N → 𝔽) (message : I → 𝔽) :
    Alike (unif (Y → N → 𝔽) >>= fun h => lpnSamples β (fun _ => False) (fun i => secret i + ∑ y, d i y • h y) message)
      (lpnSamples β (d · ≠ 0) secret message) (K ^ a) := by
  have := Gates.bits (L := K ^ 2) (by poly)
  have linear (k : Y) (i : I) (A : Matrix I N 𝔽) :
      DependsOn (fun h : Y → N → 𝔽 => A i ⬝ᵥ (secret i + ∑ y, d i y • h y) + message i - d i k * (A i ⬝ᵥ h k)) {k}ᶜ := by
    intro h h' same
    have others : ∑ y ∈ Finset.univ.erase k, d i y • h y = ∑ y ∈ Finset.univ.erase k, d i y • h' y :=
      Finset.sum_congr rfl fun y mem => by rw [same y (Finset.ne_of_mem_erase mem)]
    simp only [← Finset.add_sum_erase _ _ (Finset.mem_univ k), others, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have padded : Padded (fun (A : Matrix I N 𝔽) (s : N → 𝔽) i => A i ⬝ᵥ s) id (fun _ => 0) (fun k i => d i k ≠ 0)
      fun h A i => A i ⬝ᵥ (secret i + ∑ y, d i y • h y) + message i :=
    { distinct := fun _ _ _ _ _ => id
      only_pad := fun k i A ne => by simpa only [(by decide : ∀ c : 𝔽, c ≠ 0 → c = 1) _ ne, one_mul, id] using linear k i A
      earlier := fun k i A zero => .inl (by simpa only [not_not.1 zero, zero_mul, sub_zero] using linear k i A) }
  refine (padded.alike (𝒢 := unif _) (ν := β) (P := (d · ≠ 0)) lpn two ((Adds.ring _ 𝔽).le (by poly)) (fun _ _ => by wire; sized)
    (fun _ _ => by wire; sized) hI (by poly) (fun _ => Function.ne_iff) loss).congr rfl ?_
  exact (bind_congr fun h => lpnSamples_congr (fun _ => .rfl) fun i zero => by simp [not_not.1 zero]).trans (bind_const _ _)

end DecodingToLWE
