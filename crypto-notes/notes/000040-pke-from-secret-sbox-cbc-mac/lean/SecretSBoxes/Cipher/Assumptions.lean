import SecretSBoxes.Circuits

/-!
# The three assumptions on the cipher, from the strongest to the weakest

A circuit that fails on a uniform key fails on some key. A circuit that computes the cipher can be run on every block,
and the codebook gives a key. And fewer samples only make it harder to compute the cipher.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes.Cipher
open Complexity

variable {K w M M' Z : ℕ}

theorem HardForSomeKey.smaller (K w M : ℕ) : Antitone (HardForSomeKey K w M) :=
  fun _ _ le ⟨Λ, admissible, hard⟩ => ⟨Λ, admissible, fun A size => hard A (size.mono le)⟩

theorem HardOnAverage.hardForSomeKey {Λ : Mixing K w} (hard : HardOnAverage Λ M Z) (admissible : Admissible Λ) :
    HardForSomeKey K w M Z :=
  ⟨Λ, admissible, fun A size => (Law.exists_le_ex _ _).imp fun _ belowAverage => belowAverage.trans_lt (hard A size)⟩

/-- The second claim of Lemma 9.11, from the first. -/
theorem HardForSomeKey.codebookIsHard {s : ℕ} (hard : HardForSomeKey K w M (s + Fintype.card (Block K w) * Z))
    (recover : ∀ Λ : Mixing K w, Admissible Λ → ∃ R : (Block K w → Block K w) → Tables K w,
      HasCirc R s ∧ ∀ S, Equivalent Λ (R (encrypt Λ S)) S) : CodebookIsHard K w M Z := by
  intro A size
  obtain ⟨Λ, admissible, hard⟩ := hard
  obtain ⟨R, sizeR, correct⟩ := recover Λ admissible
  have everyBlock : HasCirc (fun data x => A (data, x)) (Fintype.card (Block K w) * Z) :=
    .pi_const fun x => size.comp_proj (IsProj.id.prodMk (.const x))
  obtain ⟨S, fails⟩ := hard _ (sizeR.comp everyBlock)
  refine ⟨Λ, S, admissible, lt_of_le_of_lt (Law.pr_mono _ fun data right => ?_) fails⟩
  simpa only [right] using correct S

theorem CodebookIsHard.fewer_samples (hard : CodebookIsHard K w M Z) (le : M' ≤ M) : CodebookIsHard K w M' Z := by
  intro A size
  have drop : IsProj fun p : Data K w M × Block K w => (fun i => p.1 (Fin.castLE le i), p.2) := by fun_prop
  obtain ⟨Λ, S, admissible, fails⟩ := hard _ (size.comp_proj drop)
  refine ⟨Λ, S, admissible, ?_⟩
  rwa [← samples_sublist _ (Fin.castLE_injective le)]

end SecretSBoxes.Cipher
