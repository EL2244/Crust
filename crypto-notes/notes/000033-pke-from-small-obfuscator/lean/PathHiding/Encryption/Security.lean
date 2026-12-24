import PathHiding.Encryption.FalseTag
import PathHiding.Encryption.HiddenBranch

/-! # The encapsulation is secure (Theorem 9.3b) -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

namespace Scheme

/-- **The real world looks like the ideal one,** by way of the world in which Start lies to the sender. -/
theorem real_alike_ideal : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → K.real ∼[A, e] K.ideal :=
  ⟨_, fun {N A K} h => calc K.real
    _ ∼[A, _] K.hybrid 0 := simulate_programs.choose_spec h
    _ ∼[A, _] K.hybrid (3 * N + 1) := tell_the_lie.choose_spec h
    _ ∼[A, _] K.middle := restore_steps.choose_spec h
    _ ∼[A, _] K.ideal := take_back_the_lie.choose_spec h⟩

theorem sound_of_parts {N B S : ℕ} {ε : ℝ} {K : Scheme N} (sized : K.PartsHaveSize B) (correct : K.PartsAreCorrect)
    (secure : K.PartsAreSecure S ε) (margin : ℕ) :
    K.Sound ⟨N + B, S, ε + 1 / 2 ^ N, add_nonneg (Indist.nonneg secure.mask) (by positivity), margin⟩ := by
  have le := B.le_add_left N
  have weaker : ε ≤ ε + 1 / 2 ^ N := le_add_of_nonneg_right (by positivity)
  have encoding {State Out : Type} [Bits State] [Bits Out] {d : ℕ} {E : Encoding State Out d} (h : E.HasSize B) :
      E.HasSize (N + B) := ⟨h.coins.trans le, h.length.trans le, h.enc.mono le, h.read.mono le⟩
  exact ⟨N.le_add_right B,
    ⟨sized.children.mono le, sized.leaf.mono le, sized.mask.mono le, encoding sized.start, fun i => encoding (sized.step i)⟩,
    correct,
    ⟨Indist.mono secure.children le_rfl weaker, Indist.mono secure.leaf le_rfl weaker, Indist.mono secure.mask le_rfl weaker,
      fun z a a' agree => (secure.start z a a' agree).mono le_rfl weaker,
      fun i z a a' agree => (secure.step i z a a' agree).mono le_rfl weaker⟩,
    le_add_of_nonneg_left (Indist.nonneg secure.mask)⟩

end Scheme

theorem encapsulation_is_secure : EncapsulationIsSecure :=
  let ⟨e, alike⟩ := Scheme.real_alike_ideal
  ⟨e, fun _ _ _ sized correct S _ secure => (alike (Scheme.sound_of_parts sized correct secure e)).indist le_rfl S le_rfl⟩

end PathHiding
