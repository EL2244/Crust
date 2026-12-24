import TensorIsomorphism.Walk.Messages
import TensorIsomorphism.Walk.Relays
import TensorIsomorphism.Walk.Top

/-!
# The walk on a ladder is correct and secure (Theorem 7.4)

A run on a ladder meets the four conditions of Lemma 7.3, and a session consists of `N` such runs.
-/

noncomputable section
namespace TensorIsomorphism.Ladder
open Complexity Cryptography

/-- The bound of Theorem 7.4 on Eve's advantage. -/
def advantageBound (𝓛 : Ladder) (lam : ℕ) (ε ζ δ : ℝ) : ℝ :=
  4 * lam * 𝓛.Λ * (𝓛.D * (ε + 2 * ζ) + 2 * (𝓛.L - 1) * ε + δ)

variable {𝓛 : Ladder} {𝒜 : Adversaries} {ζ δ ε : ℝ} {sampler answers lam S : ℕ}

theorem Valid.error_le (valid : 𝓛.Valid ζ δ sampler) (lam : ℕ) : (𝓛.walk lam).error ≤ Real.exp (-lam) :=
  (𝓛.error_eq lam).trans_le (Law.ex_le_const _ fun κ => valid.balanced.error_le κ lam)

/-- **The reduction runs Eve once.** Let her be any randomized function. If no small circuit turns her into a
distinguisher at any level, then she cannot tell the key from a fresh bit. -/
theorem Valid.advantage_le (valid : 𝓛.Valid ζ δ sampler) (fast : 𝓛.AnswersIn answers) {Eve}
    (hide : ∀ j < 𝓛.L, Fools Eve (sampler + answers) ε (maskedPair (𝓛.μ (j + 1)) (𝓛.mask (j + 1)))
      ((𝓛.μ (j + 1)).prod (𝓛.μ (j + 1)))) :
    advantage Eve (𝓛.walk lam).session (((𝓛.walk lam).session.map Prod.fst).prod (unif F2)) ≤
      𝓛.advantageBound lam ε ζ δ := by
  have relays (i : ℕ) (h : i + 1 < 𝓛.L) : Fools Eve 0 ε (𝓛.run.relay 0 (i + 1)) (𝓛.run.stop 0 i) :=
    relay_looks_like_stop ⟨i, by omega⟩ ((hide i (by omega)).mono (Nat.zero_le _) le_rfl) h
  have hidden := valid.balanced.key_hidden relays (valid.top_hides_bit fast hide) lam
  rw [session_eq]
  exact (hidden.map_proj ((isProj_layout.comp IsProj.id.fst).prodMk IsProj.id.snd)).advantage_le

theorem Valid.secure (valid : 𝓛.Valid ζ δ sampler) (fast : 𝓛.AnswersIn answers)
    (hide : ∀ j ∈ Set.Icc 1 𝓛.L,
      MasksHide 𝒜 (𝓛.μ j) (𝓛.mask j) (S + 𝒜.cost (sampler + answers) (𝓛.sessionBits lam)) ε) :
    Secure 𝒜 (𝓛.walk lam) S (𝓛.advantageBound lam ε ζ δ) :=
  Adversaries.cannotTell_iff.2 fun _ small =>
    valid.advantage_le fast fun j lt => Adversaries.CannotTell.fools (hide (j + 1) ⟨j.succ_pos, lt⟩) small

end TensorIsomorphism.Ladder
