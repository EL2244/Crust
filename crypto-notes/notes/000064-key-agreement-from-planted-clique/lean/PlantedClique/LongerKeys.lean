import PlantedClique.Statements
import Shared.Cryptography.PublicKey.ProtocolOperations

/-!
# Independent copies give a longer key

The copies run in parallel, so they need no further messages. Their errors add up, and so do Eve's advantages, by a
hybrid argument. The paper mentions this in Section 1.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Filter

variable {A B M : Type} (P : Protocol A B M F2) (n : ℕ)

/-- The parties run `n` copies of `P` in parallel, and take the string of the `n` key bits as their key. -/
abbrev inParallel : Protocol (Fin n → A) (Fin n → B) (Fin n → M) (Str n) := P.copies fun bits => bits

/-- The keys differ only if they do in one of the copies. -/
theorem error_inParallel : (inParallel P n).error ≤ n * P.error := by
  let fails : (Fin P.messages → M) × F2 × F2 → Prop := fun (_, a, b) => a ≠ b
  rw [Protocol.error_eq_outcome, Protocol.outcome_copies, Law.pr_map]
  calc _ ≤ (P.outcome.iid (Fin n)).pr fun copies => ∃ i, fails (copies i) := Law.pr_mono _ fun _ => Function.ne_iff.1
    _ ≤ Fintype.card (Fin n) * P.error :=
      Law.pr_exists_le_card_mul_const _ fun i => (Law.pr_pi_apply (fun _ => P.outcome) i fails).le
    _ = n * P.error := by rw [Fintype.card_fin]

/-- Replace the key bits by uniform ones, one copy after another. -/
theorem secure_inParallel [Bits M] {S : ℕ} {ε : ℝ} (h : P.Secure S ε) : (inParallel P n).Secure S (n * ε) := by
  -- A session consists of `n` independent sessions of `P`, with the bits in another order.
  let gather (r : Fin n → (Fin P.messages → M) × F2) : (Fin P.messages → Fin n → M) × Str n :=
    (fun j i => (r i).1 j, fun i => (r i).2)
  have free : IsProj gather := by fun_prop
  have session : (inParallel P n).session = (P.session.iid (Fin n)).map gather := by
    simp only [Protocol.session_eq_outcome, Protocol.outcome_copies, Law.iid, Law.pi_map]
    rfl
  have hybrid := (Indist.iid h (Fin n)).map_proj free
  simp only [Law.iid, Fintype.card_fin] at hybrid
  rw [Law.pi_prod, Law.pi_map, ← unif_pi] at hybrid
  rw [Protocol.Secure, session]
  exact hybrid

/-- A key of λ bits needs no more messages than one bit. -/
theorem longer_keys : LongerKeys := by
  rintro χ ⟨a, b, m, P, efficient, few, good⟩
  refine ⟨a, b, m, fun n => inParallel (P n) n,
    efficient.copies (r := fun n => n) PTime.self (polyTime_iff_ptime.2 (PTime.var (e := enc))), few, fun C => ?_⟩
  -- Security against the exponent C + 1 pays for the factor `n`.
  filter_upwards [good (C + 1), eventually_gt_atTop 0] with n ⟨correct, secure⟩ positive
  have total : (n : ℝ) * (1 / (n ^ (C + 1) : ℕ)) = 1 / (n ^ C : ℕ) := by push_cast; field
  exact ⟨by grw [error_inParallel, correct, total],
    (secure_inParallel _ n secure).mono (Nat.pow_le_pow_right positive C.le_succ) total.le⟩

end PlantedClique
