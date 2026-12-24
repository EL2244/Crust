import PerfectCorrectness.OneMoreMessage
import PerfectCorrectness.Oracle.KeyAgreement
import PerfectCorrectness.Sanity.KeyAgreement
import Shared.Complexity.PolyTime.Bits.Renaming

/-!
# What perfectly correct key agreement is worth (after Proposition 8.7)

Lombardi and Schaeffer's commitment is the transcript, together with the bit masked by the key.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

/-- Perfectly correct key agreement gives a non-interactive commitment. -/
theorem PerfectKeyAgreementIn.commitmentExists {μ : ℕ → ℕ} (h : PerfectKeyAgreementIn μ) : CommitmentExists := by
  obtain ⟨_, _, m, P, efficient, -, perfect, secure⟩ := h (fun _ => 1) (by efficient)
  obtain ⟨a, f, ha, hf, secretA⟩ := samplable_iff.1 efficient.secretA
  obtain ⟨b, g, hb, hg, secretB⟩ := samplable_iff.1 efficient.secretB
  have hm := efficient.ptime_messageLength
  have messages := efficient.messages.ptime
  have space : PSpace enc fun n => (Fin (P n).messages → Str (m n)) × Str 1 := by ptime
  obtain ⟨c, φ, hc, hφ, write, -⟩ := space.exists_rename
  let commit (n : ℕ) (x : F2) (k : Str (a n + b n)) : Str (c n) :=
    φ n ((P n).view (f n (left k)) (g n (right k)),
      (P n).keyA (f n (left k)) (List.ofFn ((P n).view (f n (left k)) (g n (right k)))) + fun _ => x)
  have masked (n x) : law (commit n x) = ((P n).session.map fun v => (v.1, v.2 + fun _ => x)).map (φ n) := by
    have halves : (law fun k : Str (a n + b n) => (left k, right k)) = unif _ :=
      law_bijective (Fin.appendEquiv _ _).symm.bijective
    refine (law_comp halves fun k => φ n ((P n).view (f n k.1) (g n k.2),
      (P n).keyA (f n k.1) (List.ofFn ((P n).view (f n k.1) (g n k.2))) + fun _ => x)).trans ?_
    simp only [law_prod, Protocol.session, secretA n, secretB n, Protocol.ofFn_view]
    rfl
  refine ⟨_, c, commit, by efficient, ?_, fun n k k' same => ?_, secure.of_reduces ?_⟩
  · simp only [commit, Pi.add_def]
    efficient [efficient.keyA.call₂, (efficient.efficient_view hm).call₂]
  · obtain ⟨views, keys⟩ := Prod.mk.inj ((φ n).injective same)
    have possible {r s : ℕ} {ν : Law (Str s)} {f : Str r → Str s} (h : ν = law f) (k) : f k ∈ ν.support :=
      h ▸ mem_support_law.2 ⟨k, rfl⟩
    simp only [Protocol.ofFn_view] at keys
    rw [Separation.key_eq_of_view_eq (perfect n) (possible (secretA n) _) (possible (secretA n) _)
      (possible (secretB n) _) views] at keys
    simpa using congrFun keys 0
  · refine .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) (.of_forall fun n S ε _ hidden => ?_)
    simp only [masked]
    exact (((PseudorandomGiven.one_time_pad hidden _).trans (PseudorandomGiven.one_time_pad hidden _).symm).map_proj
      (hφ n).proj).mono (by omega) (by push_cast; linarith)

/-- Perfectly correct key agreement exists exactly if both faulty key agreement and commitments exist. -/
theorem perfectKeyAgreement_iff :
    (∃ μ, PerfectKeyAgreementIn μ) ↔ (∃ μ, FaultyKeyAgreementIn μ Polynomially) ∧ CommitmentExists :=
  ⟨fun ⟨_, h⟩ => ⟨h.keyAgreementExists.imp fun _ => faultyKeyAgreementIn_of_keyAgreementIn, h.commitmentExists⟩,
    fun ⟨⟨μ, faulty⟩, commitment⟩ => ⟨_, one_more_message_suffices μ commitment faulty⟩⟩

end PerfectCorrectness
