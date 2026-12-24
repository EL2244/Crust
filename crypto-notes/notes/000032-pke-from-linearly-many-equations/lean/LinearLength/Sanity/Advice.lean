import LinearLength.Definitions
import Shared.Cryptography.Basic

/-! # The conclusion of Remark 4.4 has content -/

noncomputable section

namespace LinearLength
open Complexity Cryptography

variable {PK SK C : Type} {E : Encryption PK SK F2 C}

/-- With unbounded time, the best secret key for each public key tells the two encryptions apart. -/
theorem le_statDist_view {δ : ℝ} (correct : E.Correct δ) :
    1 - 2 * δ ≤ statDist (E.view fun _ => 1) (E.view fun _ => 0) := by
  let one (sk : SK) (c : C) : Prop := E.dec sk c = some 1
  let gap (pk : PK) (sk : SK) : ℝ := (E.enc pk 1).pr (one sk) - (E.enc pk 0).pr (one sk)
  have right_key (keys : PK × SK) : 1 - E.error keys 1 - E.error keys 0 ≤ gap keys.1 keys.2 := by
    have zero : (E.enc keys.1 0).pr (one keys.2) ≤ E.error keys 0 :=
      Law.pr_mono _ fun c wrong right => absurd (wrong.symm.trans right) (by decide)
    have : E.error keys 1 = 1 - (E.enc keys.1 1).pr (one keys.2) := Law.pr_not ..
    simp only [gap]
    linarith
  choose best _ isBest using fun pk => E.gen.support.exists_max_image (fun keys => gap pk keys.2) E.gen.support_nonempty
  have average := (E.gen.ex_mono right_key).trans (E.gen.ex_mono_support fun keys drawn => isBest keys.1 keys drawn)
  have far := le_of_abs_le (close_statDist (E.view fun _ => 1) (E.view fun _ => 0) fun seen => one (best seen.1).2 seen.2)
  simp only [Encryption.view, Law.pr_bind, Law.pr_map, ← Law.ex_sub] at far
  rw [Law.ex_sub, Law.ex_sub, Law.ex_const] at average
  exact le_trans (by linarith [correct 0, correct 1]) (average.trans far)

/-- What an eavesdropper sees is computed by a circuit from the coins of the two parties. -/
theorem exists_circuit_for_view [Bits PK] [Bits SK] [Bits C] {T : ℕ} (size : E.HasSize T) :
    ∃ r ≤ T, ∃ r' ≤ T, ∃ G : F2 → Str r × Str r' → PK × C,
      ∀ m, HasCirc (G m) (2 * T) ∧ law (G m) = E.view fun _ => m := by
  obtain ⟨r, few, keys, gen, drawn⟩ := size.gen
  obtain ⟨r', few', encrypt, enc, sent⟩ := size.enc
  refine ⟨r, few, r', few', fun m coins => ((keys ((), coins.1)).1, encrypt (((keys ((), coins.1)).1, m), coins.2)),
    fun m => ⟨?_, ?_⟩⟩
  · have first : HasCirc (fun coins : Str r × Str r' => ((keys ((), coins.1)).1, coins.2)) (T + 0) :=
      (IsProj.id.fst.comp_circ (gen.comp_proj ((IsProj.const ()).prodMk IsProj.id.fst))).prodMk IsProj.id.snd.hasCirc
    have second : HasCirc (fun p : PK × Str r' => (p.1, encrypt ((p.1, m), p.2))) (0 + T) :=
      IsProj.id.fst.hasCirc.prodMk (enc.comp_proj ((IsProj.id.fst.prodMk (IsProj.const m)).prodMk IsProj.id.snd))
    exact (second.comp first).mono (by omega)
  · rw [Encryption.view, show E.gen = _ from drawn (), law_bind, law_prod]
    exact congrArg _ (funext fun coins => by rw [show E.enc _ m = _ from sent (_, m)]; rfl)

/-- **A non-uniform scheme needs a hard problem.** It gives two distributions that circuits of polynomial size can
sample but not tell apart, although they are almost disjoint. -/
theorem NonUniformEncryptionExists.far_but_indistinguishable (h : NonUniformEncryptionExists) :
    ∃ (r r' p c : ℕ → ℕ) (G : ∀ k, F2 → Str (r k) × Str (r' k) → Str (p k) × Str (c k)) (d : ℕ),
      (∀ k m, r k + r' k + p k + c k ≤ 4 * (k + 2) ^ d ∧ HasCirc (G k m) (2 * (k + 2) ^ d)) ∧
      Polynomially fun k S ε => law (G k 1) ≈[S, ε] law (G k 0) ∧ 1 - 2 * ε ≤ statDist (law (G k 1)) (law (G k 0)) := by
  obtain ⟨p, s, c, E, ⟨d, size⟩, secure⟩ := h
  choose r few r' few' G circuit using fun k => exists_circuit_for_view (size k)
  refine ⟨r, r', p, c, G, d, fun k m => ⟨?_, (circuit k m).1⟩, fun n => (secure n).mono fun k ⟨correct, hides⟩ => ?_⟩
  · have short : p k ≤ (k + 2) ^ d ∧ s k ≤ (k + 2) ^ d ∧ c k ≤ (k + 2) ^ d := by simpa using (size k).short
    linarith [few k, few' k, short.1, short.2.2]
  · simp only [(circuit k _).2]
    exact ⟨hides 1 0, le_statDist_view correct⟩

end LinearLength
