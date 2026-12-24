import PerfectCorrectness.KeyAgreement.Runs

/-!
# From one bit to keys of any length

Independent copies of a perfectly correct protocol are perfectly correct (Remark 7.5(c)). The rest is bookkeeping: small
security parameters are rounded up, and secrets and messages are written as bit strings.
-/

noncomputable section
namespace PerfectCorrectness.KeyAgreement
open Complexity Cryptography Filter Shared

variable {A B M : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Bits (M n)] [∀ n, Coded (M n)]
  [∀ n, Coded (Idx (M n))] {k μ : ℕ → ℕ}

/-- Writing a protocol on bit strings changes nothing but the layout of its messages. The new secrets are the coins
from which the old ones are drawn. -/
theorem exists_on_strings {P : ∀ n, Protocol (A n) (B n) (M n) (Str (k n))} (h : Protocol.IsEfficient P)
    (hk : PTime enc k) (hM : PSpace enc M) :
    ∃ (a b m : ℕ → ℕ) (Q : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) (Str (k n))), Protocol.IsEfficient Q ∧ ∀ n,
      (Q n).messages = (P n).messages ∧ (Q n).error = (P n).error ∧ ∀ S ε, (P n).Secure S ε → (Q n).Secure S ε := by
  obtain ⟨W⟩ := exists_writing hM
  obtain ⟨a, f, ha, hf, secretA⟩ := samplable_iff.1 h.secretA
  obtain ⟨b, g, hb, hg, secretB⟩ := samplable_iff.1 h.secretB
  have hW := W.ptime_write
  have hm := W.ptime_length
  have read (r : ℕ → ℕ) : Readable fun n (p : Str (r n) × List (M n)) => (p.1, p.2.map (W.write n)) :=
    (Readable.id (X := fun n => Str (r n))).prod W.readable.list
  obtain ⟨sA, hsA, sayA⟩ := (read a).extend hm (f := fun n p => W.write n ((P n).sayA (f n p.1) p.2))
    (by efficient [h.sayA.call₂])
  obtain ⟨sB, hsB, sayB⟩ := (read b).extend hm (f := fun n p => W.write n ((P n).sayB (g n p.1) p.2))
    (by efficient [h.sayB.call₂])
  obtain ⟨kA, hkA, keyA⟩ := (read a).extend hk (f := fun n p => (P n).keyA (f n p.1) p.2) (by efficient [h.keyA.call₂])
  obtain ⟨kB, hkB, keyB⟩ := (read b).extend hk (f := fun n p => (P n).keyB (g n p.1) p.2) (by efficient [h.keyB.call₂])
  let Q (n : ℕ) : Protocol (Str (a n)) (Str (b n)) (Str (W.length n)) (Str (k n)) :=
    ⟨unif _, unif _, (P n).messages, fun x t => sA n (x, t), fun y t => sB n (y, t), fun x t => kA n (x, t),
      fun y t => kB n (y, t)⟩
  have next (n x y t) : W.write n ((P n).next (f n x) (g n y) t) = (Q n).next x y (t.map (W.write n)) := by
    simp only [Protocol.next, List.length_map]
    split_ifs
    exacts [(sayA n (x, t)).symm, (sayB n (y, t)).symm]
  have outcome (n) : (Q n).outcome = (P n).outcome.map fun r => (fun i => W.write n (r.1 i), r.2) := by
    have keyA (x t) : (Q n).keyA x (List.map (W.write n) t) = _ := keyA n (x, t)
    have keyB (y t) : (Q n).keyB y (List.map (W.write n) t) = _ := keyB n (y, t)
    unfold Protocol.outcome Protocol.view Protocol.transcript
    simp only [← fun x y => history_map (next n x y), ← next, keyA, keyB, secretA n, secretB n]
    rfl
  refine ⟨_, _, _, Q, ⟨by simp only [Q]; efficient, by simp only [Q]; efficient, h.messages,
    Protocol.short_iff_bounded.2 (by ptime), hsA, hsB, hkA, hkB⟩, fun n => ⟨rfl, ?_, fun S ε secure => ?_⟩⟩
  · rw [Protocol.error_eq_outcome, outcome]
    rfl
  · rw [Protocol.Secure, PseudorandomGiven, Protocol.session_eq_outcome, outcome]
    have := W.isProj n
    exact Indist.map_proj secure (f := fun r => (fun i => W.write n (r.1 i), r.2)) (by fun_prop)

/-- It is enough to agree on one bit, at all large security parameters, with messages of any type that is made of bits. -/
theorem perfect_of_one_bit {P : ∀ n, Protocol (A n) (B n) (M n) F2} (efficient : Protocol.IsEfficient P)
    (hM : PSpace enc M) (few : ∀ᶠ n in atTop, (P n).messages ≤ μ n) (correct : ∀ᶠ n in atTop, (P n).error ≤ 0)
    (hidden : Polynomially fun n => KeyHidden (P n)) : PerfectKeyAgreementIn μ := by
  intro k hk
  obtain ⟨n₀, correct⟩ := eventually_atTop.1 correct
  have never (n : ℕ) : (parallel (P (max n n₀)) (Fin (k n))).error = 0 :=
    le_antisymm (error_parallel.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (correct _ (le_max_right ..))))
      ((Law.pr_nonneg ..).trans (error_eq_runs _).ge)
  have hidden := keyHidden_parallel (L := Polynomially) (P := fun n => P (max n n₀))
    (Level.comp (k := fun n => max n n₀) (c := 1) hidden (by monotonic) (.of_forall (by simp))) hk.ptime
  obtain ⟨a, b, m, Q, efficient, same⟩ := exists_on_strings
    (isEfficient_parallel (isEfficient_comp efficient (κ := fun n => max n n₀) (by ptime)) hk.ptime) hk.ptime
    (by have := hM.pull (e' := enc) (fun n : ℕ => max n n₀) (show PTime enc fun n => max n n₀ by ptime)
        have := hk.ptime
        ptime)
  refine ⟨a, b, m, Q, efficient, ?_, fun n => (same n).2.1.trans (never n),
    hidden.imp (.of_forall fun n S ε h => (same n).2.2 S ε ((secure_of_keyHidden h).mono le_rfl (by rw [never, zero_add])))⟩
  filter_upwards [few, eventually_ge_atTop n₀] with n few large
  rw [(same n).1]
  change (P (max n n₀)).messages ≤ μ n
  rwa [max_eq_left large]

end PerfectCorrectness.KeyAgreement
