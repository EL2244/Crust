import AnyHardCode.Calculus.Hiding
import AnyHardCode.Exponential.Cycle.Stages

/-! # When the first line hides, and when the last can be read -/

noncomputable section
namespace AnyHardCode.Setting
open Complexity Equiv Equiv.Perm Finset

/-- A claim hides if its two letters look alike. Any mask that fits it may be used for the second letter. -/
theorem Fits.hides {c : ℕ} {S : Setting c} {g D φ} {a : S.G} {T : Word → ℝ} {γ : ℝ} (fits : S.Fits g D φ a)
    (nonneg : 0 ≤ γ) (blind : Blind T γ (masked (S.coset g D φ).group S.x) (masked (S.coset g D φ).group (a • S.x))) :
    (S.claim g D φ).Hides T (2 * γ) := by
  rw [← masked_smul (Coset.div_mem (Coset.rep_mem _) fits.mem) (a • S.x), mul_smul, inv_smul_smul] at blind
  exact fits.line_eq ▸ (hides_literal (F := F2) nonneg blind).mono (by simp)

/-- The first line hides if its literals do, at the anchors and at one option of each cell. -/
theorem hides_stage {c : ℕ} (S : Setting c) {T : Word → ℝ} {ε : ℝ} {N : ℕ} (nonneg : 0 ≤ ε)
    (few : 13 ≤ N ∧ Fintype.card (Cell S.h S.logH) ≤ N ∧ Fintype.card S.W ≤ N ∧ Fintype.card S.P ≤ N)
    (anchors : ∀ a, (∀ β, a ≠ Anchor.parity β) → ∀ s, ∀ B ⊆ {s}, (S.good (S.anchor a) B).Hides T ε)
    (cells : ∀ C, ∃ o : S.Opt C, (S.good o.1 ∅).Hides T ε) : (S.stage ∅).Hides T (2 * (2 * (N * (N * ε)))) := by
  obtain ⟨s⟩ := Fintype.card_pos_iff.1 S.some_points
  have grow : ε ≤ N * ε := le_mul_of_one_le_left nonneg (Nat.one_le_cast.2 (by omega))
  have both {A B : Line F2} {δ : ℝ} (nonneg : 0 ≤ δ) (hA : A.Hides T δ) (hB : B.Hides T δ) : (A ⋏ B).Hides T (2 * δ) :=
    hides_all nonneg (by simp) fun | true => hA | false => hB
  refine both (by positivity) (both (by positivity) ?_ ?_)
    (.mono (ε := N * (N * ε)) ?_ (le_mul_of_one_le_left (by positivity) one_le_two))
  · exact hides_all (by positivity) (Nat.cast_le.2 ((Fintype.card_subtype_le _).trans few.1)) fun a =>
      (anchors a.1 a.2 s ∅ (by simp)).mono grow
  · exact hides_all (by positivity) (Nat.cast_le.2 few.2.1) fun C => (cells C).elim
      (hides_any nonneg (Nat.cast_le.2 ((Fintype.card_subtype_le _).trans few.2.2.1)))
  · exact hides_all (by positivity) (Nat.cast_le.2 few.2.2.2) fun s => (anchors .pivot (by simp) s _ (by simp)).mono grow

/-- The 3-cycle that makes a name good. -/
abbrev goodCycle {c : ℕ} (S : Setting c) (w : S.W) : Perm S.W :=
  threeCycle w (S.anchor (.parity true)) (S.anchor (.parity false))

/-- The test tells the masks of the last line's coset from those of the identity's. -/
structure Refutes {c : ℕ} (S : Setting c) (test : S.X → Prop) : Prop where
  accepts : ∀ a, S.Fits 1 univ univ.diag a → test (a • S.x)
  rejects : ∀ a, S.Fits (S.goodCycle (S.anchor .pivot)) univ univ.diag a → ¬test (a • S.x)

/-- With such a test, anybody can read the last line. -/
@[efficient] def readCycle {c : ℕ} (S : Setting c) (test : S.X → Prop) (refutes : S.Refutes test) :
    S.good (S.anchor .pivot) univ ⊢ .clear F2 :=
  let last := S.coset (S.goodCycle (S.anchor .pivot)) univ univ.diag
  S.fromClaim _ _ _ fun possible => readLiteral F2 last.group S.x (last.rep • S.x) test
    (fun a ha => refutes.accepts a (fits_one ha))
    fun a ha => mul_smul a _ S.x ▸ refutes.rejects _ (possible.mem.1 (Coset.mul_mem ha last.rep_mem))

end AnyHardCode.Setting
