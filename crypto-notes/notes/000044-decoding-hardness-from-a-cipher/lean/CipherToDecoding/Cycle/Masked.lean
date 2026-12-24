import CipherToDecoding.Cycle.Matrix
import CipherToDecoding.Reduction.Steps
import CipherToDecoding.Scale.SharedInput

/-!
# A cycle under the masks of the cipher

Steps 4 and 5 of Proposition 11.1. We draw independent masking keys, a text that depends on their vectors `σ`, and
uniform groups of ciphertexts. If the cycle often closes, its matrix often has a sparse solution. If the text says
nothing about the keys, the matrix looks uniform, because a key of least rank occurs only in its own blocks.
-/

noncomputable section
namespace CipherToDecoding.Masks
open Complexity Filter Fintype Matrix

variable {E : Secure} (M : Masks E) {Key F Text : ℕ → Type} (R : ℕ → Type) [∀ s, Fintype (Key s)] [∀ s, Fintype (F s)]
  [∀ s, Fintype (R s)] [∀ s, Bits (Text s)] (C : ∀ s, Cycle (Key s) (F s) (Text s))
  (Γ : ∀ s, (Fin (M.size s) → Block (E.cipher s).n) → F s → F2) (σ : ∀ s, (E.cipher s).Instance → F s → F2)
  (texts : ∀ s, Matrix (Key s) (F s) F2 → Law (Text s))

/-- There is a column for each mask and each monomial. -/
abbrev CycleColumn (s : ℕ) : Type := (Key s × (C s).Carried) × Monomial (E.cipher s).n (M.degree s)

/-- The matrix of the cycle under the masking keys `κ`, for a given text and given groups. -/
def keyedMatrix (s : ℕ) (κ : Key s → (E.cipher s).Instance) (text : Text s)
    (X : R s × (C s).Carried → Fin (M.size s) → Block (E.cipher s).n) : Matrix (R s) (M.CycleColumn C s) F2 :=
  (C s).matrix (Γ s) (M.unit s) (fun k => (E.cipher s).plainSum (M.degree s) (κ k)) (.of fun k => σ s (κ k)) text X

/-- The distribution of the matrix `H₀`. -/
def cycleMatrix (s : ℕ) : Law (Matrix (R s) (M.CycleColumn C s) F2) :=
  ((E.instances s).iid (Key s)).bind fun κ => (texts s (.of fun k => σ s (κ k))).bind fun text =>
    law (M.keyedMatrix R C Γ σ s κ text)

/-- **The matrix often has a sparse solution:** the cycle closes half of the time, and then the noisy equations that the
solution needs are all true half of the time. -/
theorem cycleMatrix_kernel {s w : ℕ} {ε : ℝ} (nonneg : 0 ≤ ε) (few_errors : w * (card (R s) * ε) ≤ 1 / 2)
    (rare : ∀ κ, ((unif _).pr fun X => (E.cipher s).plainSum (M.degree s) κ X ⬝ᵥ M.ψ s κ ≠ Γ s X ⬝ᵥ σ s κ) ≤ ε)
    (closes : ∀ κ : Key s → (E.cipher s).Instance,
      1 / 2 ≤ (texts s (.of fun k => σ s (κ k))).pr fun text => (C s).Closes (.of fun k => σ s (κ k)) text w) :
    1 / 4 ≤ (M.cycleMatrix R C Γ σ texts s).pr fun H =>
      ∃ e, hammingNorm e ≤ w * card (Monomial (E.cipher s).n (M.degree s)) ∧
        (e ⬝ᵥ fun i => (C s).one i.1 * M.unit s i.2) = 1 ∧ H *ᵥ e = 0 := by
  have quarter {A B : Type} {μ : Law A} {f : A → Law B} {P : A → Prop} {Q : B → Prop} (h : 1 / 2 ≤ μ.pr P)
      (h' : ∀ a, P a → 1 / 2 ≤ (f a).pr Q) : 1 / 4 ≤ (μ.bind f).pr Q := by
    have := μ.pr_le_ex (E := P) (φ := fun a => 2 * (f a).pr Q) (fun _ => mul_nonneg zero_le_two (Law.pr_nonneg _ _))
      fun a ha => by linarith [h' a ha]
    rw [Law.ex_const_mul, ← Law.pr_bind] at this
    linarith
  rw [cycleMatrix, Law.pr_bind]
  refine Law.const_le_ex _ fun κ => quarter (closes κ) fun text closed => ?_
  have kernel := (C s).le_pr_kernel (R := R s) (Γ s) (M.unit s) (fun k => (E.cipher s).plainSum (M.degree s) (κ k))
    (.of fun k => σ s (κ k)) text closed (fun k => M.unit_ψ s (κ k)) nonneg fun k => rare (κ k)
  rw [pr_law]
  exact le_trans (by linarith) kernel

variable [Few Key] [Few R] [Few fun s => (C s).Carried]

/-- The matrix is affine in the text, so the text can be replaced by one that is independent of the keys. -/
theorem cycleMatrix_replace_text [Short Text]
    (hides : ∀ Φ : ∀ s, Matrix (Key s) (F s) F2, (fun s => texts s (Φ s)) ≋ fun s => texts s 0) :
    M.cycleMatrix R C Γ σ texts ≋ M.cycleMatrix R C Γ σ fun s _ => texts s 0 := by
  refine .bind _ fun κ _ => (Alike.bind (fun _ => unif _)
    (f := fun s X => (texts s (.of fun k => σ s (κ s k))).map (M.keyedMatrix R C Γ σ s (κ s) · X))
    (g := fun s X => (texts s 0).map (M.keyedMatrix R C Γ σ s (κ s) · X))
    fun X _ => (hides _).map (.matrix fun r i => .affine fun s => ?_)).congr
    (fun _ => Law.bind_comm _ _ _) fun _ => Law.bind_comm _ _ _
  exact (IsAffine.const _).add <|
    .mul_const _ (.sum _ fun f => .mul_const _ ((IsAffine.apply f).comp ((C s).affine _ _)))

variable [Few F]

/-- For a fixed text, the keys are removed in the order of their ranks. -/
theorem keyedMatrix_alike (easy_Γ : Easy Γ) (text : ∀ s, Text s) :
    (fun s => ((E.instances s).iid (Key s)).bind fun κ => law (M.keyedMatrix R C Γ σ s κ (text s))) ≋
      fun _ => unif _ := by
  have blocks := Hidden.shared_triangular (J := Key) (M.hidden fun s => R s × (C s).Carried)
    (fun κ => .pi fun i => (M.easy κ).comp (Easy.id.apply i)) (fun s => (C s).rank)
    (fun s κ k X i m =>
      ((C s).cancel (.of fun k => σ s (κ k)) (text s) (k, i.2) ⬝ᵥ fun f => Γ s (X (i.1, f.2)) f.1) * M.unit s m)
    (fun κ k => .pi fun i => .pi fun m => .mul (.dotProduct (.const _) (.pi fun f =>
      (easy_Γ.comp (Easy.id.apply fun s => ((i s).1, (f s).2))).apply fun s => (f s).1)) (.const _))
    fun s k κ κ' same => funext fun X => funext fun i => by
      rw [(C s).later (.of fun k => σ s (κ k)) (.of fun k => σ s (κ' k)) (text s) (k, i.2)
        fun l hl => congrArg (σ s) (same l hl)]
  -- the blocks of all keys, side by side, are the matrix
  let regroup (s) : (Key s → R s × (C s).Carried → Monomial (E.cipher s).n (M.degree s) → F2) ≃
      Matrix (R s) (M.CycleColumn C s) F2 :=
    ⟨fun B => .of fun r i => B i.1.1 (r, i.1.2) i.2, fun H k i m => H i.1 ((k, i.2), m), fun _ => rfl, fun _ => rfl⟩
  have easy : Easy fun s => regroup s := .matrix fun r i =>
    ((Easy.id.apply fun s => (i s).1.1).apply fun s => (r s, (i s).1.2)).apply fun s => (i s).2
  exact (blocks.snd.map easy).congr (fun _ => rfl) fun s => (law_bijective (regroup s).bijective).symm

/-- **The matrix looks uniform.** -/
theorem cycleMatrix_alike [Short Text] (easy_Γ : Easy Γ)
    (hides : ∀ Φ : ∀ s, Matrix (Key s) (F s) F2, (fun s => texts s (Φ s)) ≋ fun s => texts s 0) :
    M.cycleMatrix R C Γ σ texts ≋ fun _ => unif _ :=
  (M.cycleMatrix_replace_text R C Γ σ texts hides).trans <| (Alike.bind (fun s => texts s 0) (g := fun _ _ => unif _)
    (f := fun s text => ((E.instances s).iid (Key s)).bind fun κ => law (M.keyedMatrix R C Γ σ s κ text))
    fun text _ => M.keyedMatrix_alike R C Γ σ easy_Γ text).congr
    (fun _ => Law.bind_comm _ _ _) fun _ => (Law.bind_const _ _).symm

end CipherToDecoding.Masks
