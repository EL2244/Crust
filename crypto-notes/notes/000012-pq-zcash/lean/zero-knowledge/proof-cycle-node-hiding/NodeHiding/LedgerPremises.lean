import NodeHiding.ByteGameTerms
import Ledger.FixedHashStatements
/-! The ledger's premises, read for reductions that draw ℬ's coins themselves. -/
open Classical
noncomputable section
namespace NodeHiding
open Reproofs PrunedLedger KeyedHops Hide
variable {U : ℕ} (P : Params) (S : Scheme ℕ) (N : ℕ) (H : Hash ℕ)
/-- the counts of gameOne; keys outside used are never called or tested -/
def Counted (A : PrunedLedger.Adv U) (b : Bool) (Q Z : ℕ) (used : Nm Z → Bool) : Prop :=
  (gameOne H (play' P S A) .init [] []).Cap Z [] ∧ (∀ K, (gameG P S H Z A).Count K Q Z (2 * Q * Z)) ∧
  ∀ K T, K :: T <:+ keyList Z → ¬ used K → (((gameG P S H Z A).pg b).q H keyPos T K).NoUse
variable {Q : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob : Type} [Finite Td] [Nonempty Td] [Finite St] [Finite D₁] [Nonempty D₁]
  [Finite D₂] [Nonempty D₂] (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (cap : ℕ)
/-- e bounds the (signed) PRF advantage, e' the success, of each reduction, in the mean over td, base and tape -/
def World.LedgerU (Q' Z : ℕ) (e e' : ℝ) : Prop := 0 ≤ e ∧ ∀ s b,
  let A := fun td i F => (w.B cap td i F).side P s
  ∃ used, (keyList Z).countP used ≤ Z ∧ (∀ td i F, (w.base td).w (some i) ≠ 0 →
    (w.B cap td i F).Keeps Past.Admitted s ⟨[], [], [], false⟩ ∧ Counted P S H (A td i F) b Q' Z used) ∧
  (∀ K T, K :: T <:+ keyList Z → used K →
    w.mean cap (fun td i F => redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z (A td i F)).pg b)) ≤ e) ∧
  ∀ j < Z, w.mean cap (fun td i F => avg N fun y => (gameG P S H Z (A td i F)).find H N y (some j)) ≤ e'
end NodeHiding
