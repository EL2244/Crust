import AnyHardCode.Exponential.Cycle.Sizes
import AnyHardCode.Exponential.Layouts.Ends
import AnyHardCode.Exponential.Setup

/-! # The refutation that the parties run

Given Alice's layouts, the first line says that the first line of some active layout holds. Its refutation runs their
derivations side by side. The costs are given in terms of `h = 2^logH`, which is about `√n`. -/

noncomputable section
namespace AnyHardCode
open Complexity Derivation

namespace Exponential
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Coded F]

/-- The number of alphabets that a hybrid argument for the first line of one layout goes through. -/
def Input.alphabets (a : Input F) : ℕ := 8 * Layout.fanIn F a.n (cells a.logH) ^ 2

/-- The line `A` hides as well as the layout `L` does, up to a factor `loss` in the gap. -/
def HidesWith {a : Input F} (L : Layout F a.n (cells a.logH)) (A : Line F2) (loss : ℕ) : Prop :=
  ∀ S γ T, L.Hides a.code S γ → 0 ≤ γ → (∀ μ ν : Law (Code F a.n), Alike S γ μ ν → Blind T γ μ ν) → A.Hides T (loss * γ)

/-- The layouts that the parties use. -/
abbrev Input.Uses (ℓ : ℕ) (a : Input F) (L : Layout F a.n (cells a.logH)) : Prop :=
  L.Active ℓ (rarity a.logH ^ (ℓ + 3)) a.code

/-- **The refutation for one active layout** has length `Õ(h^4)` and sends `Õ(h^13)` bits. -/
theorem exists_refutation_of_active {α : Type} {e : α → Tree} {ℓ : ℕ} (a : α → Input F)
    (L : ∀ p, Layout F (a p).n (cells (a p).logH)) (active : ∀ p, (a p).Uses ℓ (L p)) (ha : PTime e a) (hL : PTime e L) :
    ∃ (A : α → Line F2) (d : ∀ p, A p ⊢ .clear F2), Derivation.Efficient e d ∧
      Line.Small (fun p => (a p).logH) A (fun p => 13 * (a p).logH) ∧
      Costs (fun p => (a p).logH) d (fun p => 4 * (a p).logH) (fun p => 13 * (a p).logH) ∧
      ∀ p, HidesWith (L p) (A p) (a p).alphabets := by
  obtain ⟨c, R, same, root, number, holes⟩ := exists_frames F (ℓ + 3)
  have length : PTime e fun p => (a p).n := by by_parts
  have setting : Setting.Efficient e fun p => (L p).setting (active p).1 (R (a p).n) (a p).code :=
    Layout.efficient_setting _ length hL (by by_parts) (root.pull _ length) (by simp only [same]; by_parts)
      (number.pull (fun p => (a p).n) length) (holes.pull (fun p => (a p).n) length)
  have test : PDec (ext e fun p => Code F (a p).n) fun q => Resembles ℓ (L q.1).free (a q.1).code q.2 := by by_parts
  obtain ⟨d, fast, small, costs⟩ := Setting.exists_refutation (logH := fun p => (a p).logH) setting (fun _ => same _)
    (fun p => Resembles ℓ (L p).free (a p).code) test fun p => (active p).refutes _
  exact ⟨_, d, fast, small, costs,
    fun p _ γ T hides nonneg blind => (hides.stage nonneg blind).mono (by simp [Input.alphabets])⟩

/-- **The refutation for all the layouts.** Its first line hides if one of them is active and hides. -/
theorem exists_refutation (ℓ : ℕ) :
    ∃ (A : (Σ a : Input F, a.Choice ℓ) → Line F2) (d : ∀ p, A p ⊢ .clear F2),
      Derivation.Efficient (ext enc (Input.Choice ℓ)) d ∧ Line.Small (fun p => p.1.logH) A (fun p => p.1.logσ + 13 * p.1.logH) ∧
      Costs (fun p => p.1.logH) d (fun p => 4 * p.1.logH) (fun p => p.1.logσ + 13 * p.1.logH) ∧
      ∀ p i, p.1.Uses ℓ (p.2.get i) → HidesWith (p.2.get i) (A p) (p.1.layouts ℓ * p.1.alphabets) := by
  let Used (p : Σ a : Input F, a.Choice ℓ) := {i // p.1.Uses ℓ (p.2.get i)}
  let _ (p) : Fintype (Used p) := .ofFinite _
  have count : Count (fun p => p.1.logH) Used fun p => p.1.logσ := .subtype (.fin ((Input.few_layouts ℓ).use Sigma.fst))
  obtain ⟨A, d, fast, small, costs, hides⟩ := exists_refutation_of_active (e := ext (ext enc (Input.Choice ℓ)) Used)
    (fun q => q.1.1) (fun q => q.1.2.get q.2.1) (fun q => q.2.2) (by by_parts) (by by_parts)
  refine ⟨fun p => ⋁ i, A ⟨p, i⟩, fun p => byCases fun i => d ⟨p, i⟩, by by_parts, .gate count small,
    .byCases count costs (fun _ => by omega) fun p => by have := p.1.logσ_le; omega,
    fun p i used S γ T hidden nonneg blind => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact hides_any (by positivity)
    (Nat.cast_le.2 ((Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin _)))
    (⟨i, used⟩ : Used p) (hides ⟨p, i, used⟩ S γ T hidden nonneg blind)

/-- **If the code has a false symmetry, then such a first line almost surely hides,** since one of the layouts finds the
false symmetry. -/
theorem first_line_hides {ℓ : ℕ} {A : (Σ a : Input F, a.Choice ℓ) → Line F2}
    (short : Bounded (ext enc (Input.Choice ℓ)) fun p => (A p).Data)
    (hides : ∀ p i, p.1.Uses ℓ (p.2.get i) → HidesWith (p.2.get i) (A p) (p.1.layouts ℓ * p.1.alphabets)) :
    ∃ s : Input F → ℕ, PBound enc s ∧ ∀ (a : Input F) (d S : ℕ) (γ : ℝ),
      Layout.Parameters F a.n (cells a.logH) ℓ d (rarity a.logH) → 0 ≤ γ → γ < 1 → FalseSymmetry a.code ℓ d (S + s a) γ →
        ((a.setup ℓ).pr fun L =>
          ¬Alike S ((a.layouts ℓ * a.alphabets : ℕ) * γ) ((A ⟨a, L⟩).write 1) ((A ⟨a, L⟩).write 0)) ≤ 1 / 2 ^ (3 * a.σ) := by
  obtain ⟨s₁, hs₁, alike⟩ :=
    exists_alike_of_hides (X := fun p : Σ a : Input F, a.Choice ℓ => Code F p.1.n) (by by_parts) short
  obtain ⟨s₂, hs₂, le⟩ := hs₁.exists_forall_le (Input.bounded_choice ℓ)
  obtain ⟨s₃, hs₃, likely⟩ := Layout.active_and_hides F
  refine ⟨fun a => s₂ a + s₃ a.n, hs₂.add (hs₃.pull Input.n (show PTime enc fun a : Input F => a.n by by_parts)),
    fun a d S γ parameters nonneg less symmetry => ?_⟩
  have room : cells a.logH < a.n := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos _))).trans parameters.room
  have : NeZero a.n := ⟨by omega⟩
  refine le_trans (Law.pr_mono _ fun L bad i good => bad (alike ⟨a, L⟩ S γ _ fun T blind => ?_))
    (a.pr_no_good_layout ℓ room.le
      (likely _ _ ℓ d _ (S + s₂ a) γ _ parameters less (symmetry.mono (by lia) le_rfl)))
  exact hides ⟨a, L⟩ i good.1 _ γ T good.2 nonneg fun μ ν h =>
    blind μ ν (h.mono (Nat.add_le_add_left (le ⟨a, L⟩) S) le_rfl)

end Exponential

end AnyHardCode
