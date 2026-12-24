import Mathlib
import Foundations.Prob.Indist
import Shared.Cryptography.Definitions.Attackers
import Shared.Probability.Basic

/-! # Laws and circuits in the two libraries

Statements use the laws and circuits of Shared, and the proofs that stand on *Three XORs* use those of Foundations, in the namespace
`Pke`. The two agree. -/

noncomputable section

/-! ## Laws -/

namespace Law
variable {α β Ω : Type} (μ : Law α)

/-- The same law, in Foundations. -/
def toPke : Pke.Law α where
  ex := ⟨⟨μ.ex, μ.ex_add⟩, μ.ex_const_mul⟩
  ex_nonneg := μ.ex_nonneg
  ex_one := μ.ex_one

@[simp] theorem toPke_ex (φ : α → ℝ) : μ.toPke.ex φ = μ.ex φ := rfl
@[simp] theorem toPke_pr (E : α → Prop) : μ.toPke.pr E = μ.pr E := rfl
@[simp] theorem toPke_pure (a : α) : (Law.pure a).toPke = .pure a := rfl
@[simp] theorem toPke_bind (f : α → Law β) : (μ.bind f).toPke = μ.toPke.bind fun a => (f a).toPke := rfl
@[simp] theorem toPke_map (f : α → β) : (μ.map f).toPke = μ.toPke.map f := rfl
@[simp] theorem toPke_prod (ν : Law β) : (μ.prod ν).toPke = μ.toPke.prod ν.toPke := rfl

theorem toPke_injective : Function.Injective (toPke (α := α)) := fun _ _ same => ext' fun φ => congrArg (·.ex φ) same

variable [Finite Ω] [Nonempty Ω]

@[simp] theorem toPke_unif : (unif Ω).toPke = Pke.unif Ω := Pke.Law.ext' fun φ => by
  have := Fintype.ofFinite Ω
  rw [toPke_ex, ex_unif, Pke.ex_unif, Finset.expect_eq_sum_div_card, Finset.card_univ]

@[simp] theorem toPke_law (X : Ω → α) : (law X).toPke = Pke.law X := congrArg (·.map X) toPke_unif

theorem toPke_pi_law {ι : Type} [Finite ι] (X : ι → Ω → α) :
    (pi fun i => law (X i)).toPke = Pke.law fun (ω : ι → Ω) i => X i (ω i) := by
  rw [← law_pi_eq_pi, toPke_law]

end Law

namespace BlockCiphers.Standard
open Complexity

theorem ex_unif_eq {Ω : Type} [Finite Ω] [Nonempty Ω] (φ : Ω → ℝ) : (Pke.unif Ω).ex φ = (unif Ω).ex φ := by
  rw [← Law.toPke_unif, Law.toPke_ex]

theorem pr_unif_eq_pr {Ω : Type} [Finite Ω] [Nonempty Ω] (E : Ω → Prop) : (Pke.unif Ω).pr E = (unif Ω).pr E := ex_unif_eq _

/-! ## Circuits -/

/-- The two libraries show a circuit the same bits of an element of α. -/
class SameBits (α : Type) [Bits α] [Pke.Bits α] : Prop where
  of_range ::
  range_eq : Set.range (Pke.bit (α := α)) = Set.range (bit (α := α))

variable {α β : Type} [Bits α] [Pke.Bits α] [SameBits α] [Bits β] [Pke.Bits β] [SameBits β]

instance : SameBits F2 := ⟨rfl⟩

instance : SameBits Unit := ⟨(Set.range_eq_empty (ι := Empty) _).trans (Set.range_eq_empty (ι := Empty) _).symm⟩

/-- The bits of `e x`, as functions of x, are the same on both sides. -/
theorem SameBits.range_comp {γ : Type} (e : γ → α) :
    (Set.range fun i x => Pke.bit i (e x)) = Set.range fun i x => bit i (e x) := by
  simpa only [← Set.range_comp'] using congrArg ((fun w x => w (e x)) '' ·) (SameBits.range_eq (α := α))

instance : SameBits (α × β) :=
  ⟨(Set.Sum.elim_range _ _).trans <|
    (congrArg₂ (· ∪ ·) (SameBits.range_comp Prod.fst) (SameBits.range_comp Prod.snd)).trans (Set.Sum.elim_range _ _).symm⟩

instance {ι : Type} [Finite ι] {α : ι → Type} [∀ i, Bits (α i)] [∀ i, Pke.Bits (α i)] [∀ i, SameBits (α i)] :
    SameBits (∀ i, α i) :=
  ⟨(Set.range_sigma_eq_iUnion_range _).trans <| Eq.trans
    (Set.iUnion_congr fun i => SameBits.range_comp fun x : ∀ i, α i => x i)
    (Set.range_sigma_eq_iUnion_range (bit (α := ∀ i, α i))).symm⟩

instance {m n : Type} [Finite m] [Finite n] : SameBits (Matrix m n α) := ⟨SameBits.range_eq (α := m → n → α)⟩

theorem circuit_iff {X : Type} {A S : Set (X → F2)} {n : ℕ} : Pke.Circuit A n S ↔ AddGates A n S := by
  constructor <;> intro h <;> induction h with
  | start => exact .start
  | gate op _ left right ih => exact ih.gate op left right

theorem hasCirc_iff {f : α → β} {s : ℕ} : Pke.HasCirc f s ↔ HasCirc f s := by
  have same_inputs : Pke.inputs α = inputs α := congrArg (· ∪ _) SameBits.range_eq
  have same_outputs (S : Set (α → F2)) : (∀ j, (fun x => Pke.bit j (f x)) ∈ S) ↔ ∀ j, (fun x => bit j (f x)) ∈ S := by
    rw [← Set.range_subset_iff, ← Set.range_subset_iff, SameBits.range_comp]
  simp only [Pke.HasCirc, HasCirc, same_inputs, same_outputs, circuit_iff]

theorem indist_iff {S : ℕ} {ε : ℝ} {μ ν : Law α} : Pke.Indist S ε μ.toPke ν.toPke ↔ Cryptography.Indist S ε μ ν := by
  simp only [Pke.Indist, Cryptography.Indist, hasCirc_iff, Law.toPke_pr]

end BlockCiphers.Standard
