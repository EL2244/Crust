import Shared.Cryptography.Basic

/-!
# Classical and quantum attackers at once

Every reduction of the paper is a classical circuit that runs its attacker once. So all that matters about a test is the
probability `D x` that it accepts the input `x`, and that it stays small when a circuit is put in front of it. The proofs are
written for any such class of tests. Boolean circuits are one, and quantum circuits are another. An attacker with an oracle
becomes a test when a circuit answers its queries (`Cipher/Attackers`, `Trapdoor/Attackers`).
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography

/-- A class of tests, graded by size. -/
structure Tests where
  /-- Some test of size `S` accepts each `x` with probability `D x`. -/
  Has : ∀ {X : Type} [Bits X], (D : X → ℝ) → (S : ℕ) → Prop
  between : ∀ {X : Type} [Bits X] {D : X → ℝ} {S : ℕ}, Has D S → ∀ x, 0 ≤ D x ∧ D x ≤ 1
  mono : ∀ {X : Type} [Bits X] {D : X → ℝ} {S T : ℕ}, Has D S → S ≤ T → Has D T
  /-- The constants leave room for making the circuit reversible. -/
  comp : ∀ {X Y : Type} [Bits X] [Bits Y] {D : Y → ℝ} {f : X → Y} {S t : ℕ},
    Has D S → HasCirc f t → Has (fun x => D (f x)) (S + 9 * t + 4 * len Y)

namespace Tests
variable (C : Tests) {X Y Q R Ω : Type} [Bits X] [Bits Y] [Bits R] {S T t : ℕ} {ε δ : ℝ} {μ ν ρ : Law X}

/-- No test of size `S` tells `μ` from `ν` with advantage above `ε`. -/
protected def Indist (S : ℕ) (ε : ℝ) (μ ν : Law X) : Prop := ∀ D, C.Has D S → |μ.ex D - ν.ex D| ≤ ε

/-- To the tests of size `S`, the output of `G` looks uniform. -/
def FooledBy {n : ℕ} (G : Str n → Str n × Str n) (S : ℕ) (ε : ℝ) : Prop := C.Indist S ε (law G) (unif _)

/-- Lazy sampling. If the answers of an oracle are independent samples of any law, then a test of size `S` can play the
oracle to the attacker `D` from a list of at most `t` samples. -/
def PlaysLazily [Finite Q] (D : (Q → R) → ℝ) (t S : ℕ) : Prop :=
  ∃ t' ≤ t, ∃ D' : (Fin t' → R) → ℝ, C.Has D' S ∧ ∀ μ : Law R, (μ.iid Q).ex D = (μ.iid (Fin t')).ex D'

variable {C}

namespace Indist

theorem of_close (h : Close ε μ ν) : C.Indist S ε μ ν := fun _ hD =>
  h.abs_ex_sub_le (fun x => (C.between hD x).1) fun x => (C.between hD x).2

theorem mono (h : C.Indist S ε μ ν) (hS : T ≤ S) (hε : ε ≤ δ) : C.Indist T δ μ ν :=
  fun D hD => (h D (C.mono hD hS)).trans hε

theorem symm (h : C.Indist S ε μ ν) : C.Indist S ε ν μ := fun D hD => (abs_sub_comm _ _).trans_le (h D hD)

theorem trans (h : C.Indist S ε μ ν) (h' : C.Indist S δ ν ρ) : C.Indist S (ε + δ) μ ρ :=
  fun D hD => (abs_sub_le _ _ _).trans (add_le_add (h D hD) (h' D hD))

end Indist

theorem FooledBy.mono {n : ℕ} {G : Str n → Str n × Str n} (h : C.FooledBy G S ε) (hS : T ≤ S) (hε : ε ≤ δ) :
    C.FooledBy G T δ := Indist.mono h hS hε

/-- Boolean circuits. -/
def classical : Tests where
  Has {X} _ D S := ∃ f : X → F2, HasCirc f S ∧ D = fun x => if f x = 1 then 1 else 0
  between := by rintro X _ _ S ⟨f, -, rfl⟩ x; dsimp only; split_ifs <;> norm_num
  mono := fun ⟨f, hf, eq⟩ le => ⟨f, hf.mono le, eq⟩
  comp := by rintro X Y _ _ _ g S t ⟨f, hf, rfl⟩ hg; exact ⟨_, (hf.comp hg).mono (by omega), rfl⟩

theorem classical_indist : classical.Indist S ε μ ν ↔ μ ≈[S, ε] ν := by
  simp only [Cryptography.Indist, Law.pr_eq]
  exact ⟨fun h f hf => h _ ⟨f, hf, rfl⟩, by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩

end Tests
end PermutablePRP
