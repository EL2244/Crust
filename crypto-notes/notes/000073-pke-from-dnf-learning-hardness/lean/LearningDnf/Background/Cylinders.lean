import LearningDnf.Background.Basic

/-! # Sums of cylinder intersections

The argument y is a tuple of blocks. A cylinder intersection is a product with one factor for each block, in which each
factor ignores its own block. -/

noncomputable section
namespace LearningDnf
open Pke Finset

variable {B Y α : Type}

/-- h does not depend on block j. -/
abbrev Ignores (j : B) (h : (B → Y) → α) : Prop := DependsOn h {j}ᶜ

variable [Fintype B] {n n' : ℕ} {ψ ψ' : (B → Y) → F2}

/-- ψ is a sum of at most n cylinder intersections. -/
def IsCylinderSum (n : ℕ) (ψ : (B → Y) → F2) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (h : I → B → (B → Y) → F2),
    Fintype.card I ≤ n ∧ (∀ ν j, Ignores j (h ν j)) ∧ ∀ y, ψ y = ∑ ν, ∏ j, h ν j y

namespace IsCylinderSum

theorem zero : IsCylinderSum n fun _ : B → Y => 0 := ⟨Empty, inferInstance, nofun, by simp, nofun, fun _ => by simp⟩

theorem mono (h : IsCylinderSum n ψ) (le : n ≤ n') : IsCylinderSum n' ψ :=
  let ⟨I, _, g, few, h⟩ := h
  ⟨I, _, g, few.trans le, h⟩

theorem congr (h : IsCylinderSum n ψ) (e : ∀ y, ψ' y = ψ y) : IsCylinderSum n ψ' := (funext e : ψ' = ψ) ▸ h

/-- A function that ignores some block is a cylinder intersection. -/
theorem of_ignores {j : B} (h : Ignores j ψ) : IsCylinderSum 1 ψ := by
  classical
  refine ⟨Unit, inferInstance, fun _ i y => if i = j then ψ y else 1, by simp, fun _ i y y' e => ?_, fun y => by simp⟩
  by_cases hi : i = j
  · subst hi; simpa using h e
  · simp [hi]

theorem const [Nonempty B] (c : F2) : IsCylinderSum 1 fun _ : B → Y => c :=
  of_ignores (j := Classical.arbitrary B) fun _ _ _ => rfl

theorem add (h : IsCylinderSum n ψ) (h' : IsCylinderSum n' ψ') : IsCylinderSum (n + n') fun y => ψ y + ψ' y := by
  obtain ⟨I, _, g, few, blind, e⟩ := h
  obtain ⟨I', _, g', few', blind', e'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, Sum.elim g g', by simpa using Nat.add_le_add few few', Sum.rec blind blind',
    fun y => by simp [Fintype.sum_sum_type, e, e']⟩

theorem mul (h : IsCylinderSum n ψ) (h' : IsCylinderSum n' ψ') : IsCylinderSum (n * n') fun y => ψ y * ψ' y := by
  obtain ⟨I, _, g, few, blind, e⟩ := h
  obtain ⟨I', _, g', few', blind', e'⟩ := h'
  refine ⟨I × I', inferInstance, fun ν j y => g ν.1 j y * g' ν.2 j y, by simpa using Nat.mul_le_mul few few',
    fun ν j _ _ same => congrArg₂ (· * ·) (blind _ j same) (blind' _ j same), fun y => ?_⟩
  simp only [e, e', Fintype.sum_prod_type, sum_mul_sum, prod_mul_distrib]

theorem const_mul [Nonempty B] (c : F2) (h : IsCylinderSum n ψ) : IsCylinderSum n fun y => c * ψ y :=
  ((const c).mul h).mono (Nat.one_mul n).le

theorem sum {ι : Type} (s : Finset ι) {φ : ι → (B → Y) → F2} (h : ∀ i ∈ s, IsCylinderSum n (φ i)) :
    IsCylinderSum (#s * n) fun y => ∑ i ∈ s, φ i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero.congr fun _ => sum_empty
  | insert a s ha ih =>
    refine (((h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))).mono ?_).congr
      fun y => sum_insert ha
    rw [card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]

theorem prod [Nonempty B] {ι : Type} (s : Finset ι) {φ : ι → (B → Y) → F2} (h : ∀ i ∈ s, IsCylinderSum n (φ i)) :
    IsCylinderSum (n ^ #s) fun y => ∏ i ∈ s, φ i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ => prod_empty
  | insert a s ha ih =>
    refine (((h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))).mono ?_).congr
      fun y => prod_insert ha
    rw [card_insert_of_notMem ha, Nat.pow_succ, Nat.mul_comm]

/-- The sum can be padded to exactly n summands. -/
theorem exists_eq [Nonempty B] (h : IsCylinderSum n ψ) :
    ∃ g : Fin n → B → (B → Y) → F2, (∀ ν j, Ignores j (g ν j)) ∧ ∀ y, ψ y = ∑ ν, ∏ j, g ν j y := by
  obtain ⟨I, _, g, few, blind, e⟩ := h
  let q : Fin n ≃ I ⊕ Fin (n - Fintype.card I) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun ν => Sum.elim g (fun _ _ _ => 0) (q ν), fun ν j => ?_, fun y => ?_⟩
  · beta_reduce
    cases q ν
    exacts [blind _ j, fun _ _ _ => rfl]
  · rw [q.sum_comp fun ν => ∏ j, Sum.elim g (fun _ _ _ => 0) ν j y, Fintype.sum_sum_type, e]
    simp [Fintype.card_ne_zero]

/-- Cylinder intersections for some of the blocks are cylinder intersections for all of them, and they may depend on the
others. -/
theorem of_part {B' Z : Type} [Fintype B'] [Nonempty B'] {e : B' → B} (injective : e.Injective) {rest : (B → Y) → Z}
    (others : ∀ j, Ignores (e j) rest) {ψ : Z → (B' → Y) → F2} (h : ∀ z, IsCylinderSum n (ψ z)) :
    IsCylinderSum n fun y => ψ (rest y) fun j => y (e j) := by
  have : Nonempty B := .map e ‹_›
  choose g ignores eq using fun z => (h z).exists_eq
  have factor (ν j) : Ignores (e j) fun y => g (rest y) ν j fun j => y (e j) := fun y y' same => by
    beta_reduce
    rw [others j same]
    exact ignores _ ν j fun i ne => same _ (injective.ne ne)
  exact ((sum univ fun ν _ => prod univ fun j _ => of_ignores (factor ν j)).mono (by simp)).congr fun y => eq _ _

end IsCylinderSum
end LearningDnf
