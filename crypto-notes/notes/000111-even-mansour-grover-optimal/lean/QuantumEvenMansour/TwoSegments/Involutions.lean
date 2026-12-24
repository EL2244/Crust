import QuantumEvenMansour.Majority.Pairs

/-! # Every permutation is two layers of disjoint exchanges

A cycle is a rotation of a polygon, and a rotation is the product of two reflections. -/

namespace QuantumEvenMansour.Majority
open Equiv Finset
open Function (Involutive)
variable {X : Type}

/-- Reflect each cycle about one of its points. -/
theorem exists_reflection (ρ : Perm X) : ∃ m : X → X, Involutive m ∧ ∀ a, ρ (m (ρ a)) = m a := by
  have add (i j : ℤ) (a : X) : (ρ ^ i) ((ρ ^ j) a) = (ρ ^ (i + j)) a := by rw [zpow_add, Perm.mul_apply]
  obtain ⟨base, reaches, sameBase⟩ : ∃ base : X → X, (∀ a, ρ.SameCycle (base a) a) ∧
      ∀ a (i : ℤ), base ((ρ ^ i) (base a)) = base a :=
    let cycles := Perm.SameCycle.setoid ρ
    ⟨fun a => (Quotient.mk cycles a).out, Quotient.mk_out (s := cycles),
      fun a _ => congrArg Quotient.out (Quotient.sound (Perm.sameCycle_zpow_left.2 (Quotient.mk_out (s := cycles) a)))⟩
  choose steps reaches using reaches
  obtain ⟨m, reflect⟩ : ∃ m : X → X, ∀ a (i : ℤ), m ((ρ ^ i) (base a)) = (ρ ^ (-i)) (base a) := by
    refine ⟨fun a => (ρ ^ (-steps a)) (base a), fun a i => ?_⟩
    have := congrArg (ρ ^ (-i - steps ((ρ ^ i) (base a))) : Perm X) (reaches ((ρ ^ i) (base a)))
    rw [sameBase, add, add, sub_add_cancel, sub_add_eq_add_sub, neg_add_cancel, zero_sub] at this
    simpa only [sameBase] using this.symm
  have next (i : ℤ) (a : X) : ρ ((ρ ^ i) a) = (ρ ^ (1 + i)) a := by rw [← add, zpow_one]
  refine ⟨m, fun a => ?_, fun a => ?_⟩ <;> rw [← reaches a]
  · rw [reflect, reflect, neg_neg]
  · rw [next, reflect, reflect, next, neg_add, add_neg_cancel_left]

variable [Fintype X] [DecidableEq X]

/-- An involution exchanges disjoint pairs. -/
theorem exists_pairs {m : X → X} (invol : Involutive m) :
    ∃ μ : Finset (X × X), DisjointPairs μ ∧ ∀ a, exchange μ a = m a := by
  obtain ⟨rank, distinct⟩ : ∃ rank : X → ℕ, Function.Injective rank :=
    ⟨fun a => Fintype.equivFin X a, Fin.val_injective.comp (Equiv.injective _)⟩
  obtain ⟨μ, mem⟩ : ∃ μ : Finset (X × X), ∀ e, e ∈ μ ↔ m e.1 = e.2 ∧ rank e.1 < rank e.2 :=
    ⟨univ.filter fun e : X × X => m e.1 = e.2 ∧ rank e.1 < rank e.2, by simp⟩
  have disjoint : DisjointPairs μ := by
    refine ⟨fun e he same => ((mem e).1 he).2.ne (congrArg rank same), ?_⟩
    rintro ⟨a, b⟩ he ⟨a', b'⟩ he' c hc hc'
    rw [mem] at he he'
    rw [mem_members] at hc hc'
    have := invol a
    have := invol a'
    clear mem distinct invol
    grind
  refine ⟨μ, disjoint, fun a => ?_⟩
  obtain lt | eq | gt := lt_trichotomy (rank a) (rank (m a))
  · exact exchange_fst disjoint ((mem (a, m a)).2 ⟨rfl, lt⟩)
  · have fixed := distinct eq
    refine (exchange_of_notMem fun e he ha => ?_).trans fixed
    obtain ⟨image, lt⟩ := (mem e).1 he
    obtain rfl | rfl := mem_members.1 ha
    · exact lt.ne (congrArg rank (fixed.trans image))
    · exact lt.ne (congrArg rank (by rw [fixed, ← image, invol]))
  · exact exchange_snd disjoint ((mem (m a, a)).2 ⟨invol a, gt⟩)

/-- A way to carry out `ρ` by two layers of disjoint exchanges. -/
structure Factorization (ρ : Perm X) : Type where
  first : Finset (X × X)
  second : Finset (X × X)
  disjoint_first : DisjointPairs first
  disjoint_second : DisjointPairs second
  product : exchange first * exchange second = ρ

theorem nonempty_factorization (ρ : Perm X) : Nonempty (Factorization ρ) := by
  obtain ⟨m, invol, reflects⟩ := exists_reflection ρ
  obtain ⟨μ, hμ, first⟩ := exists_pairs (m := fun a => ρ (m a)) fun a => by simp only [reflects, invol a]
  obtain ⟨μ', hμ', second⟩ := exists_pairs invol
  exact ⟨μ, μ', hμ, hμ', Equiv.ext fun a => by rw [Perm.mul_apply, second, first, invol]⟩

/-- A fixed factorization of each permutation. -/
noncomputable def factorization (ρ : Perm X) : Factorization ρ := Classical.choice (nonempty_factorization ρ)

end QuantumEvenMansour.Majority
