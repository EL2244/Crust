import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Bits.Degree

/-! # Sums of cylinder intersections

A cylinder intersection is a product of tables whose j-th factor is blind to the window `H j` (Sections 17.7 and 18.5).
`ProdSum H n` says that a table is a sum of at most n of them. The counts add under sums and multiply under products. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise.Node

open Finset Pke.Keys

variable {X J : Type} [Fintype J] {H : J → Finset X} {n n' : ℕ} {T T' : Table X}

/-- The table is a sum of at most `n` products in which the factor `j` is blind to `H j`. -/
def ProdSum (H : J → Finset X) (n : ℕ) (T : Table X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → J → Table X), Fintype.card ι ≤ n ∧ (∀ i j, g i j ∈ Bl (H j)) ∧
    T = ∑ i, ∏ j, g i j

namespace ProdSum

theorem mono (h : ProdSum H n T) (hn : n ≤ n') : ProdSum H n' T :=
  let ⟨ι, inst, g, card, free, e⟩ := h
  ⟨ι, inst, g, card.trans hn, free, e⟩

theorem zero : ProdSum H n 0 := ⟨Empty, inferInstance, nofun, by simp, nofun, by simp⟩

theorem one : ProdSum H 1 1 := ⟨Unit, inferInstance, 1, by simp, fun _ _ => one_mem_Bl, by simp⟩

/-- A table that is blind to one of the windows is a single product, whose other factors are 1. -/
theorem of_mem_Bl {j : J} (h : T ∈ Bl (H j)) : ProdSum H 1 T := by
  classical
  refine ⟨Unit, inferInstance, fun _ => Pi.mulSingle j T, by simp, fun _ j' => ?_, by simp⟩
  obtain rfl | ne := eq_or_ne j' j
  · simpa using h
  · simpa [ne] using one_mem_Bl

theorem add (h : ProdSum H n T) (h' : ProdSum H n' T') : ProdSum H (n + n') (T + T') := by
  obtain ⟨ι, _, g, card, free, rfl⟩ := h
  obtain ⟨ι', _, g', card', free', rfl⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim g g', by simpa using add_le_add card card', ?_, by simp⟩
  rintro (i | i)
  exacts [free i, free' i]

theorem mul (h : ProdSum H n T) (h' : ProdSum H n' T') : ProdSum H (n * n') (T * T') := by
  obtain ⟨ι, _, g, card, free, rfl⟩ := h
  obtain ⟨ι', _, g', card', free', rfl⟩ := h'
  refine ⟨ι × ι', inferInstance, fun p => g p.1 * g' p.2, by simpa using Nat.mul_le_mul card card',
    fun p j => Bl.mul (free _ j) (free' _ j), ?_⟩
  simp only [Fintype.sum_mul_sum, Fintype.sum_prod_type, Pi.mul_apply, prod_mul_distrib]

theorem sum {κ : Type} (s : Finset κ) {T : κ → Table X} (h : ∀ k ∈ s, ProdSum H n (T k)) :
    ProdSum H (#s * n) (∑ k ∈ s, T k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons a s ha ih =>
    rw [sum_cons, card_cons, add_mul, one_mul, add_comm _ n]
    exact (h a (mem_cons_self ..)).add (ih fun k hk => h k (mem_cons_of_mem hk))

theorem prod {κ : Type} (s : Finset κ) {T : κ → Table X} (h : ∀ k ∈ s, ProdSum H n (T k)) :
    ProdSum H (n ^ #s) (∏ k ∈ s, T k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using one
  | cons a s ha ih =>
    rw [prod_cons, card_cons, pow_succ']
    exact (h a (mem_cons_self ..)).mul (ih fun k hk => h k (mem_cons_of_mem hk))

/-- The products may be indexed by `Fin n`. -/
theorem exists_fin [Nonempty J] (h : ProdSum H n T) :
    ∃ g : Fin n → J → Table X, (∀ i j, g i j ∈ Bl (H j)) ∧ T = ∑ i, ∏ j, g i j := by
  obtain ⟨ι, _, g, card, free, rfl⟩ := h
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using card)
  refine ⟨Function.extend e g 0, fun i j => ?_, Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_⟩
  · by_cases hi : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := hi
      simpa only [e.injective.extend_apply] using free a j
    · rw [Function.extend_apply' _ _ _ hi]
      exact zero_mem _
  · rw [Function.extend_apply' _ _ _ hi]
    simp
  · rw [e.injective.extend_apply]

end ProdSum

end Pke.BiasedNoise.Node
