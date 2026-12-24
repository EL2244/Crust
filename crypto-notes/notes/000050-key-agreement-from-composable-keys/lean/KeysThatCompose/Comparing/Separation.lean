import KeysThatCompose.Pairs.Moves

/-!
# An Eve who is slightly better than chance tells any two 3-cycles apart (Theorem 6.4)

Let `φ` be a function on even keys that renaming the letters does not change. If multiplying by two different 3-cycles
always gave nearly the same value, then `φ` would nearly ignore their quotient. The keys that it nearly ignores are
closed under products and conjugation. Two commutators lead from that quotient to a 3-cycle, and so `φ` would nearly
ignore every 3-cycle, and be nearly constant.
-/

noncomputable section
namespace KeysThatCompose.Comparing
open Equiv Equiv.Perm Finset Pairs
open scoped commutatorElement

/-- Multiplying by `k` never changes `φ` by more than `δ`. -/
def Ignores {G : Type} [Group G] (φ : G → ℝ) (δ : ℝ) (k : G) : Prop := ∀ v, |φ (k * v) - φ v| ≤ δ

namespace Ignores
variable {G : Type} [Group G] {φ : G → ℝ} {δ δ' : ℝ} {k k' : G}

theorem nonneg (h : Ignores φ δ k) : 0 ≤ δ := (abs_nonneg _).trans (h 1)

theorem one (nonneg : 0 ≤ δ) : Ignores φ δ 1 := fun _ => by simpa

theorem mul (h : Ignores φ δ k) (h' : Ignores φ δ' k') : Ignores φ (δ + δ') (k * k') := fun v => by
  rw [mul_assoc]
  exact (abs_sub_le ..).trans (add_le_add (h _) (h' v))

theorem inv (h : Ignores φ δ k) : Ignores φ δ k⁻¹ := fun v => by simpa [abs_sub_comm] using h (k⁻¹ * v)

theorem conj (h : Ignores φ δ k) (rename : ∀ g o, φ (g * o * g⁻¹) = φ o) (g : G) :
    Ignores φ δ (g * k * g⁻¹) := fun v => by
  have near := h (g⁻¹ * v * g)
  rw [← rename g (k * _), ← rename g (g⁻¹ * v * g)] at near
  simpa [mul_assoc] using near

theorem commutator (h : Ignores φ δ k) (rename : ∀ g o, φ (g * o * g⁻¹) = φ o) (g : G) :
    Ignores φ (2 * δ) ⁅k, g⁆ := by
  simpa only [commutatorElement_def, mul_assoc, two_mul] using h.mul (h.inv.conj rename g)

end Ignores

variable {n : ℕ} {k : EvenKey n}

theorem eq_one_or_isThreeCycle {u : EvenKey n} (hu : u ∈ cycles n) : u = 1 ∨ u.1.IsThreeCycle := by
  refine or_iff_not_imp_left.2 fun ne => card_support_eq_three_iff.1 (le_antisymm ?_ (three_le_card_support ne))
  obtain ⟨⟨x, y, z⟩, -, rfl⟩ := mem_image.1 ((mem_insert.1 hu).resolve_left ne)
  refine (card_le_card (t := {x, y, z}) fun p moved => ?_).trans card_le_three
  contrapose! moved
  simp only [mem_insert, mem_singleton, not_or] at moved
  unfold evenCycle
  split_ifs <;> simp [swap_apply_def, moved]

/-- A key that moves one letter and fixes another has a commutator that moves some letters, but at most four. -/
theorem exists_small_commutator (ne : k ≠ 1) (few : #k.1.support < n) :
    ∃ g : EvenKey n, ⁅k, g⁆ ≠ 1 ∧ #⁅k, g⁆.1.support ≤ 4 := by
  obtain ⟨x, moved⟩ := nonempty_iff_ne_empty.2 (mt support_eq_empty_iff.1 fun h => ne (Subtype.ext h))
  obtain ⟨z, fixed⟩ := card_pos.1 (show 0 < #k.1.supportᶜ by rw [card_compl, Fintype.card_fin]; omega)
  rw [mem_support] at moved
  rw [mem_compl, notMem_support] at fixed
  have xz : x ≠ z := fun h => moved (h ▸ fixed)
  have apart {y : Fin n} (h : y ≠ z) : k.1 y ≠ z := fun eq => h (k.1.injective (eq.trans fixed.symm))
  have next : k.1 x ≠ k.1 (k.1 x) := k.1.injective.ne moved.symm
  have eq : ⁅k, evenCycle x (k.1 x) z⁆.1 = threeCycle (k.1 x) (k.1 (k.1 x)) z * (threeCycle x (k.1 x) z)⁻¹ := by
    rw [commutatorElement_def, conj_evenCycle, fixed, Subgroup.coe_mul, Subgroup.coe_inv,
      coe_evenCycle next (apart (apart xz)), coe_evenCycle moved.symm (apart xz)]
  refine ⟨evenCycle x (k.1 x) z, fun trivial => moved ?_, ?_⟩
  · rw [trivial, Subgroup.coe_one, eq_mul_inv_iff_mul_eq, one_mul] at eq
    simpa [threeCycle_apply moved.symm xz (apart xz), threeCycle_apply next (apart xz) (apart (apart xz)), xz.symm,
      (apart xz).symm, (apart (apart xz)).symm] using (DFunLike.congr_fun eq z).symm
  · refine (card_le_card (t := {x, k.1 x, k.1 (k.1 x), z}) (eq ▸ (support_mul_le ..).trans ?_)).trans card_le_four
    rw [support_inv, support_threeCycle moved.symm xz (apart xz),
      support_threeCycle next (apart xz) (apart (apart xz))]
    simp [insert_subset_iff]

/-- A key that moves one letter and fixes two others has a commutator that is a 3-cycle. -/
theorem exists_commutator_isThreeCycle (ne : k ≠ 1) (few : #k.1.support + 1 < n) :
    ∃ g : EvenKey n, ⁅k, g⁆.1.IsThreeCycle := by
  obtain ⟨x, moved⟩ := nonempty_iff_ne_empty.2 (mt support_eq_empty_iff.1 fun h => ne (Subtype.ext h))
  obtain ⟨y, hy, z, hz, yz⟩ := one_lt_card.1 (show 1 < #k.1.supportᶜ by rw [card_compl, Fintype.card_fin]; omega)
  rw [mem_compl] at hy hz
  have xy : x ≠ y := fun h => hy (h ▸ moved)
  have xz : x ≠ z := fun h => hz (h ▸ moved)
  refine ⟨evenCycle x y z, isThreeCycle_commutatorElement (σ := k.1) (τ := (evenCycle x y z).1) (a := x) ?_⟩
  rw [coe_evenCycle xy yz, support_threeCycle xy xz yz, inter_insert_of_mem moved, inter_insert_of_notMem hy,
    inter_singleton_of_notMem hz]
  rfl

variable {φ : EvenKey n → ℝ} {δ : ℝ}

/-- All 3-cycles are conjugate, so whoever ignores one ignores them all. -/
theorem Ignores.cycles (h : Ignores φ δ k) (rename : ∀ g o, φ (g * o * g⁻¹) = φ o) (large : 5 ≤ n)
    (three : k.1.IsThreeCycle) {u : EvenKey n} (hu : u ∈ cycles n) : Ignores φ δ u := by
  rcases eq_one_or_isThreeCycle hu with rfl | three'
  · exact .one h.nonneg
  obtain ⟨g, rfl⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj (by simpa) three three')
  exact h.conj rename g

/-- Every even key is a product of at most `n` 3-cycles. -/
theorem ignores_of_cycles (h : ∀ u ∈ cycles n, Ignores φ δ u) (o : EvenKey n) : Ignores φ (n * δ) o := by
  suffices ∀ (m : ℕ) (o : EvenKey n), #o.1.support ≤ m → Ignores φ (m * δ) o from this n o (card_support_le _)
  intro m
  induction m with
  | zero => exact fun o none => (Subtype.ext (by simpa using none) : o = 1) ▸ .one (by simp)
  | succ m ih =>
    intro o few
    obtain ⟨u, hu, shorter⟩ := exists_cycle_shorter o
    simpa [add_mul, add_comm] using (h u hu).inv.mul (ih (u * o) (by omega))

/-- **If `φ` is not constant, it tells any two 3-cycles apart** after a suitable key `v`. -/
theorem exists_separating (rename : ∀ g o, φ (g * o * g⁻¹) = φ o) (large : 7 ≤ n) {o : EvenKey n}
    (varies : 4 * n * δ < |φ o - φ 1|) {ρ ρ' : EvenKey n} (hρ : ρ ∈ cycles n) (hρ' : ρ' ∈ cycles n) (ne : ρ ≠ ρ') :
    ∃ v, δ < |φ (ρ * v) - φ (ρ' * v)| := by
  by_contra! alike
  have quotient : Ignores φ δ (ρ * ρ'⁻¹) := fun v => by simpa [mul_assoc] using alike (ρ'⁻¹ * v)
  have three {u : EvenKey n} (hu : u ∈ cycles n) : #u.1.support ≤ 3 := by
    rcases eq_one_or_isThreeCycle hu with rfl | three
    exacts [by simp, three.card_support.le]
  have six : #(ρ * ρ'⁻¹).1.support ≤ 3 + 3 :=
    (card_support_mul_le ρ.1 ρ'.1⁻¹).trans (add_le_add (three hρ) (support_inv ρ'.1 ▸ three hρ'))
  obtain ⟨g, ne, four⟩ := exists_small_commutator (mt mul_inv_eq_one.1 ne) (by omega)
  obtain ⟨g', cycle⟩ := exists_commutator_isThreeCycle ne (by omega)
  have constant := ignores_of_cycles
    (fun _ => ((quotient.commutator rename g).commutator rename g').cycles rename (by omega) cycle) o 1
  rw [mul_one] at constant
  linarith

end KeysThatCompose.Comparing
