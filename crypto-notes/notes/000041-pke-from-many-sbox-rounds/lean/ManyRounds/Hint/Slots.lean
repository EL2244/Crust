import ManyRounds.Hint.Estimates
import ManyRounds.Hint.Selection
import ManyRounds.Hint.SpecialColumns

/-! # A stage selects few plaintexts -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {D u R : ℕ} {C : Design D u} {α : Type} [Zero α] {n : ℕ}

theorem pick_eq {X : Finset α} {pool : Fin n → α} {k : Fin n} (mem : pool k ∈ X) (first : ∀ l < k, pool l ∉ X) :
    pick X pool = pool k := by
  have h : ∃ k, pool k ∈ X ∧ ∀ l < k, pool l ∉ X := ⟨k, mem, first⟩
  rw [pick, dite_eq_left h]
  exact congrArg pool (le_antisymm (not_lt.1 fun lt => h.choose_spec.2 k lt mem)
    (not_lt.1 fun lt => first _ lt h.choose_spec.1))

omit [Zero α] in
theorem exists_first_mem {X : Finset α} {pool : Fin n → α} (h : ∃ k, pool k ∈ X) :
    ∃ k, pool k ∈ X ∧ ∀ l < k, pool l ∉ X :=
  ⟨Fin.find _ h, Fin.find_spec h, fun _ => Fin.find_min h⟩

theorem pick_mem {X : Finset α} {pool : Fin n → α} (h : ∃ k, pool k ∈ X) : pick X pool ∈ X := by
  obtain ⟨k, mem, first⟩ := exists_first_mem h
  rwa [pick_eq mem first]

theorem pick_mem_or_zero (X : Finset α) (pool : Fin n → α) : pick X pool ∈ X ∨ pick X pool = 0 := by
  by_cases h : ∃ k, pool k ∈ X
  · exact .inl (pick_mem h)
  · exact .inr (dite_eq_right fun ⟨k, mem, _⟩ => h ⟨k, mem⟩)

theorem Test.card_eq : Fintype.card (Test D n) = 8 * D * n := by
  rw [Fintype.card_congr (β := Fin D × Fin 2 × Fin 2 × Fin 2 × Fin n)
    ⟨fun ⟨a, b, c, d, e⟩ => (a, b, c, d, e), fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩, fun _ => rfl, fun _ => rfl⟩]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem Large.width_le (large : Large R D u) : 100 * D ≤ seedLength R D u :=
  le_trans (Nat.mul_le_mul_left 100 ((Nat.le_self_pow (n := 2) (by decide) D).trans
    ((Nat.le_mul_of_pos_left _ R.succ_pos).trans (Nat.le_succ _)))) large.gap_le

theorem seedLength_pow_le {j k : ℕ} (stage : j < R) (hk : k ≤ 100 := by decide) :
    seedLength R D u ^ k ≤ repeats R D u j :=
  (Nat.pow_le_pow_right (seedLength_pos R D u) (hk.trans gap_ge)).trans (seedLength_pow_le_repeats stage)

private theorem four_pow (u : ℕ) : 4 ^ u = 2 ^ u * 2 ^ u := mul_pow 2 2 u

namespace Lists
variable (L : Lists C R) (large : Large R D u) {j : ℕ} (stage : j < R)
include large stage

theorem card_asked : #(L.asked j) * repeats R D u j ^ 30 ≤ 4 * 4 ^ u := by
  have refs : #(univ.biUnion L.references) ≤ repeats R D u j * 2 ^ u :=
    (card_biUnion_le_card_mul _ _ _ fun i _ => L.card_references i).trans
      (Nat.mul_le_mul_right _ (by simpa using seedLength_le_repeats j))
  have all : #(L.asked j) ≤ listLength R D u j + listLength R D u j + listLength R D u j + repeats R D u j * 2 ^ u :=
    (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (L.card_kept j) (card_image_le.trans (L.card_probes j)))) (card_image_le.trans (L.card_probes j)))) refs)
  have lists : listLength R D u j * repeats R D u j ^ 30 ≤ 4 ^ u := Nat.div_mul_le_self _ _
  have small : repeats R D u j ^ 31 ≤ 2 ^ u := repeats_pow_le j (by have := gap_ge (R := R) (D := D); omega)
  calc _ ≤ _ := Nat.mul_le_mul_right _ all
    _ = 3 * (listLength R D u j * repeats R D u j ^ 30) + repeats R D u j ^ 31 * 2 ^ u := by ring
    _ ≤ 3 * 4 ^ u + 2 ^ u * 2 ^ u := by gcongr
    _ = _ := by rw [← four_pow]; ring

/-- A question is given by a test, a cell, a bit and a listed word. -/
theorem card_question_le_asked : Fintype.card (L.Question j) ≤ repeats R D u j * #(L.asked j) := by
  choose β _ σ listed one input using fun e : L.Question j => e.asks.2.2
  have inj : Injective fun e : L.Question j => (e.test, β e, one e, (⟨σ e, listed e⟩ : L.asked j)) := fun e e' h => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    refine Question.injective (Prod.ext h.1 ?_)
    show e.input = e'.input
    rw [input e, input e', h.1, h.2.1, h.2.2.1, h.2.2.2]
  have := large.width_le
  have hD : D ≤ seedLength R D u := by omega
  have hD' : 16 * D ≤ seedLength R D u := by omega
  calc _ ≤ _ := Fintype.card_le_of_injective _ inj
    _ = 16 * D * seedLength R D u * D ^ 2 * #(L.asked j) := by
      simp only [Fintype.card_prod, Test.card_eq, Design.card_cell, Fintype.card_bool, Fintype.card_coe]; ring
    _ ≤ seedLength R D u * seedLength R D u * seedLength R D u ^ 2 * #(L.asked j) := by gcongr
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (le_of_eq (by ring)) (seedLength_pow_le (k := 4) stage))

omit large stage in
private theorem card_shown : Fintype.card (L.Shown j) ≤ Fintype.card (L.Mask j) * D ^ 2 +
    (Fintype.card (Position R D u j) * 2 ^ u + D ^ 2 * listLength R D u j) := by
  have onto : Surjective (Sum.elim (fun p : L.Mask j × Cell D => Shown.companion p.1 p.2) (Sum.elim
      (fun p : Σ π : Position R D u j, L.references π.1.list => .reference p.1 p.2.1 p.2.2)
      fun p : Cell D × L.probes j => .probe p.1 p.2.1 p.2.2)) := fun
    | .companion m β => ⟨.inl (m, β), rfl⟩
    | .reference π a h => ⟨.inr (.inl ⟨π, a, h⟩), rfl⟩
    | .probe β a h => ⟨.inr (.inr (β, ⟨a, h⟩)), rfl⟩
  refine (Fintype.card_le_of_surjective _ onto).trans ?_
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Cell D), Design.card_cell,
    Fintype.card_sigma, Fintype.card_coe]
  refine Nat.add_le_add_left (add_le_add ?_ (Nat.mul_le_mul_left _ (L.card_probes j))) _
  exact (sum_le_sum fun π _ => (Fintype.card_coe _).le.trans (L.card_references _)).trans
    (by rw [sum_const, card_univ, smul_eq_mul])

theorem card_slot : Fintype.card (L.Slot j) * repeats R D u j ^ 12 ≤ 4 ^ u := by
  have width := large.width_le
  have wide := large.wide
  have square : seedLength R D u ^ 2 ≤ repeats R D u j := seedLength_pow_le stage
  have cube : seedLength R D u ^ 3 ≤ repeats R D u j := seedLength_pow_le stage
  have big : 11 ≤ repeats R D u j := le_trans (by omega) (seedLength_le_repeats j)
  have asked := L.card_asked large stage
  have questions := L.card_question_le_asked large stage
  have lists : listLength R D u j * repeats R D u j ^ 30 ≤ 4 ^ u := Nat.div_mul_le_self _ _
  have positions : numPositions R D u j * repeats R D u j ^ 20 ≤ 2 ^ u + 2 ^ u := by
    rw [numPositions, Nat.succ_mul]
    exact add_le_add (Nat.div_mul_le_self _ _) (repeats_pow_le j (by have := gap_ge (R := R) (D := D); omega))
  have cells : D ^ 2 ≤ repeats R D u j := (Nat.pow_le_pow_left (by omega) 2).trans square
  have tests : 8 * D * seedLength R D u ≤ repeats R D u j :=
    le_trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)) square
  have groups : 3 * seedLength R D u ^ 2 ≤ repeats R D u j :=
    le_trans (by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)) cube
  have copies : Fintype.card (Copy R D u j) ≤ repeats R D u j * repeats R D u j :=
    le_trans (le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)) (Nat.mul_le_mul_right _ groups)
  have shown := card_shown L (j := j)
  rw [Fintype.card_prod (L.Question j), Fintype.card_prod (Test D _), Fintype.card_prod (Copy R D u j), Test.card_eq,
    Fintype.card_fin] at shown
  rw [Fintype.card_sum, Fintype.card_prod (L.Question j), Fintype.card_prod (L.Shown j), Fintype.card_fin]
  generalize Fintype.card (Copy R D u j) = copy at *
  generalize repeats R D u j = t at *
  generalize #(L.asked j) = A at *
  generalize numPositions R D u j = p at *
  generalize listLength R D u j = l at *
  have one : 1 ≤ t := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 11 by decide)
  calc _ ≤ (t * A * (t * t) + (t * A * (t * t) * t + (t * (t * t * p) * 2 ^ u + t * l)) * t) * t ^ 12 * t := by
        gcongr
        exact shown.trans (by gcongr)
    _ = A * t ^ 16 + A * t ^ 18 + p * t ^ 17 * 2 ^ u + l * t ^ 15 := by ring
    _ ≤ A * t ^ 30 + A * t ^ 30 + p * t ^ 20 * 2 ^ u + l * t ^ 30 := by gcongr <;> omega
    _ ≤ 4 * 4 ^ u + 4 * 4 ^ u + (2 ^ u + 2 ^ u) * 2 ^ u + 4 ^ u :=
      add_le_add (add_le_add (add_le_add asked asked) (Nat.mul_le_mul_right _ positions)) lists
    _ = _ := by rw [four_pow]; ring

theorem card_question : Fintype.card (L.Question j) ≤ 4 ^ u :=
  (Fintype.card_le_of_injective
    (fun e => (.inl (e, 0, ⟨0, Nat.mul_pos (by decide) (seedLength_pos R D u)⟩, 0) : L.Slot j))
    fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (repeats_pos R D u j))).trans (L.card_slot large stage))

end Lists

end ManyRounds
