import Shared.Probability.RandomSubsets
import Shared.Probability.Birthday
import SuperlinearShares.Structures
import SuperlinearShares.Basic.Polymatroid
import SuperlinearShares.Basic.Averages

/-!
# Short shares are weakly dependent

This is Lemma 10.7, the only place where the superlinear bound uses Shannon's inequalities. Dependence is an area
above a staircase. The Latin square keeps the staircases of all the selections close to a single one, so that their
falls over `T` steps add up to at most about `T` times the total length of the shares.
-/

noncomputable section

namespace SuperlinearShares

open Finset Party Equiv
open scoped BigOperators

variable {m N : ℕ} {T : Type} [Fintype T]

/-- The first `r` places of an ordering. -/
def firstPlaces (r : ℕ) : Finset (Fin N) := {j | j.val < r}

@[simp] theorem mem_firstPlaces {r : ℕ} {j : Fin N} : j ∈ firstPlaces r ↔ j.val < r := by simp [firstPlaces]

theorem card_firstPlaces {r : ℕ} (h : r ≤ N) : #(firstPlaces r : Finset (Fin N)) = r :=
  Fin.card_filter_val_lt.trans (min_eq_right h)

/-- Each row of the Latin square contains each position once. -/
theorem sum_row [NeZero m] (a : Fin m) (F : ℕ → ℝ) : ∑ b : Fin m, F (a + b).val = ∑ r ∈ range m, F r :=
  (Equiv.sum_comp (Equiv.addLeft a) fun r => F r.val).trans (Fin.sum_univ_eq_sum_range F m)

/-- So does each column. -/
theorem sum_column [NeZero m] (b : Fin m) (F : ℕ → ℝ) : ∑ a : Fin m, F (a + b).val = ∑ r ∈ range m, F r := by
  simpa only [add_comm b] using sum_row b F

/-- The set `Q`. -/
def allQ : Finset (Party m N) := univ.image q

/-- The set `Q - q_b`. -/
def allQBut (b : Fin m) : Finset (Party m N) := (univ.erase b).image q

theorem insert_allQBut (b : Fin m) : insert (q b) (allQBut b) = (allQ : Finset (Party m N)) := by
  rw [allQBut, ← image_insert, insert_erase (mem_univ b), allQ]

theorem selectors_subset (a b : Fin m) : selectors a b ⊆ insert (p a) (allQ : Finset (Party m N)) :=
  insert_subset_insert _ (image_subset_image (erase_subset _ _))

namespace Polymatroid

/-! ## Staircases -/

section

variable (H : Polymatroid (Party m N)) (A : Finset (Party m N))

/-- The average entropy of `A` together with the first `r` parties of a random ordering of `Y`. -/
def area (r : ℕ) : ℝ := 𝔼 π : Perm (Fin N), H.joint (((firstPlaces r).image π).image y ∪ A)

/-- `h_A(r)`, the average entropy of a share of `Y` after those of `A` and of `r` others have been revealed. -/
def staircase (r : ℕ) : ℝ := H.area A (r + 1) - H.area A r

/-- By symmetry, it does not matter which places are revealed. -/
theorem ex_joint (Z : Finset (Fin N)) : 𝔼 π : Perm (Fin N), H.joint ((Z.image π).image y ∪ A) = H.area A #Z := by
  have same : #(firstPlaces #Z : Finset (Fin N)) = #Z := card_firstPlaces (by simpa using card_le_univ Z)
  have uniform (Z : Finset (Fin N)) := law_perm_image Z ⟨Z, by simp⟩
  have first := uniform (firstPlaces #Z)
  simp only [same] at first
  simp only [area, expect_eq_ex_unif]
  exact congrArg (Law.ex · fun Z => H.joint (Z.image y ∪ A)) ((uniform Z).trans first.symm)

theorem ex_cond {r : ℕ} (j : Fin N) (later : r ≤ j) :
    𝔼 π : Perm (Fin N), H.cond (y (π j)) (((firstPlaces r).image π).image y ∪ A) = H.staircase A r := by
  have more := H.ex_joint A (insert j (firstPlaces r))
  rw [card_insert_of_notMem (by simpa using later), card_firstPlaces (by omega)] at more
  simp only [image_insert, insert_union] at more
  simp only [cond, expect_sub_distrib, more]
  rfl

theorem staircase_nonneg {r : ℕ} (h : r < N) : 0 ≤ H.staircase A r :=
  H.ex_cond A ⟨r, h⟩ le_rfl ▸ expect_nonneg fun _ _ => H.cond_nonneg _ _

/-- Revealing more shares can only lower a staircase. -/
theorem staircase_anti {A B : Finset (Party m N)} (sub : A ⊆ B) {r : ℕ} (h : r < N) :
    H.staircase B r ≤ H.staircase A r := by
  rw [← H.ex_cond A ⟨r, h⟩ le_rfl, ← H.ex_cond B ⟨r, h⟩ le_rfl]
  exact expect_le_expect fun π _ => H.cond_anti _ (union_subset_union_right sub)

/-- A staircase is no higher than the average share of `Y`. -/
theorem mul_staircase_le {r : ℕ} (h : r < N) : N * H.staircase A r ≤ ∑ j, H.cond (y j) ∅ := by
  have : Nonempty (Fin N) := ⟨⟨r, h⟩⟩
  rw [← H.ex_cond A ⟨r, h⟩ le_rfl, expect_eq_ex_unif, sum_eq_card_mul_ex_unif, Fintype.card_fin,
    ← law_perm_apply (⟨r, h⟩ : Fin N), ex_law]
  exact mul_le_mul_of_nonneg_left (Law.ex_mono _ fun π => H.cond_anti _ (empty_subset _)) (Nat.cast_nonneg _)

/-- The gaps due to one party, over all positions, are at most the length of its share. -/
theorem sum_gaps_le (v : Party m N) (R : ℕ) :
    ∑ r ∈ range R, (H.staircase A r - H.staircase (insert v A) r) ≤ H.cond v ∅ := by
  have start (B) : H.area B 0 = H.joint B := by simp [area, firstPlaces]
  have finish : H.area A R ≤ H.area (insert v A) R := expect_le_expect fun π _ => by
    rw [union_insert]
    exact sub_nonneg.1 (H.cond_nonneg v _)
  rw [sum_sub_distrib]
  simp only [staircase, sum_range_sub, start]
  have own : H.joint (insert v A) - H.joint A ≤ H.cond v ∅ := H.cond_anti v (empty_subset A)
  linarith

/-- The dependence of `T` more shares is the shaded area in Figure 1. -/
theorem ex_dependence {r : ℕ} (hr : r ≤ N) {place : T → Fin N} (distinct : place.Injective) (later : ∀ t, r ≤ place t) :
    𝔼 π : Perm (Fin N), H.dependence (fun t => y (π (place t))) (((firstPlaces r).image π).image y ∪ A) =
      ∑ j ∈ range (Fintype.card T), (H.staircase A r - H.staircase A (r + j)) := by
  have together := H.ex_joint A (univ.image place ∪ firstPlaces r)
  rw [card_union_of_disjoint (by simpa [disjoint_left] using later), card_image_of_injective _ distinct,
    card_firstPlaces hr, card_univ, add_comm] at together
  simp only [image_union, union_assoc, image_image (s := (univ : Finset T)), Function.comp_def] at together
  have under : ∑ j ∈ range (Fintype.card T), H.staircase A (r + j) = H.area A (r + Fintype.card T) - H.area A r :=
    sum_range_sub (fun j => H.area A (r + j)) _
  simp only [dependence, expect_sub_distrib, expect_sum_comm, H.ex_cond A _ (later _), together, sum_sub_distrib,
    under]
  simp [area]

end

/-! ## The sum over the Latin square -/

variable [NeZero m] (H : Polymatroid (Party m (2 * m)))

/-- The falls of the staircases, over `j` steps from the position that each selection names, add up to at most `j + 1`
times the total length of the shares. -/
theorem sum_falls_le {j : ℕ} (hj : j ≤ m) :
    ∑ a : Fin m, ∑ b, (H.staircase (selectors a b) (a + b).val - H.staircase (selectors a b) ((a + b).val + j)) ≤
      (j + 1) * ∑ v, H.cond v ∅ := by
  -- Equation (10.3): each fall is at most a gap due to `q_b`, a fall of `h_Q`, and a gap due to `p_a`.
  let gapQ (b : Fin m) (r : ℕ) := H.staircase (allQBut b) r - H.staircase allQ r
  let fall (r : ℕ) := H.staircase allQ r - H.staircase allQ (j + r)
  let gapP (a : Fin m) (r : ℕ) := H.staircase allQ r - H.staircase (insert (p a) allQ) r
  have three (a b : Fin m) :
      H.staircase (selectors a b) (a + b).val - H.staircase (selectors a b) ((a + b).val + j) ≤
        gapQ b (a + b).val + fall (a + b).val + gapP a (j + (a + b).val) := by
    have := (a + b).isLt
    have below := H.staircase_anti (A := allQBut b) (B := selectors a b) (subset_insert _ _)
      (r := (a + b).val) (by omega)
    have above := H.staircase_anti (selectors_subset a b) (r := j + (a + b).val) (by omega)
    simp only [gapQ, fall, gapP, add_comm _ j]
    linarith
  have sumQ (b : Fin m) : ∑ a : Fin m, gapQ b (a + b).val ≤ H.cond (q b) ∅ := by
    rw [sum_column b (gapQ b)]
    simpa only [insert_allQBut] using H.sum_gaps_le (allQBut b) (q b) m
  have sumP (a : Fin m) : ∑ b : Fin m, gapP a (j + (a + b).val) ≤ H.cond (p a) ∅ := by
    have all : ∑ r ∈ range (j + m), gapP a r ≤ H.cond (p a) ∅ := H.sum_gaps_le allQ (p a) (j + m)
    have early : 0 ≤ ∑ r ∈ range j, gapP a r := sum_nonneg fun r hr =>
      sub_nonneg.2 (H.staircase_anti (subset_insert _ _) (by have := mem_range.1 hr; omega))
    rw [sum_range_add] at all
    rw [sum_row a fun r => gapP a (j + r)]
    linarith
  have sumY : ∑ a : Fin m, ∑ b : Fin m, fall (a + b).val ≤ j * (∑ i, H.cond (y i) ∅) / 2 := by
    have telescope := (sum_range_add (H.staircase allQ) j m).symm.trans (add_comm j m ▸ sum_range_add _ m j)
    have late : 0 ≤ ∑ r ∈ range j, H.staircase allQ (m + r) := sum_nonneg fun r hr =>
      H.staircase_nonneg _ (by have := mem_range.1 hr; omega)
    have early := sum_le_sum (s := range j) fun r hr =>
      H.mul_staircase_le allQ (r := r) (by have := mem_range.1 hr; omega)
    have falls : ∑ r ∈ range m, fall r ≤ ∑ r ∈ range j, H.staircase allQ r := by
      simp only [fall, sum_sub_distrib]
      linarith
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at early
    simp only [sum_row _ fall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at early
    linarith [mul_le_mul_of_nonneg_left falls (Nat.cast_nonneg m)]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => three a b).trans ?_
  have total : ∑ v, H.cond v ∅ = ∑ a, H.cond (p a) ∅ + (∑ b, H.cond (q b) ∅ + ∑ i, H.cond (y i) ∅) := by
    simp only [Fintype.sum_sum_type]
  simp only [sum_add_distrib]
  have nonneg {n} (v : Fin n → Party m (2 * m)) : 0 ≤ ∑ i, H.cond (v i) ∅ := sum_nonneg fun _ _ => H.cond_nonneg _ _
  rw [total, sum_comm]
  refine (add_le_add (add_le_add (sum_le_sum fun b _ => sumQ b) sumY) (sum_le_sum fun a _ => sumP a)).trans ?_
  linarith [nonneg y, mul_nonneg j.cast_nonneg (nonneg p), mul_nonneg j.cast_nonneg (nonneg q),
    mul_nonneg j.cast_nonneg (nonneg y)]

end Polymatroid

/-! ## Configurations -/

/-- A configuration (Definition 10.6) is a selection `(a, b)` and an ordering of `Y`. The parties in the first `a + b`
places are revealed, and the blocks are formed from the `m` *seats* in the second half. -/
abbrev Configuration (m : ℕ) := Fin m × Fin m × Perm (Fin (2 * m))

/-- The place of a seat in the ordering. -/
def seat (x : Fin m) : Fin (2 * m) := ⟨m + x, by omega⟩

theorem seat_injective : (seat (m := m)).Injective := fun _ _ h => Fin.ext (by simpa [seat] using h)

theorem le_seat (r x : Fin m) : r.val ≤ seat x := r.isLt.le.trans (Nat.le_add_right _ _)

/-- The parties whose shares are revealed: the selectors and `Z₀`. -/
def Configuration.revealed (Ξ : Configuration m) : Finset (Party m (2 * m)) :=
  coalition Ξ.1 Ξ.2.1 ((firstPlaces (Ξ.1 + Ξ.2.1).val).image Ξ.2.2)

/-- The party in seat `x`. -/
def Configuration.party (Ξ : Configuration m) (x : Fin m) : Party m (2 * m) := y (Ξ.2.2 (seat x))

/-- **Short shares are weakly dependent** (Lemma 10.7). The paper's bound is a quarter of this one. -/
theorem Polymatroid.ex_dependence_le [NeZero m] (H : Polymatroid (Party m (2 * m))) {x : T → Fin m}
    (distinct : x.Injective) :
    𝔼 Ξ : Configuration m, H.dependence (fun t => Ξ.party (x t)) Ξ.revealed ≤
      Fintype.card T ^ 2 * (∑ v, H.cond v ∅) / m ^ 2 := by
  have few : Fintype.card T ≤ m := by simpa using Fintype.card_le_of_injective x distinct
  have shaded (a b : Fin m) := H.ex_dependence (selectors a b) (r := (a + b).val) (by have := (a + b).isLt; omega)
    (place := fun t => seat (x t)) (seat_injective.comp distinct) fun t => le_seat _ _
  simp only [← univ_product_univ, expect_product, Configuration.party, Configuration.revealed, coalition, shaded,
    expect_sum_comm]
  calc _ ≤ ∑ _j ∈ range (Fintype.card T), Fintype.card T * (∑ v, H.cond v ∅) / m / m := by
        refine sum_le_sum fun j hj => ?_
        simp only [Fintype.expect_eq_sum_div_card, ← sum_div, Fintype.card_fin]
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ m.cast_nonneg) m.cast_nonneg
        exact (H.sum_falls_le ((mem_range.1 hj).le.trans few)).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast mem_range.1 hj) (sum_nonneg fun _ _ => H.cond_nonneg _ _))
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

end SuperlinearShares
