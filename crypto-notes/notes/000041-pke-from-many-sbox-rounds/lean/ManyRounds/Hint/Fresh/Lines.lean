import ManyRounds.Cipher.RandomSBox
import ManyRounds.Hint.Fresh.Room
import ManyRounds.Hint.Fresh.Target

/-! # Few questions select the same line

The questions about one cell have distinct inputs there, so the S-box of this cell spreads them over the lines. -/

noncomputable section
namespace ManyRounds.Freshness
open Pke Finset Function Classical

open Lists

variable {D u R : ℕ} {C : Design D u}

/-- Every line has far fewer questions than there are positions. -/
def LinesAreUncrowded (L : Lists C R) (key : C.Key R) : Prop :=
  ∀ j < R, ∀ τ v, #(onLine L key j τ v) * repeats R D u j ^ 29 ≤ 2 ^ u

/-- The questions of one test about one cell crowd some line. -/
def Crowds (L : Lists C R) (j : ℕ) (τ : Test D (seedLength R D u)) (β : Cell D) (one : Bool) (S : Layer D C.K) : Prop :=
  ∃ v, (2 * (seedLength R D u * (1 : ℕ) + 2 * #(L.asked j) / 2 ^ u) : ℝ) < #((L.asked j).filter fun σ =>
    C.round j S (update (Pi.single (C.spare j τ.column 1) (if one then 1 else 0)) β σ) τ.target τ.half = v)

variable (large : Large R D u) (L : Lists C R)
include large

theorem pr_crowds {j : ℕ} {τ : Test D (seedLength R D u)} {β : Cell D} (column : C.column j β = τ.column) (one : Bool) :
    (unif (Layer D C.K)).pr (Crowds L j τ β one) ≤ 2 ^ u / 2 ^ seedLength R D u := by
  refine C.round_spreads (L.asked j) _ (column.trans (Cell.fedBy_self ..).symm)
    (fun σ => card_le_one.2 fun a ha b hb => ?_) ?_
  · simpa only [update_self] using (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · have short := repeats_pow_le (R := R) (D := D) (u := u) 0 (k := 1) (by have := gap_ge (R := R) (D := D); omega)
    rw [pow_one] at short
    exact (Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt large.u_pos) 2) ((seedLength_le_repeats 0).trans short)).trans
      (Nat.mul_pow 2 2 u).ge

theorem share_le {j k : ℕ} (stage : j < R) (h : (k : ℝ) ≤ 2 * (seedLength R D u * (1 : ℕ) + 2 * #(L.asked j) / 2 ^ u)) :
    k * repeats R D u j ^ 30 ≤ 18 * 2 ^ u := by
  have seed : (seedLength R D u * repeats R D u j ^ 30 : ℝ) ≤ 2 ^ u := by
    exact_mod_cast (Nat.mul_le_mul_right _ (seedLength_le_repeats j)).trans
      ((pow_succ' (repeats R D u j) 30).ge.trans (repeats_pow_le j (by have := gap_ge (R := R) (D := D); omega)))
  have asked : (#(L.asked j) * repeats R D u j ^ 30 / 2 ^ u : ℝ) ≤ 4 * 2 ^ u := by
    rw [div_le_iff₀ (by positivity), mul_assoc]
    exact_mod_cast (L.card_asked large stage).trans (Nat.mul_le_mul_left 4 (Nat.mul_pow 2 2 u).le)
  have : (k * repeats R D u j ^ 30 : ℝ) ≤
      2 * (seedLength R D u * repeats R D u j ^ 30) + 4 * (#(L.asked j) * repeats R D u j ^ 30 / 2 ^ u) :=
    (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by simp only [Nat.cast_one, div_eq_mul_inv]; ring))
  exact_mod_cast (by linarith : (k * repeats R D u j ^ 30 : ℝ) ≤ 18 * 2 ^ u)

theorem uncrowded_of_not_crowds {key : C.Key R}
    (h : ∀ j < R, ∀ τ k one, ¬Crowds L j τ (C.cell j τ.column 0 k) one (key.layer j)) : LinesAreUncrowded L key := by
  intro j stage τ v
  let input (i : Fin D × Bool) (σ : Word C.K) : State D C.K :=
    update (Pi.single (C.spare j τ.column 1) (if i.2 then 1 else 0)) (C.cell j τ.column 0 i.1) σ
  let words (i : Fin D × Bool) := (L.asked j).filter fun σ => τ.line key j (input i σ) = v
  have cover : #(onLine L key j τ v) ≤ #(univ.biUnion fun i => (words i).image (input i)) := by
    refine card_le_card_of_injOn Question.input (fun e he => ?_) fun e he e' he' same =>
      Question.injective (Prod.ext ((mem_filter.1 he).2.1.trans (mem_filter.1 he').2.1.symm) same)
    obtain ⟨test, line⟩ := (mem_filter.1 he).2
    obtain ⟨β, column, σ, asked, one, same⟩ := e.asks.2.2
    have : input (β 0, one) σ = e.input := by
      rw [same, ← C.cell_column j 0 β, column, test, Design.cell_apply]
    exact mem_biUnion.2 ⟨(β 0, one), mem_univ _, mem_image.2 ⟨σ, mem_filter.2 ⟨asked, this ▸ line⟩, this⟩⟩
  have few : 36 * D ≤ repeats R D u j := by
    have := dimensions_le large
    have : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
    exact le_trans (by omega) (seedLength_le_repeats j)
  refine Nat.le_of_mul_le_mul_right ?_ (repeats_pos R D u j)
  calc _ = #(onLine L key j τ v) * repeats R D u j ^ 30 := by rw [mul_assoc, ← pow_succ]
    _ ≤ ∑ i, #(words i) * repeats R D u j ^ 30 := by
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (cover.trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))
    _ ≤ ∑ _ : Fin D × Bool, 18 * 2 ^ u :=
      sum_le_sum fun i _ => share_le large L stage (not_lt.1 fun lt => h j stage τ i.1 i.2 ⟨v, lt⟩)
    _ = 2 ^ u * (36 * D) := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ few

theorem pr_crowded : (unif (C.Key R)).pr (fun key => ¬LinesAreUncrowded L key) ≤ 1 / seedLength R D u := by
  let I := Fin R × Test D (seedLength R D u) × Fin D × Bool
  refine (Law.pr_mono _ (E' := fun key => ∃ i : I,
    Crowds L i.1 i.2.1 (C.cell i.1 i.2.1.column 0 i.2.2.1) i.2.2.2 (key i.1.castSucc)) fun key crowded => ?_).trans
    ((Law.pr_exists_le_card_mul_const _ (p := 2 ^ u / 2 ^ seedLength R D u) fun i => ?_).trans ?_)
  · by_contra none
    refine crowded (uncrowded_of_not_crowds large L fun j stage τ k one h => none ⟨(⟨j, stage⟩, τ, k, one), ?_⟩)
    rwa [Design.Key.layer, dite_eq_left (Nat.lt_succ_of_lt stage)] at h
  · rw [← pr_law (fun key : C.Key R => key i.1.castSucc), law_apply (K := fun _ => Layer D C.K)]
    exact pr_crowds large L (C.column_cell ..) _
  · have := dimensions_le large
    have card : Fintype.card I ≤ seedLength R D u ^ 4 :=
      calc _ = R * (16 * D ^ 2) * seedLength R D u * 1 := by
            simp only [I, Fintype.card_prod, Fintype.ofEquiv_card, Fintype.card_fin, Fintype.card_bool]; ring
        _ ≤ seedLength R D u * seedLength R D u * seedLength R D u * seedLength R D u :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))) (by omega)
        _ = _ := by ring
    simpa [mul_div_assoc] using union_le large (Nat.mul_le_mul card (Nat.pow_le_pow_left (by decide : 2 ≤ 4) u))

end ManyRounds.Freshness
