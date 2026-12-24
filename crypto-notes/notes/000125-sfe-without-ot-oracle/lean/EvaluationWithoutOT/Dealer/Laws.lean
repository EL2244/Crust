import EvaluationWithoutOT.Dealer.Knowledge
import Shared.LinearAlgebra.Growth

/-! # The laws of the dealer's cells, and their number -/

noncomputable section
namespace EvaluationWithoutOT.Dealer
open Finset Shared

section
variable {S : ℕ → ℝ} {W : ℕ} {step : ∀ v, S (v + 1) ≤ S v} {first : S 0 = 1} {last : S W = 0}

theorem pr_lawOfSurvival (v : ℕ) (zero : S (max v W) = 0) : (lawOfSurvival S W step first last).pr (v < ·) = S v := by
  rw [lawOfSurvival, Law.pr_map, Law.pr_eq, Law.ex_ofFinset]
  calc _ = ∑ i ∈ range W, (S (max v i) - S (max v (i + 1))) := sum_congr rfl fun i _ => by grind
    _ = S v := by rw [sum_range_sub' fun i => S (max v i), zero, Nat.max_zero, sub_zero]

theorem le_of_mem_lawOfSurvival {v : ℕ} (h : v ∈ (lawOfSurvival S W step first last).support) : v ≤ W :=
  Nat.le_of_not_lt (Law.pr_eq_zero_iff.1 ((pr_lawOfSurvival W (by rwa [Nat.max_self])).trans last) v h)

end

variable (d : Dealer)

theorem pr_bitLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : ℕ → Prop) [DecidablePred E] :
    (bitLaw p).pr E = (if E 1 then p else 0) + if E 0 then 1 - p else 0 := by
  rw [bitLaw, Law.pr_map, Law.pr_eq, ex_coin h0 h1]
  by_cases h : E 1 <;> by_cases h' : E 0 <;> simp [h, h']

theorem pr_timeLaw (v : ℕ) : d.timeLaw.pr (v < ·) = d.survival v :=
  pr_lawOfSurvival v (by rw [survival, Nat.sub_eq_zero_of_le (Nat.le_max_right ..)]; simp)

theorem pr_leakLaw (v : ℕ) : d.leakLaw.pr (· ≤ v) = d.leakProb v := by
  have := d.W_pos
  have h : d.leakLaw.pr (v < ·) = 1 - d.leakProb v := pr_lawOfSurvival v (by
    rw [leakProb, ite_eq_right (by omega), Nat.sub_eq_zero_of_le (Nat.le_max_right ..)]; norm_num)
  rw [d.leakLaw.pr_congr fun a => Nat.not_lt.symm, Law.pr_not, h, sub_sub_cancel]

theorem mem_dealerCells {a : Addr} : a ∈ d.dealerCells ↔ d.Visible d.levels a := by
  cases a with
  | coin j v => cases j <;> simp [dealerCells, Visible, Nat.lt_succ_iff]
  | _ => simp [dealerCells, Visible]

/-- The cells of a session are independent. -/
theorem indep : IndepCells d.service.sessionLaw := indepCells_randomCells _ _

theorem map_cell {a : Addr} (h : d.Visible d.levels a) : d.service.sessionLaw.map (· a) = d.cellLaw a :=
  randomCells_map_of_mem _ (mem_union_left _ (d.mem_dealerCells.2 h))

theorem pr_cell {a : Addr} (h : d.Visible d.levels a) (E : ℕ → Prop) :
    (d.service.sessionLaw.pr fun x => E (x a)) = (d.cellLaw a).pr E := by
  rw [← d.map_cell h, Law.pr_map]

/-! ## The oracle has polynomial size -/

theorem levels_le_length : d.levels ≤ d.length := by
  have := Nat.le_mul_of_pos_left (d.levels + 4) d.W_pos
  rw [length]; omega

theorem card_dealerCells : d.dealerCells.card ≤ 2 * d.length + 4 + d.length * d.groups := by
  have phases := d.W_le_length
  have leaks := Nat.mul_le_mul_right d.groups d.levels_le_length
  grw [dealerCells, card_union_le, card_union_le, card_union_le, card_le_two]
  repeat grw [card_image_le]
  simp only [card_range, card_product, card_univ, Fintype.card_bool]
  omega

theorem card_cells {b : ℕ} (h : 2 * d.length + 4 + d.length * d.groups ≤ b) : d.cells.card ≤ 2 ^ (b + 1) := by
  have := d.W_le_length
  rw [pow_succ, Nat.mul_two]
  refine (card_union_le ..).trans (Nat.add_le_add ((d.card_dealerCells.trans h).trans Nat.lt_two_pow_self.le)
    (card_image_le.trans ?_))
  calc _ = 2 * d.W * 2 ^ (2 * (d.W + 1)) := by simp [card_powerset]
    _ ≤ 2 ^ (2 * d.W) * 2 ^ (2 * (d.W + 1)) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ ≤ 2 ^ b := by rw [← pow_add]; exact Nat.pow_le_pow_right Nat.two_pos (by omega)

theorem le_of_mem_cellLaw {a : Addr} {v : ℕ} (h : v ∈ (d.cellLaw a).support) : v ≤ 2 * d.keys ^ 2 ∨ v ≤ d.W := by
  have bit {p} (h : v ∈ (bitLaw p).support) : v ≤ d.W := by
    obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 h
    exact b.toNat_le.trans d.W_pos
  cases a with
  | tag i => exact .inl (by simpa [cellLaw, dealerCellLaw] using h)
  | time | leak =>
    simp only [cellLaw, dealerCellLaw, timeLaw, leakLaw] at h
    exact .inr (le_of_mem_lawOfSurvival h)
  | _ => exact .inr (bit h)

theorem polySize {Δ : ℕ → Dealer} (length : PolyBounded fun κ => (Δ κ).length)
    (groups : PolyBounded fun κ => (Δ κ).groups) {b : ℕ → ℕ} (hb : PolyBounded b) (keys : ∀ κ, (Δ κ).keys ≤ 2 ^ b κ) :
    PolySize (services Δ) := by
  obtain ⟨c, hc, le⟩ : ∃ c, PolyBounded c ∧ ∀ κ, b κ * 2 + (2 * (Δ κ).length + 4 + (Δ κ).length * (Δ κ).groups) ≤ c κ :=
    ⟨_, (hb.mul (.const 2)).add ((((PolyBounded.const 2).mul length).add (.const 4)).add (length.mul groups)),
      fun _ => le_rfl⟩
  refine ⟨fun κ => c κ + 1, hc.add (.const 1), fun κ => ?_⟩
  have le := le κ
  have few : (Δ κ).keys ^ 2 ≤ 2 ^ c κ :=
    (Nat.pow_le_pow_left (keys κ) 2).trans (pow_mul 2 (b κ) 2 ▸ Nat.pow_le_pow_right Nat.two_pos (by omega))
  refine ⟨(keys κ).trans (Nat.pow_le_pow_right Nat.two_pos (by beta_reduce; omega)), (Δ κ).card_cells (by omega),
    fun a _ v hv => ?_,
    fun r => ⟨(Δ κ).dealerCells, (Δ κ).card_dealerCells.trans (by beta_reduce; omega), fun J x y h => ?_⟩⟩
  · have tagOrPhase := (Δ κ).le_of_mem_cellLaw hv
    have phases := (Δ κ).W_le_length
    have bits := Nat.lt_two_pow_self (n := c κ)
    beta_reduce
    omega
  · exact serve_of_visible (fun a ha => h a ((Δ κ).mem_dealerCells.2 ha)) J le_rfl (Nat.min_le_right ..)

end EvaluationWithoutOT.Dealer
