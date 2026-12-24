import Vrf.Lattice.Proof.Rate.Plan
import Vrf.Lattice.Proof.Correct.Table
/-! # The charges bound the cost -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Finset

theorem cost_range {f : Table} (h : f.sum = 2 ^ 16) (s : ℕ) : 0 ≤ f.cost s ∧ f.cost s ≤ 16 := by
  have l : f.getD s 0 ≤ 2 ^ 16 := by have := Coding.below_add_le f s; omega
  unfold Table.cost
  generalize f.getD s 0 = n at l
  rcases n.eq_zero_or_pos with rfl | p
  · simp
  have p' : (1 : ℝ) ≤ n := by exact_mod_cast p
  have l' : (n : ℝ) ≤ 2 ^ 16 := by exact_mod_cast l
  refine ⟨Real.logb_nonneg one_lt_two ((one_le_div (by linarith)).2 l'), ?_⟩
  rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity), show (16 : ℝ) = (16 : ℕ) by norm_num, Real.rpow_natCast]
  exact div_le_self (by positivity) p'
theorem hintCost_range (δ : ℕ) (W u a : ℤ) : 0 ≤ hintCost δ W u a ∧ hintCost δ W u a ≤ 16 := by
  unfold hintCost; split_ifs with h
  exacts [cost_range (Coding.hint_sum h) _, by norm_num]
theorem le_charge (M : Masked) (d) (x : ℤ × ℤ) (s : Fin 4) : hintCost M.step (M.width d) (x.1 + s.val) x.2 ≤ charge M d x :=
  le_ciSup (f := fun s : Fin 4 => hintCost M.step (M.width d) (x.1 + s.val) x.2) (Set.finite_range _).bddAbove s
theorem charge_range (M : Masked) (d) (x : ℤ × ℤ) : 0 ≤ charge M d x ∧ charge M d x ≤ 16 :=
  ⟨(hintCost_range ..).1.trans (le_charge M d x 0), ciSup_le fun _ => (hintCost_range ..).2⟩

theorem bucket_mod (δ : ℕ) (W u : ℤ) : bucket δ W (u % W) = bucket δ W u := by simp only [bucket, Int.emod_emod]
theorem hint_mod (W u a : ℤ) : hint W (u % W) a = hint W u a := by
  rcases eq_or_ne W 0 with rfl | h
  · simp
  have e (b : ℤ) : (u - b) / W = (u % W - b) / W + u / W := by
    rw [← Int.add_mul_ediv_left _ _ h]; congr 1; have := Int.emod_add_mul_ediv u W; linarith
  have e0 := e 0
  simp only [sub_zero] at e0
  simp only [hint, way, Int.emod_emod, e a]
  congr 1; linarith
theorem blocks (v : ℤ) : ∃ s : Fin 4, v / 4 * 4 + s.val = v := ⟨⟨(v % 4).toNat, by omega⟩, by simp only; omega⟩

variable (M : Masked) {n : ℕ} (m : Blocks (M.ℓ + 1) n) (φ : Blocks M.ℓ n)
theorem cost_le : M.cost m φ ≤ ∑ j : Calls M n, charge M j.1 (call M m φ j) := by
  simp only [Masked.cost, Fintype.sum_prod_type]
  refine sum_le_sum fun d _ => sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  obtain ⟨s, e⟩ := blocks (M.argument m φ d i k % M.width d)
  have := le_charge M d (call M m φ (d, i, k)) s
  simp only [call, e, hintCost, bucket_mod, hint_mod] at this ⊢
  exact this
theorem hints_of (h : ∀ j : Calls M n, ¬ Lost M j.1 (call M m φ j)) : M.Hints m φ := fun d i k => by
  obtain ⟨s, e⟩ := blocks (M.argument m φ d i k % M.width d)
  have := not_not.1 (not_exists.1 (h (d, i, k)) s)
  simpa only [call, e, HintExists, bucket_mod, hint_mod] using this

theorem c_range (P : Params) (a : ℤ) : 0 ≤ cCost P a ∧ cCost P a ≤ 16 := cost_range (Coding.gauss_sum _ (by norm_num)) _
theorem z_range {P : Params} (h : P.Sized) (a : ℤ) : 0 ≤ zCost P a ∧ zCost P a ≤ 16 := cost_range (Coding.gauss_sum _ h.table.2.2.le) _
theorem charges : Charges := fun P h => by
  refine ⟨?_, fun K y => ⟨?_, fun H => ⟨hints_of _ _ _ fun j => H (.inr (.inr (.inl j))), hints_of _ _ _ fun j => H (.inr (.inr (.inr j)))⟩⟩⟩
  · rintro (j | j | j | j) x
    exacts [c_range P _, z_range h.sized _, charge_range .., charge_range ..]
  · have a := cost_le P.L1 y.2.2.1 (K.K1.phase (low y.1) y.2.1)
    have b := cost_le P.L2 y.2.2.2 (K.K2.phase (low y.1) (y.first K))
    simp only [Fintype.sum_sum_type, price, seen, State.cost, cCost, zCost, Fintype.sum_prod_type (α₂ := Fin 256)] at a b ⊢
    change _ + P.L2.cost _ (K.K2.phase _ (y.first K)) ≤ _
    linarith
end Vrf.Lattice.Rate
