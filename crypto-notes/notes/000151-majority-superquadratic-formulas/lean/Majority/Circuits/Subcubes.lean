import Majority.Circuits.Spreading
import Majority.Circuits.QuietInput

/-!
# Subcubes on which given nodes are constant

Proposition 16.2. Many variables with disjoint neighbourhoods are quiet at one input just below the threshold, and they
can cross it unnoticed. We work inside a given subcube, so that the proposition can be applied again to its own result.
-/

namespace Majority.Circuits
open Complexity Finset

variable {ι κ : Type}

/-- **Definition 16.1.** The subcube from `lo` to `hi` reaches `a` layers to each side of the layer `k`. -/
def Straddles (k a : ℕ) (lo hi : Finset ι) : Prop := lo ⊆ hi ∧ #lo + a = k ∧ #hi = k + a

theorem exists_straddles {k a : ℕ} {lo hi : Finset ι} (h : lo ⊆ hi) (below : #lo + a ≤ k) (above : k + a ≤ #hi) :
    ∃ lo' hi', lo ⊆ lo' ∧ hi' ⊆ hi ∧ Straddles k a lo' hi' := by
  obtain ⟨hi', h₁, h₂, top⟩ := exists_subsuperset_card_eq h (n := k + a) (by omega) above
  obtain ⟨lo', h₃, h₄, bottom⟩ := exists_subsuperset_card_eq h₁ (n := k - a) (by omega) (by omega)
  exact ⟨lo', hi', h₃, h₂, h₄, by omega, top⟩

/-- **Proposition 16.2,** in a form that covers both of its cases. The subcube has n' layers above the layer `k`, and
between η(c) μ and 2 n' below it. If the gates in `G` change at most c n' times in each of μ + 1 stages, then any
μ nodes are constant on a smaller subcube that straddles the layer `k`. -/
theorem exists_constant_subcube [LinearOrder ι] {C : Circuit ι κ} (binary : C.Over .binary) {G : Finset (Fin C.size)}
    (closed : ∀ j ∈ G, ∀ a, Covered C G (C.arg j a)) {W : Finset (Node C)} (covered : ∀ w ∈ W, Covered C G w)
    {lo hi : Finset ι} {c k n' μ : ℕ} {α : Fin C.size → ℕ} {stage : Finset ι → ℕ}
    (changes : FewChanges G (fun j S => val C (.gate j) (lo ∪ S ∩ hi)) μ α stage) (hc : 0 < c) (hμ : 0 < μ) (hW : #W ≤ μ)
    (positive : ∀ j ∈ G, 1 ≤ α j) (budget : ∑ j ∈ G, α j ≤ c * n')
    (sub : lo ⊆ hi) (top : #hi = k + n') (room : #lo + η c * μ ≤ k) (low : k ≤ #lo + 2 * n') :
    ∃ lo' hi', lo ⊆ lo' ∧ hi' ⊆ hi ∧ Straddles k μ lo' hi' ∧ ∀ w ∈ W, ConstantOn C w lo' hi' := by
  have free := card_sdiff_add_card_eq_card sub
  have few (j) (U : Finset ι) : #{y ∈ U | j ∈ neighbourhood C G c y} ≤ 2 ^ (c + 1) := by
    refine le_trans (card_le_card fun y hy => ?_) (card_near_le C binary (c + 1) (.gate j))
    rw [mem_filter, neighbourhood, mem_filter] at hy
    exact hy.2.2
  obtain ⟨X, hX, Y, hY, new, below, above, quiet, apart⟩ := exists_quiet_input (V := neighbourhood C G c) (U := hi \ lo)
    (k := k - #lo) (n' := n') (fun _ => filter_subset _ _) few
    changes hc hμ (by omega) (le_trans (by simpa using sum_le_sum positive) budget) budget (by omega) (by omega)
  rw [subset_sdiff] at hX hY
  obtain ⟨Y₀, hY₀, most, constant⟩ := exists_unnoticed (X := lo ∪ X) closed (fun y hy => by
    simpa only [Quiet, inter_eq_left.2 hX.1, inter_eq_left.2 (insert_subset (hY.1 hy) hX.1), union_insert] using quiet y hy)
    apart covered
  have bottom := card_union_of_disjoint hX.2.symm
  have top := card_union_of_disjoint ((disjoint_union_left.2 ⟨hY.2.symm, new⟩).mono_right hY₀)
  obtain ⟨lo', hi', lower, upper, straddles⟩ :=
    exists_straddles (k := k) (a := μ) (subset_union_left (s₁ := lo ∪ X) (s₂ := Y₀)) (by omega) (by omega)
  exact ⟨lo', hi', subset_union_left.trans lower, upper.trans (union_subset (union_subset sub hX.1) (hY₀.trans hY.1)), straddles,
    fun w hw => (constant w hw).mono lower upper⟩

/-- Inequality (16.2), with the factor 4c in place of 2c². -/
theorem η_le {c : ℕ} (hc : 0 < c) : 4 * c * η c ≤ 2 ^ (2 ^ (c + 9) * c ^ 2) := by
  have exp : 2 * c ≤ 2 ^ c := Nat.mul_le_pow (by decide) c
  have degree : 2 ^ (c + 1) * (2 ^ (c + 1) * c * (10 * c)) ≤ (2 ^ c) ^ 8 := calc
    _ = 10 * (2 * c) ^ 2 * (2 ^ c) ^ 2 := by ring
    _ ≤ (2 ^ c) ^ 4 * (2 ^ c) ^ 2 * (2 ^ c) ^ 2 := by
      gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ 2 ^ c by omega) 4)
    _ = _ := by ring
  calc 4 * c * η c = 12000 * (2 * c) ^ 4 * historyBound c ^ 3 := by rw [η]; ring
    _ ≤ 2 ^ 14 * (2 ^ c) ^ 4 * (((2 ^ c) ^ 8) ^ (2 ^ (c + 1) * (10 * c))) ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left exp 4))
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left degree _) 3)
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right two_pos ?_
      have h : c ≤ 2 ^ c * c ^ 2 := by nlinarith [Nat.mul_le_mul_right (c ^ 2) (show 1 ≤ 2 ^ c by omega)]
      rw [pow_add, pow_add]
      linarith

end Majority.Circuits
