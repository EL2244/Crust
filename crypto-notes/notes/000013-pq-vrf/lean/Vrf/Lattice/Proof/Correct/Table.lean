import Vrf.Lattice.Proof.Correct.Plan
/-! Reading and writing one symbol. -/
namespace Vrf.Lattice.Coding
open Table

theorem below_add_le (f : Table) (s : ℕ) : f.below s + f.getD s 0 ≤ f.sum := by
  induction f generalizing s with
  | nil => simp [below]
  | cons a f ih => cases s with
    | zero => simp [below]
    | succ s => have := ih s; simp [below] at this ⊢; omega
theorem find_eq (f : Table) (s r : ℕ) (h : r < f.getD s 0) : f.find (r + f.below s) = s := by
  induction f generalizing s with
  | nil => simp at h
  | cons a f ih => cases s with
    | zero => simpa [below, find] using h
    | succ s =>
      have := ih s (by simpa using h)
      rw [show below (a :: f) (s + 1) = a + below f s by simp [below], find, if_neg (by omega),
        show r + (a + below f s) - a = r + below f s by omega, this]
theorem find_spec (f : Table) (r : ℕ) (h : r < f.sum) : f.below (f.find r) ≤ r ∧ r < f.below (f.find r) + f.getD (f.find r) 0 := by
  induction f generalizing r with
  | nil => simp at h
  | cons a f ih =>
    by_cases hr : r < a
    · simp [find, hr, below]
    · have := ih (r - a) (by simp at h; omega)
      simp [find, hr, below] at this ⊢; omega
theorem read_write {f : Table} (hf : f.sum = 2 ^ 16) {s : ℕ} (hs : 0 < f.getD s 0) (M : ℕ) : f.read (f.write s M) = (s, M) := by
  have h1 := below_add_le f s; have h2 := Nat.mod_lt M hs
  have e1 : f.write s M % 2 ^ 16 = M % f.getD s 0 + f.below s := by unfold write; omega
  have e2 : f.write s M / 2 ^ 16 = M / f.getD s 0 := by unfold write; omega
  simp only [Table.read, e1, e2, find_eq f s _ h2]
  have := Nat.div_add_mod' M (f.getD s 0)
  exact Prod.ext rfl (by simp only; omega)
theorem write_read {f : Table} (hf : f.sum = 2 ^ 16) (M : ℕ) : f.write (f.read M).1 (f.read M).2 = M := by
  obtain ⟨h1, h2⟩ := find_spec f (M % 2 ^ 16) (by omega)
  simp only [Table.read, write]
  generalize f.find (M % 2 ^ 16) = s at *
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
  have hp : 0 < f.getD s 0 := by omega
  rw [show M / 2 ^ 16 * f.getD s 0 + M % 2 ^ 16 - f.below s = r + M / 2 ^ 16 * f.getD s 0 by omega, Nat.add_mul_div_right _ _ hp,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
theorem read_injective {f : Table} (hf : f.sum = 2 ^ 16) : Function.Injective f.read := fun M M' h => by
  rw [← write_read hf M, h, write_read hf]
theorem writeGrows : WriteGrows := fun f s M hf hs => by
  have h1 := below_add_le f s; have h2 := Nat.mod_lt M hs; have h3 := Nat.div_add_mod' M (f.getD s 0)
  unfold write
  generalize f.getD s 0 = a at *; generalize M / a = u at *; generalize M % a = r at *; generalize f.below s = F at *
  generalize 2 ^ 16 = N at *
  subst h3; rw [hf] at h1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  nlinarith [Nat.zero_le (r * F), Nat.zero_le (r * t), Nat.zero_le (F * F), Nat.zero_le (t * t), Nat.zero_le (F * t), Nat.zero_le (a * t)]

theorem hint_sum {b : ℕ} (hb : b < 32) : (hintTable b).sum = 2 ^ 16 := by revert b; decide
theorem hint_pos {b : ℕ} (hb : b < 32) {s : ℕ} (hs : s < 2) : 0 < (hintTable b).getD s 0 := by revert s; revert b; decide
theorem hint_read_lt {b : ℕ} (hb : b < 32) (M : ℕ) : ((hintTable b).read M).1 < 2 := by
  have := (find_spec (hintTable b) (M % 2 ^ 16) (by have := hint_sum hb; omega))
  by_contra h
  have e : (hintTable b).getD ((hintTable b).find (M % 2 ^ 16)) 0 = 0 := List.getD_eq_default _ _ (not_lt.1 h)
  omega

theorem gauss_pos (ν : ℝ) (C : ℕ) {s : ℕ} (hs : s < 2 * C + 1) : 0 < (gaussTable ν C).getD s 0 := by
  unfold gaussTable
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map]; split_ifs <;> omega
theorem gauss_sum (ν : ℝ) {C : ℕ} (hC : 2 * C + 1 ≤ 2 ^ 16) : (gaussTable ν C).sum = 2 ^ 16 := by
  unfold gaussTable
  extract_lets g f
  have hg : 0 < ∑ k ∈ Finset.range (2 * C + 1), g k := Finset.sum_pos (fun _ _ => Real.exp_pos _) (by simp)
  have hC' : (0 : ℝ) ≤ 2 ^ 16 - 2 * C - 1 := by have : ((2 * C + 1 : ℕ) : ℝ) ≤ (2 ^ 16 : ℕ) := by exact_mod_cast hC
                                                push_cast at this; linarith
  have h : ∑ k ∈ Finset.range (2 * C + 1), f k ≤ 2 ^ 16 := by
    have : ((∑ k ∈ Finset.range (2 * C + 1), f k : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (2 * C + 1),
        (1 + (2 ^ 16 - 2 * C - 1) * g i / ∑ k ∈ Finset.range (2 * C + 1), g k) := by
      push_cast [f]
      exact Finset.sum_le_sum fun i _ => by gcongr; exact Nat.floor_le (by positivity)
    rw [Finset.sum_add_distrib (f := fun _ => (1 : ℝ)), ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hg.ne'] at this
    have : ((∑ k ∈ Finset.range (2 * C + 1), f k : ℕ) : ℝ) ≤ (2 ^ 16 : ℕ) := by simp at this ⊢; linarith
    exact_mod_cast this
  have e (u : ℕ → ℕ) (n : ℕ) : ((List.range n).map u).sum = ∑ k ∈ Finset.range n, u k := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  generalize hN : 2 ^ 16 - ∑ k ∈ Finset.range (2 * C + 1), f k = N
  rw [e, Finset.sum_congr rfl (g := fun i => f i + if i = C then N else 0) fun i _ => by split_ifs <;> rfl,
    Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (by simp; omega)]
  omega
end Vrf.Lattice.Coding
