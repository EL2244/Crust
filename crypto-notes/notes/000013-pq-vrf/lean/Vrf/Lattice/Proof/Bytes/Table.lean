import Vrf.Lattice.Statement.Moves
/-! # Tables: sums, the search, reading and writing, and the range of decoded symbols -/
namespace Vrf.Lattice
open Finset

namespace Table
variable (f : Table)
@[simp] theorem below_zero : f.below 0 = 0 := by simp [below]
theorem below_cons (a s : ℕ) : below (a :: f) (s + 1) = a + f.below s := by simp [below]
theorem below_succ (s : ℕ) : f.below (s + 1) = f.below s + f.getD s 0 := by
  induction f generalizing s with
  | nil => simp [below]
  | cons a f ih => cases s with
    | zero => simp [below]
    | succ s => rw [below_cons, below_cons, ih, List.getD_cons_succ, add_assoc]
theorem below_le (s : ℕ) : f.below s ≤ List.sum f := by
  conv_rhs => rw [← List.take_append_drop s f, List.sum_append]
  exact Nat.le_add_right ..
theorem find_spec {r : ℕ} (h : r < List.sum f) :
    f.find r < f.length ∧ f.below (f.find r) ≤ r ∧ r < f.below (f.find r) + f.getD (f.find r) 0 := by
  induction f generalizing r with
  | nil => simp at h
  | cons a f ih =>
    rw [find]
    split_ifs with ha
    · simpa using ha
    · have := ih (r := r - a) (by rw [List.sum_cons] at h; omega)
      rw [below_cons, List.getD_cons_succ, List.length_cons]; omega
theorem find_lt {r : ℕ} (h : r < List.sum f) : f.find r < f.length := (f.find_spec h).1
theorem find_eq {r s : ℕ} (h : f.below s ≤ r) (h' : r < f.below s + f.getD s 0) : f.find r = s := by
  induction f generalizing r s with
  | nil => simp [below] at h'
  | cons a f ih => cases s with
    | zero => rw [find, if_pos (by simpa using h')]
    | succ s =>
      rw [below_cons] at h h'; rw [List.getD_cons_succ] at h'
      rw [find, if_neg (by omega), ih (s := s) (by omega) (by omega)]
theorem read_fst (M : ℕ) : (f.read M).1 = f.find (M % 2 ^ 16) := rfl
theorem read_snd (M : ℕ) : (f.read M).2 = M / 2 ^ 16 * f.getD (f.read M).1 0 + M % 2 ^ 16 - f.below (f.read M).1 := rfl
variable {f} (hf : List.sum f = 2 ^ 16)
include hf
theorem read_lt (M : ℕ) : (f.read M).1 < f.length := f.find_lt (hf ▸ Nat.mod_lt _ (by positivity))
theorem read_pos (M : ℕ) : 0 < f.getD (f.read M).1 0 := by
  have := f.find_spec (r := M % 2 ^ 16) (hf ▸ Nat.mod_lt _ (by positivity)); rw [read_fst]; omega
/-- Reading inverts writing, for a symbol of positive frequency. -/
theorem read_write {s : ℕ} (hs : 0 < f.getD s 0) (M : ℕ) : f.read (f.write s M) = (s, M) := by
  have h1 := f.below_le (s + 1)
  rw [below_succ, hf] at h1
  have h2 := Nat.mod_lt M hs
  have h3 := Nat.div_add_mod M (f.getD s 0)
  have e1 : f.write s M % 2 ^ 16 = M % f.getD s 0 + f.below s := by unfold write; omega
  have e2 : f.write s M / 2 ^ 16 = M / f.getD s 0 := by unfold write; omega
  have e3 : (f.read (f.write s M)).1 = s := by rw [read_fst, e1]; exact f.find_eq (by omega) (by omega)
  refine Prod.ext e3 ?_
  rw [read_snd, e3, e1, e2, mul_comm]; dsimp only; omega
/-- Writing inverts reading. -/
theorem write_read (M : ℕ) : f.write (f.read M).1 (f.read M).2 = M := by
  have h := f.find_spec (r := M % 2 ^ 16) (hf ▸ Nat.mod_lt _ (by positivity))
  rw [← read_fst] at h
  have hs := read_pos hf M
  have e : (f.read M).2 = (M % 2 ^ 16 - f.below (f.read M).1) + f.getD (f.read M).1 0 * (M / 2 ^ 16) := by
    rw [read_snd, mul_comm]; omega
  rw [write, e, Nat.add_mul_div_left _ _ hs, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
end Table

theorem length_gaussTable (ν : ℝ) (C : ℕ) : (gaussTable ν C).length = 2 * C + 1 := by simp [gaussTable]
theorem gaussTable_pos (ν : ℝ) (C : ℕ) : ∀ a ∈ gaussTable ν C, 0 < a := by
  intro a ha
  simp only [gaussTable, List.mem_map] at ha
  obtain ⟨i, -, rfl⟩ := ha
  split_ifs <;> omega
theorem getD_gaussTable_pos (ν : ℝ) {C s : ℕ} (h : s < 2 * C + 1) : 0 < (gaussTable ν C).getD s 0 := by
  rw [List.getD_eq_getElem _ _ (by rwa [length_gaussTable])]; exact gaussTable_pos ν C _ (List.getElem_mem _)
theorem sum_gaussTable (ν : ℝ) {C : ℕ} (hC : 2 * C + 1 ≤ 2 ^ 16) : List.sum (gaussTable ν C) = 2 ^ 16 := by
  unfold gaussTable
  extract_lets g f
  have hS : 0 < ∑ k ∈ range (2 * C + 1), g k := sum_pos (fun _ _ => Real.exp_pos _) (by simp)
  have hN : (0 : ℝ) ≤ 2 ^ 16 - 2 * C - 1 := by
    have : ((2 * C + 1 : ℕ) : ℝ) ≤ (2 ^ 16 : ℕ) := by exact_mod_cast hC
    push_cast at this; linarith
  have hf : ∑ k ∈ range (2 * C + 1), f k ≤ 2 ^ 16 := by
    have : ((∑ k ∈ range (2 * C + 1), f k : ℕ) : ℝ) ≤ (2 ^ 16 : ℕ) := by
      calc ((∑ k ∈ range (2 * C + 1), f k : ℕ) : ℝ)
          ≤ ∑ i ∈ range (2 * C + 1), (1 + (2 ^ 16 - 2 * C - 1) * g i / ∑ k ∈ range (2 * C + 1), g k) := by
            rw [Nat.cast_sum]
            refine sum_le_sum fun i _ => ?_
            have : 0 ≤ g i := (Real.exp_pos _).le
            simp only [f, Nat.cast_add, Nat.cast_one]
            gcongr; exact Nat.floor_le (by positivity)
        _ = (2 ^ 16 : ℕ) := by
            rw [sum_add_distrib, ← sum_div, ← mul_sum, mul_div_cancel_right₀ _ hS.ne']; simp; ring
    exact_mod_cast this
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have e (i : ℕ) : (if i = C then f i + (2 ^ 16 - ∑ k ∈ range (2 * C + 1), f k) else f i) =
      f i + if i = C then 2 ^ 16 - ∑ k ∈ range (2 * C + 1), f k else 0 := by split_ifs <;> rfl
  simp only [e]
  rw [sum_add_distrib, sum_ite_eq', if_pos (by simp; omega)]; omega
theorem length_hintTable (b : ℕ) : (hintTable b).length = 2 := rfl
theorem hintOnes_range (b : ℕ) : hintOnes.getD b 0 < 2 ^ 15 ∧ (b < 32 → 0 < hintOnes.getD b 0) := by
  by_cases h : b < 32
  · revert b; decide
  · rw [List.getD_eq_default _ _ (by simpa [hintOnes] using h)]; simp [h]
theorem sum_hintTable (b : ℕ) : List.sum (hintTable b) = 2 ^ 16 := by
  have := hintOnes_range b; simp only [hintTable, List.sum_cons, List.sum_nil]; omega
theorem getD_hintTable_pos {b s : ℕ} (hb : b < 32) (hs : s < 2) : 0 < (hintTable b).getD s 0 := by
  have := hintOnes_range b
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals simp only [hintTable, List.getD_cons_zero, List.getD_cons_succ]; omega

/-- What each step gives on any state, the whole run gives at each index. -/
theorem inOrder_prop {σ α : Type} {n : ℕ} {f : Fin n → StateM σ α} {p : Fin n → α → Prop} (h : ∀ i s, p i (f i s).1) (s : σ) (i : Fin n) :
    p i ((inOrder n f s).1 i) := by
  induction n generalizing s with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (h 0 s) (fun j => ?_) i
    exact ih (f := fun i => f i.succ) (p := fun i => p i.succ) (fun i => h i.succ) (f 0 s).2 j
theorem eachCoef_prop {σ : Type} {n : ℕ} {f : Fin n → Fin 256 → StateM σ ℤ} {p : Fin n → Fin 256 → ℤ → Prop}
    (h : ∀ i k s, p i k (f i k s).1) (s : σ) (i : Fin n) (k : Fin 256) : p i k ((eachCoef n f s).1 i k) :=
  inOrder_prop (f := fun i => inOrder 256 (f i)) (p := fun i v => ∀ k, p i k (v k)) (fun i s k => inOrder_prop (h i) s k) s i k
theorem abs_read_gaussTable (ν : ℝ) {C : ℕ} (hC : 2 * C + 1 ≤ 2 ^ 16) (M : ℕ) : |(((gaussTable ν C).read M).1 : ℤ) - C| ≤ C := by
  have := Table.read_lt (sum_gaussTable ν hC) M
  rw [length_gaussTable] at this; rw [abs_le]; omega

variable {P : Params} (K : Head P) (body : Common.Bytes)
theorem abs_decode_c (j : Fin P.T) : |(decode P.tables K body).1.1 j| ≤ 8 :=
  inOrder_prop (f := fun _ : Fin P.T => (fun s : ℕ => (s : ℤ) - 8) <$> P.tables.c.read) (p := fun _ a => |a| ≤ 8)
    (fun _ M => abs_read_gaussTable _ (C := 8) (by norm_num) M) (le body) j
theorem abs_decode_z (hP : P.Sized) (i : Fin P.n0) (k : Fin 256) : |(decode P.tables K body).1.2.1 i k| ≤ P.Z :=
  eachCoef_prop (f := fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> P.tables.z.read) (p := fun _ _ a => |a| ≤ P.Z)
    (fun _ _ M => abs_read_gaussTable _ hP.table.2.2.le M) _ i k
theorem sum_tables_c : List.sum P.tables.c = 2 ^ 16 := sum_gaussTable _ (by norm_num)
theorem sum_tables_z (hP : P.Sized) : List.sum P.tables.z = 2 ^ 16 := sum_gaussTable _ hP.table.2.2.le
end Vrf.Lattice
