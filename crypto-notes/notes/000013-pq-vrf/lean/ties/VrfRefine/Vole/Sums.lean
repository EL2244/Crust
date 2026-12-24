import VrfRefine.Vole.Words
/-! # Loops that append, and sums over the bits of words -/
namespace VrfRefine.Vole
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ControlFlow Finset
open Vrf.Math

theorem vget {T : Type} [Inhabited T] (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx, getElem!_pos]
/-- A loop that appends one entry at each turn. -/
theorem append_loop {α : Type} [Inhabited α] (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (Q : ℕ → α → Prop) (b : Usize) (v : alloc.vec.Vec α) (hv : v.val.length + b.val < Usize.max)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') → x.val.length < Usize.max →
      body (it, x) ⦃ r => ∃ y w, Q i.val y ∧ r = .cont (it', w) ∧ w.val = x.val ++ [y] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => r.val.length = v.val.length + b.val ∧ (∀ j < v.val.length, r.val[j]! = v.val[j]!) ∧
      ∀ j < b.val, Q j r.val[v.val.length + j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = v.val.length + k ∧ (∀ j < v.val.length, x.val[j]! = v.val[j]!) ∧
    ∀ j < k, Q j x.val[v.val.length + j]!) _ _ b v (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3⟩
    refine spec_mono (hs i it it' x hi e (by omega)) ?_
    rintro _ ⟨y, w, hy, rfl, hw⟩
    refine ⟨_, rfl, by simp [hw, h1]; omega, fun j hj => by rw [hw, ← h2 j hj]; simp_lists, fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c; rw [hw, ← h1]; simpa using hy
    · have e : w.val[v.val.length + j]! = x.val[v.val.length + j]! := by rw [hw]; simp_lists
      exact e ▸ h3 j (by omega)
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, h⟩

/-- A word as the sum of its powers of X. -/
theorem ofWord_sum {k : ℕ} [Faest.GF.IsField k] {a n : ℕ} (h : a < 2 ^ n) :
    (Gf.ofWord a : Gf k) = ∑ t ∈ range n, bit a t • Gf.ofWord (2 ^ t) := by
  have : poly a = ∑ t ∈ range n, bit a t • poly (2 ^ t) := by
    ext i
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, coeff_poly, bit_two_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_range]
    split
    · rfl
    · exact bit_of_lt h (by omega)
  simp only [← Gf.ev_poly, this, map_sum, map_smul]
/-- A sum of shifted rows, weighed by places. -/
theorem sum_shifted {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (d : ℕ) (f : ℕ → ℕ → ZMod 2) (W : ℕ → M)
    (h : ∀ t < d, ∀ u, d ≤ u → f t u = 0) :
    ∑ j ∈ range (2 * d - 1), (∑ t ∈ range d, if t ≤ j then f t (j - t) else 0) • W j = ∑ t ∈ range d, ∑ u ∈ range d, f t u • W (u + t) := by
  simp only [sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [show 2 * d - 1 = t + (d + (d - 1 - t)) by omega, sum_range_add, sum_range_add,
    sum_eq_zero fun j hj => by rw [if_neg (by have := mem_range.1 hj; omega), zero_smul],
    sum_eq_zero (s := range (d - 1 - t)) fun j _ => by rw [if_pos (by omega), h t ht _ (by omega), zero_smul], zero_add, add_zero]
  exact sum_congr rfl fun u _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left, Nat.add_comm]
theorem sum_low {a c b : ℕ} (h : c < 2 ^ b) {n : ℕ} (l : b ≤ n) : ∑ i ∈ range n, bit a i * bit c i = ∑ i ∈ range b, bit a i * bit c i :=
  (sum_subset (range_mono l) fun i _ hi => by rw [bit_of_lt h (by simpa using hi), mul_zero]).symm
end VrfRefine.Vole
