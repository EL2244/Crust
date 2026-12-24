import ShiftConjugacy.Arithmetic.Weighted
import ShiftConjugacy.Arithmetic.Pigeonhole
/-!
# Successive minima

Minkowski's second theorem, with a crude constant: in a frame of successive minima, a normed lattice is within a bounded
distance of a weighted one. The bound depends only on the dimension, however lopsided the norm is.

Choose a basis of short points. By Dirichlet's theorem, a small multiple of any vector is so near an integer combination
of them that the error is too short to be a point. This bounds both the denominators of the points and the cancellation
between the basis vectors.
-/
namespace ShiftConjugacy.Arithmetic
open Matrix Finset
open scoped Nat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n d : ℕ} {G : NormedLattice ι} {s : Weights ι} {v : ι → ℚ} {k : ι}

/-- The basis vectors are points of norm at most `s`, and none can be exchanged for a point of less than half that
norm. -/
structure IsMinimal (G : NormedLattice ι) (s : Weights ι) : Prop where
  bounded : Bounded 1 (weighted s) G 1
  le : ∀ v ∈ G.points, ∀ k, v k ≠ 0 → s k ≤ 2 * G.norm v

/-- No point other than 0 is very short. -/
theorem Near.discrete (h : Near n standard G 1) (hv : v ∈ G.points) (ne : v ≠ 0) : 1 ≤ n ! * n * G.norm v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have lower := one_le_of_mem_ints (n := n) (by simpa using h.back.mem v hv i) hi
  have upper : |(v i : ℝ)| ≤ n * G.norm v := by
    simpa [Weights.one] using (le_weighted_norm .one _ i).trans (h.back.norm_le v)
  rw [mul_assoc]; exact lower.trans (by gcongr)

/-- In a basis of points with the least total cost, no vector can be exchanged for a cheaper point. -/
theorem exists_cheapest_basis (h : Near n standard G 1) (cost : (ι → ℚ) → ℕ) : ∃ f : Frame ι,
    (∀ j, f.val j ∈ G.points) ∧ ∀ v k, v ᵥ* f.val ∈ G.points → v k ≠ 0 → cost (f.val k) ≤ cost (v ᵥ* f.val) := by
  have some_basis : {b : Matrix ι ι ℚ | b.det ≠ 0 ∧ ∀ j, b j ∈ G.points}.Nonempty := by
    refine ⟨(n ! : ℚ) • 1, ?_, fun j => ?_⟩
    · rw [det_smul, det_one, mul_one]; exact pow_ne_zero _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    · have := h.forth.mem _ (single_mem_weighted _ j); rwa [single_one_vecMul] at this
  obtain ⟨b, ⟨det, mem⟩, least⟩ := (measure fun b : Matrix ι ι ℚ => ∑ j, cost (b j)).wf.has_min _ some_basis
  obtain ⟨f, rfl⟩ := isUnit_iff_det_ne_zero.2 det
  refine ⟨f, mem, fun v k hv ne => not_lt.1 fun cheaper => ?_⟩
  have total : ∑ j, cost (f.val.updateRow k (v ᵥ* f.val) j) < ∑ j, cost (f.val j) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨k, mem_univ _, by rwa [updateRow_self]⟩
    rcases eq_or_ne j k with rfl | ne
    exacts [by rw [updateRow_self]; exact cheaper.le, by rw [updateRow_ne ne]]
  refine least (f.val.updateRow k (v ᵥ* f.val)) ⟨?_, fun j => ?_⟩ total
  · rw [vecMul_eq_sum, det_updateRow_sum]; exact mul_ne_zero ne det
  · rcases eq_or_ne j k with rfl | ne
    exacts [by rwa [updateRow_self], by rw [updateRow_ne ne]; exact mem j]

/-- Take as the cost the length, rounded down to a multiple of the least possible length. -/
theorem exists_isMinimal (h : Near n standard G 1) : ∃ (f : Frame ι) (s : Weights ι), IsMinimal (G.comap f.val) s := by
  obtain ⟨f, mem, cheapest⟩ := exists_cheapest_basis h fun v => ⌊n ! * n * G.norm v⌋₊
  have long (j) := h.discrete (mem j) fun zero =>
    isUnit_iff_det_ne_zero.1 f.isUnit (det_eq_zero_of_row_eq_zero j (congrFun zero))
  let s : Weights ι :=
    ⟨fun j => G.norm (f.val j), fun j => pos_of_mul_pos_right (one_pos.trans_le (long j)) (by positivity)⟩
  refine ⟨f, s, ?_, fun v hv k ne => not_lt.1 fun half => (cheapest v k hv ne).not_gt ?_⟩
  · have rows : Bounded 1 (weighted s) G f.val := bounded_of_rows one_pos (by simp [s]) (by simpa using mem)
    simpa only [Units.mul_inv] using rows.mul (Near.comap G f).back
  have lower := h.discrete (v := v ᵥ* f.val) hv fun zero =>
    ne (congrFun (vecMul_injective_of_isUnit f.isUnit (zero.trans (zero_vecMul _).symm)) k)
  have upper : n ! * n * (2 * G.norm (v ᵥ* f.val)) ≤ n ! * n * G.norm (f.val k) :=
    mul_le_mul_of_nonneg_left half.le (by positivity)
  exact Nat.le_floor (by push_cast; linarith [Nat.floor_le (zero_le_one.trans lower)])

theorem exists_longest (s : Weights ι) (ne : v ≠ 0) : ∃ k, v k ≠ 0 ∧ ∀ j, v j ≠ 0 → s j ≤ s k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  simpa using exists_max_image {j | v j ≠ 0} s ⟨i, by simpa using hi⟩

namespace IsMinimal
variable (h : IsMinimal G s)
include h

theorem norm_le (v : ι → ℚ) : G.norm v ≤ (weighted s).norm v := by simpa using h.bounded.norm_le v

theorem int_mem (z : ι → ℤ) : (fun j => (z j : ℚ)) ∈ G.points := by
  simpa using h.bounded.mem (fun j => z j) fun _ => intCast_mem _ _

variable (hd : Fintype.card ι ≤ d)
include hd

/-- The error of a Dirichlet approximation is short, compared with the longest basis vector that it involves. -/
theorem short (longest : ∀ j, v j ≠ 0 → s j ≤ s k) (small : ∀ j, (4 * d + 1 : ℕ) * |v j| < 1) : 4 * G.norm v ≤ s k := by
  have term (j) : (4 * d + 1 : ℕ) * (|(v j : ℝ)| * s j) ≤ s k := by
    by_cases zero : v j = 0
    · simpa [zero] using (s.pos k).le
    · rw [← mul_assoc]; exact (mul_le_of_le_one_left (s.pos j).le (mod_cast (small j).le)).trans (longest j zero)
  have total := sum_le_sum fun j (_ : j ∈ univ) => term j
  rw [← mul_sum, ← weighted_norm, sum_const, card_univ, nsmul_eq_mul] at total
  replace total := ((mul_le_mul_of_nonneg_left (h.norm_le v) (Nat.cast_nonneg _)).trans total).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd) (s.pos k).le)
  push_cast at total
  exact le_of_mul_le_mul_left (a := (4 * d + 1 : ℝ)) (by linarith [s.pos k]) (by positivity)

/-- The coordinates of a point have a small denominator, since the error of approximation is too short to be a point. -/
theorem denominator (hv : v ∈ G.points) : ∃ t : ℕ, 0 < t ∧ t ≤ (4 * d + 1) ^ d ∧ ∀ j, t * v j ∈ ints := by
  obtain ⟨t, z, pos, le, close⟩ := dirichlet hd (4 * d).succ_pos v
  have exact : (t : ℚ) • v - (fun j => (z j : ℚ)) = 0 := by
    by_contra ne
    obtain ⟨k, ne, longest⟩ := exists_longest s ne
    linarith [h.short hd longest close, s.pos k, h.le _ (sub_mem (G.smul_mem (natCast_mem _ t) hv) (h.int_mem z)) k ne]
  exact ⟨t, pos, le, fun j => mem_ints.2 ⟨z j, (congrFun (sub_eq_zero.1 exact) j).symm⟩⟩

/-- The longest basis vector in a combination cannot be cancelled by the others. -/
theorem longest_le (ne : v k ≠ 0) (longest : ∀ j, v j ≠ 0 → s j ≤ s k) :
    |(v k : ℝ)| * s k ≤ 4 * (4 * d + 1) ^ d * G.norm v := by
  obtain ⟨t, z, pos, le, close⟩ := dirichlet hd (4 * d).succ_pos ((v k)⁻¹ • v)
  have near (j) : |t * ((v k)⁻¹ * v j) - z j| < 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 (4 * d).succ_pos)).trans_lt (close j)
  have support (j) (zero : v j = 0) : z j = 0 :=
    Int.abs_lt_one_iff.1 (by exact_mod_cast (by simpa [zero] using near j : |(z j : ℚ)| < 1))
  -- The multiple of v is within a short error of the point z, which is long because it involves the k-th vector.
  have error := h.short hd (v := (t : ℚ) • (v k)⁻¹ • v - fun j => (z j : ℚ)) (k := k)
    (fun j ne => longest j fun zero => by simp [zero, support j zero] at ne) close
  have point := h.le _ (h.int_mem z) k fun zero => by
    have := near k
    rw [show (z k : ℚ) = 0 from zero, inv_mul_cancel₀ ne, mul_one, sub_zero, Nat.abs_cast] at this
    exact this.not_ge (Nat.one_le_cast.2 pos)
  have triangle := map_sub_le_add G.norm ((t : ℚ) • (v k)⁻¹ • v) ((t : ℚ) • (v k)⁻¹ • v - fun j => (z j : ℚ))
  rw [sub_sub_cancel, G.norm_smul, G.norm_smul, Rat.cast_natCast, Rat.cast_inv, Nat.abs_cast, abs_inv] at triangle
  calc _ ≤ |(v k : ℝ)| * (4 * (t * (|(v k : ℝ)|⁻¹ * G.norm v))) := by gcongr; linarith
    _ = 4 * t * G.norm v := by field_simp
    _ ≤ _ := by gcongr; exact_mod_cast le

/-- So little is lost by cancellation in any combination: take off its `t` terms, the longest first. -/
theorem weighted_le (t : ℕ) (ht : #{j | v j ≠ 0} ≤ t) :
    (weighted s).norm v + G.norm v ≤ (4 * (4 * d + 1) ^ d + 1) ^ t * G.norm v := by
  induction t generalizing v with
  | zero => simp [show v = 0 from funext (by simpa using ht)]
  | succ t ih =>
    rcases eq_or_ne v 0 with rfl | ne
    · simp
    obtain ⟨k, ne, longest⟩ := exists_longest s ne
    have top := h.longest_le hd ne longest
    have rest := ih (v := v - v k • Pi.single k 1) <| by
      refine (card_le_card (t := ({j | v j ≠ 0} : Finset ι).erase k) fun j => ?_).trans ?_
      · by_cases e : j = k <;> simp [e]
      · rw [card_erase_of_mem (by simpa using ne)]; omega
    have length : (weighted s).norm (v k • Pi.single k 1) = |(v k : ℝ)| * s k := by
      rw [(weighted s).norm_smul, weighted_norm_single]
    have triangle := map_add_le_add (weighted s).norm (v - v k • Pi.single k 1) (v k • Pi.single k 1)
    rw [sub_add_cancel] at triangle
    have rest_le : G.norm (v - v k • Pi.single k 1) ≤ (4 * (4 * d + 1) ^ d + 1) * G.norm v := by
      linarith [map_sub_le_add G.norm v (v k • Pi.single k 1), h.norm_le (v k • Pi.single k 1)]
    have one_le : (1 : ℝ) ≤ (4 * (4 * d + 1) ^ d + 1) ^ t := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left rest_le (sub_nonneg.2 one_le)]

end IsMinimal

def minimaBound (d : ℕ) : ℕ := (4 * (4 * d + 1) ^ d + 1) ^ d + (4 * d + 1) ^ d

/-- **Every normed lattice is nearly a weighted one.** -/
theorem exists_weighted_frame (hd : Fintype.card ι ≤ d) (h : Near n standard G 1) :
    ∃ s f, Near (minimaBound d) (weighted s) G f := by
  obtain ⟨f, s, minimal⟩ := exists_isMinimal h
  have pos : 0 < minimaBound d := by unfold minimaBound; positivity
  have back : Bounded (minimaBound d) (G.comap f.val) (weighted s) 1 := by
    refine ⟨pos, fun v => ?_, fun v hv j => ?_⟩ <;> rw [vecMul_one]
    · have := apply_nonneg (G.comap f.val).norm v
      unfold minimaBound; push_cast
      linarith [minimal.weighted_le hd (v := v) d ((card_le_univ _).trans hd),
        show 0 ≤ (4 * d + 1) ^ d * (G.comap f.val).norm v by positivity]
    · obtain ⟨t, pos, le, int⟩ := minimal.denominator hd hv
      exact mul_mem_ints_of_dvd (int j) (Nat.dvd_factorial pos (le.trans (Nat.le_add_left ..)))
  exact ⟨s, f, by simpa using Near.trans (f := 1) ⟨minimal.bounded.mono pos, back⟩ (Near.comap G f)⟩

end ShiftConjugacy.Arithmetic
