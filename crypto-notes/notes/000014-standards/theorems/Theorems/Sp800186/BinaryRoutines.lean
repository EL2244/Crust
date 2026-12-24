import Standards.Sp800186
import Theorems.Basic
import Theorems.Curve.BinaryCount
import Theorems.Domain

/-! E.1, E.2, E.4 for binary fields, and D.2.2. -/
namespace Standards.Sp800186
variable {m : ℕ} {r : BitVec m} [Fact (Irreducible (modulus r))]

theorem binarySqrt_sq (x : GF2 m r) : binarySqrt x ^ 2 = x := GF2.sq_pow x

theorem eq_binarySqrt {x y : GF2 m r} (h : y ^ 2 = x) : y = binarySqrt x := by
  have : (y + binarySqrt x) ^ 2 = 0 := by have := binarySqrt_sq x; grind
  grind

theorem conjugates_eq (w : GF2 m r) : conjugates w = (List.range m).map fun i => w ^ 2 ^ i := by
  have := GF2.pos r
  refine List.ext_getElem (by simp [conjugates]; omega) fun i h _ => ?_
  have (i : ℕ) : (List.range i).foldl (fun x _ => x ^ 2) w = w ^ 2 ^ i := by
    induction i <;> simp [List.range_succ, *, pow_succ 2, pow_mul]
  simp only [conjugates, List.length_scanl, List.length_range] at h
  simp only [conjugates, List.getElem_scanl, List.take_range, List.getElem_map, List.getElem_range]
  rw [min_eq_left (by omega), this]

theorem Tr_eq (w : GF2 m r) : Tr w = ∑ i ∈ Finset.range m, w ^ 2 ^ i := by
  rw [Tr, conjugates_eq, ← List.sum_eq_foldl]; rfl

theorem Hf_eq (w : GF2 m r) : Hf w = ∑ i ∈ Finset.range m with i % 2 = 0, w ^ 2 ^ i := by
  have (f : ℕ → GF2 m r) (k : ℕ) : ((List.range k).map f).zipIdx.foldl (fun s (x, i) => if i % 2 = 0 then s + x else s) 0 =
      ∑ i ∈ Finset.range k, if i % 2 = 0 then f i else 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append, ih, Finset.sum_range_succ]
      simp; split <;> simp
  rw [Hf, conjugates_eq, this, Finset.sum_filter]

theorem Tr_eq_zero_or_one (w : GF2 m r) : Tr w = 0 ∨ Tr w = 1 := Tr_eq w ▸ GF2.trace_eq w

theorem solveQuadratic_eq_none_iff (odd : m % 2 = 1) (w : GF2 m r) :
    solveQuadratic w odd = none ↔ ¬∃ α, α ^ 2 + α = w := by
  rw [GF2.exists_sq_add_iff odd, GF2.trace, ← Tr_eq, solveQuadratic]
  rcases Tr_eq_zero_or_one w with h | h <;> simp [h]

theorem solveQuadratic_sound {odd : m % 2 = 1} {w α : GF2 m r} (h : solveQuadratic w odd = some α) : α ^ 2 + α = w := by
  simp only [solveQuadratic, Option.ite_none_left_eq_some, Option.some.injEq] at h
  have := GF2.halfTrace_sq_add odd w
  rwa [GF2.halfTrace, ← Hf_eq, h.2, GF2.trace, ← Tr_eq, (Tr_eq_zero_or_one w).resolve_right h.1, add_zero] at this

theorem inverse_binary {odd} (x : GF2 m r) (hm : 1 < m) : inverse (K := .binary m r odd) x = x⁻¹ := by
  have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm
  change x ^ (2 ^ m - 2) = x⁻¹
  rcases eq_or_ne x 0 with rfl | h
  · rw [zero_pow (by omega), inv_zero]
  · refine mul_left_cancel₀ (pow_ne_zero 2 h) ?_
    rw [← pow_add, Nat.add_sub_cancel' (by omega), GF2.pow_card]; field_simp

theorem decompressBinary_eq_some_iff (B : BinaryWeierstrass (GF2 m r)) (odd : m % 2 = 1) (C) (P) :
    decompressBinary B C odd = some P ↔ B.OnCurve P ∧ compressBinary P = C := by
  rcases C with _ | ⟨x, t⟩
  · rcases P with _ | P <;> simp [decompressBinary, compressBinary, BinaryWeierstrass.OnCurve]
    split <;> simp
  have flip (α : GF2 m r) : (α + 1).val mod 2 ≠ α.val mod 2 := by
    have := GF2.val_add_one α; rw [Ne, Fin.ext_iff, val_mod, val_mod]; omega
  by_cases hx : x = 0
  · subst hx
    have := binarySqrt_sq B.b; have := @eq_binarySqrt _ _ _ B.b
    rcases P with _ | ⟨x, y⟩ <;> simp [decompressBinary, compressBinary, BinaryWeierstrass.OnCurve]
    grind
  have step (α : GF2 m r) : (do
      let mut α := α
      if t ≠ α.val mod 2 then α := α + 1
      return some (x, α * x) : Option _) = some (some (x, (if t = α.val mod 2 then α else α + 1) * x)) := by
    by_cases h : t = α.val mod 2 <;> simp [h]
  simp only [decompressBinary, hx, ite_false, step]
  rcases P with _ | ⟨x', y⟩
  · simp [compressBinary, Option.bind_eq_some_iff]
  constructor
  · intro h
    obtain ⟨α, hα, e⟩ := Option.bind_eq_some_iff.1 h
    cases e
    have := solveQuadratic_sound hα; have := flip α
    simp only [B.onCurve_div hx, compressBinary, hx, ite_false, mul_div_cancel_right₀ _ hx]
    split <;> grind
  · rintro ⟨h, e⟩
    obtain rfl : x' = x := by simp only [compressBinary] at e; split at e <;> cases e <;> rfl
    rw [B.onCurve_div hx] at h
    simp only [compressBinary, hx, ite_false, Option.some.injEq, Prod.mk.injEq, true_and] at e
    obtain ⟨α, hα⟩ := Option.ne_none_iff_exists'.1 (mt (solveQuadratic_eq_none_iff odd _).1 (not_not.2 ⟨_, h⟩))
    have := solveQuadratic_sound hα; have := flip α
    have : (y / x' + α) * (y / x' + α + 1) = 0 := by grind
    have : y / x' = α ∨ y / x' = α + 1 := by grind
    rw [hα, ← div_mul_cancel₀ y hx, Option.bind_eq_bind, Option.bind_some, ← e]
    grind

theorem decompressBinary_compressBinary (B : BinaryWeierstrass (GF2 m r)) (odd : m % 2 = 1) {P} (h : B.OnCurve P) :
    decompressBinary B (compressBinary P) odd = some P := (decompressBinary_eq_some_iff ..).2 ⟨h, rfl⟩

end Standards.Sp800186
