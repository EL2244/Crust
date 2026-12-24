import Forms.Keccak
import Forms.MlDsa

/-! Reduction modulo `q`, norms and bounds in the library's FIPS 204. -/
namespace Agree.MlDsa
open Standards Standards.Fips204
open MlKem (map_range_eq)

theorem map_eq {α k} {f : Nat → α} {g : Fin k → α} (h : ∀ i : Fin k, f i = g i) :
    (List.range k).map f = (Vector.ofFn g).toList := map_range_eq fun i hi => by simpa using h ⟨i, hi⟩

theorem toList_eq {α k} (v : Vector α k) : v.toList = (List.finRange k).map (v[·]) := List.ext_getElem (by simp) (by simp)

theorem range_eq (n : Nat) : List.range n = (List.finRange n).map (·.val) := List.ext_getElem (by simp) (by simp)

theorem val_cast (x : Int) : ((x mod q).val : Int) = x % 8380417 := by simp only [val_mod, q]; omega
theorem mod_add (x y : Int) : (x + y) mod q = x mod q + y mod q := Fin.ext (by simp only [Fin.val_add, val_mod, q]; omega)
theorem mod_sub (x y : Int) : (x - y) mod q = x mod q - y mod q := Fin.ext (by simp only [Fin.val_sub, val_mod, q]; omega)
theorem mod_neg (x : Int) : (-x) mod q = -(x mod q) := Fin.ext (by simp only [Fin.val_neg', val_mod, q]; omega)
theorem mod_mul (x y : Int) : (x * y) mod q = (x mod q) * (y mod q) :=
  Fin.ext <| Int.natCast_inj.1 <| by
    rw [Fin.val_mul, Int.natCast_emod, Int.natCast_mul, val_cast, val_cast, val_cast, Int.mul_emod]; rfl
theorem mod_val (x : Z q) : (x.val : Int) mod q = x := Fin.ext (by have := x.isLt; simp only [val_mod, q] at *; omega)

theorem getElem_cast (w : R) (j : Nat) (h : j < 256) : w.cast[j] = w[j] mod q := Vector.getElem_map ..
theorem cast_set (w : R) (j : Nat) (h : j < 256) (v) : R.cast (w.set j v) = w.cast.set j (v mod q) := by
  simp [R.cast]

theorem le_norm_iff {S m} [InfinityNorm S] (w : Vector S m) {b : Nat} (h : 0 < b) :
    b ≤ ‖w‖∞ ↔ ∃ x ∈ w.toList, b ≤ ‖x‖∞ := by
  have (l : List S) (a : Nat) : b ≤ (l.map (‖·‖∞)).foldl max a ↔ b ≤ a ∨ ∃ x ∈ l, b ≤ ‖x‖∞ := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih => simp [ih, show b ≤ max a ‖x‖∞ ↔ b ≤ a ∨ b ≤ ‖x‖∞ by omega, or_assoc]
  rw [show ‖w‖∞ = (w.toList.map (‖·‖∞)).foldl max 0 by rw [← Vector.toList_map, Vector.foldl_toList]; rfl, this]
  simp; omega

theorem bits_eq [Fips202.Functions] (a M : Bytes) (n) : H.bits ((BytesToBits a).toList ++ bitsOfBytesLsb M) n = H (a ++ M) n := by
  rw [toList_BytesToBits, ← Keccak.bits_append]; rfl

variable [P : ParameterSet]

theorem bounds_pos : 0 < γ₁ - β ∧ 0 < γ₂ - β ∧ 0 < γ₂ := by
  have := P.range
  have := Nat.mul_le_mul this.1 (show η ≤ 4 by omega)
  simp only [β, q] at *; omega

theorem sigDecode_small (σ : Signature) (i : Fin ℓ) (j : Fin 256) : (sigDecode σ).2.1[i][j].natAbs ≤ 4190208 := by
  simp only [(sigDecode_eq σ).2.1, Fin.getElem_fin, Vector.getElem_ofFn]
  generalize part .. = v
  have := field_lt (bitlen (γ₁ - 1 + γ₁)) v j
  have : γ₁ ≤ 2 ^ 19 ∧ 2 ^ bitlen (γ₁ - 1 + γ₁) ≤ 2 ^ 20 := by
    rcases P.range.2.2.1 with h | h <;> rw [h] <;> decide +kernel
  omega

end Agree.MlDsa
