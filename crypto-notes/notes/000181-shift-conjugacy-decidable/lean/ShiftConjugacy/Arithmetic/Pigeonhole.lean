import Mathlib
/-!
# Uses of the pigeonhole principle

Every bound in this folder comes in the end from one of these.
-/
namespace ShiftConjugacy.Arithmetic
open Finset
variable {σ : Type} [Fintype σ] {m d : ℕ}

/-- Two of the first m^d + 1 integer vectors of a sequence are congruent modulo `m`. -/
theorem exists_congruent (hd : Fintype.card σ ≤ d) (hm : 0 < m) (v : ℕ → σ → ℤ) :
    ∃ i j, i < j ∧ j ≤ m ^ d ∧ ∀ s, (m : ℤ) ∣ v j s - v i s := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (i : Fin (m ^ d + 1)) s => (v i s : ZMod m)) (by
    simpa [Nat.lt_succ_iff] using Nat.pow_le_pow_right hm hd)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  exact ⟨i, j, lt, Nat.le_of_lt_succ j.2, fun s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun e s)⟩

/-- **Dirichlet's theorem.** A small multiple of any vector is within 1/m of an integer vector. -/
theorem dirichlet (hd : Fintype.card σ ≤ d) (hm : 0 < m) (c : σ → ℚ) :
    ∃ (j : ℕ) (z : σ → ℤ), 0 < j ∧ j ≤ m ^ d ∧ ∀ s, m * |j * c s - z s| < 1 := by
  obtain ⟨i, j, lt, le, h⟩ := exists_congruent hd hm fun i s => ⌊m * i * c s⌋
  choose z hz using h
  refine ⟨j - i, z, by omega, by omega, fun s => ?_⟩
  have e : (⌊m * j * c s⌋ - ⌊m * i * c s⌋ : ℚ) = m * z s := by exact_mod_cast hz s
  rw [← Nat.abs_cast m, ← abs_mul, abs_lt, Nat.cast_sub lt.le]
  constructor <;> linarith [Int.floor_le (m * j * c s), Int.lt_floor_add_one (m * j * c s),
    Int.floor_le (m * i * c s), Int.lt_floor_add_one (m * i * c s)]

/-- An increasing sequence of sets pauses within `K` steps, if among any `K + 1` elements there are two that the sets do
not tell apart. -/
theorem exists_stable {α : Type} {S : ℕ → Set α} (mono : Monotone S) {K : ℕ}
    (alike : ∀ x : Fin (K + 1) → α, (∀ k : Fin (K + 1), x k ∈ S (k + 1)) → ∃ i j, i ≠ j ∧ ∀ k, x i ∈ S k ↔ x j ∈ S k) :
    ∃ k ≤ K, S (k + 1) ⊆ S k := by
  by_contra! grows
  choose x new old using fun k : Fin (K + 1) => Set.not_subset.1 (grows k (Nat.le_of_lt_succ k.2))
  obtain ⟨i, j, ne, h⟩ := alike x new
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact old j ((h j).1 (mono (Nat.succ_le_of_lt lt) (new i)))
  · exact old i ((h i).2 (mono (Nat.succ_le_of_lt lt) (new j)))

/-- For finitely many positive numbers there is a moderate K for which "at most K times as large" is transitive. Keep
squaring K until the relation stops growing. -/
theorem exists_threshold (hd : Fintype.card σ ≤ d) (hm : 0 < m) {s : σ → ℝ} (pos : ∀ i, 0 < s i) :
    ∃ K : ℕ, m ≤ K ∧ K ≤ m ^ 2 ^ (d * d) ∧ ∀ i j k, s i ≤ K * s j → s j ≤ K * s k → s i ≤ K * s k := by
  have le {t t' : ℕ} (h : t ≤ t') : m ^ 2 ^ t ≤ m ^ 2 ^ t' := Nat.pow_le_pow_right hm (Nat.pow_le_pow_right two_pos h)
  obtain ⟨t, ht, stable⟩ := exists_stable (S := fun t => {p : σ × σ | s p.1 ≤ (m ^ 2 ^ t : ℕ) * s p.2}) (K := d * d)
    (fun t t' h p hp => le_trans (α := ℝ) hp (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le h)) (pos _).le))
    fun x _ => by
      obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by
        simpa [Nat.lt_succ_iff] using Nat.mul_le_mul hd hd)
      exact ⟨i, j, ne, fun k => by rw [e]⟩
  refine ⟨m ^ 2 ^ t, by simpa using le t.zero_le, le ht, fun i j k hij hjk => @stable (i, k) ?_⟩
  show s i ≤ (m ^ 2 ^ (t + 1) : ℕ) * s k
  rw [pow_succ, pow_mul, sq, Nat.cast_mul, mul_assoc]
  exact hij.trans (mul_le_mul_of_nonneg_left hjk (Nat.cast_nonneg _))

end ShiftConjugacy.Arithmetic
