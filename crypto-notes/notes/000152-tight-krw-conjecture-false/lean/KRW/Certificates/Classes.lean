import KRW.Certificates.Completeness
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.Classes.Advice
import Shared.LinearAlgebra.Growth

/-! # From certificates to complexity classes -/

noncomputable section

namespace KRW

open Complexity Filter

/-- At length `N`, a language in `NP` is certifiable in depth `O(log N)`. -/
theorem certifiable_of_mem_NP {A : Lang} (hA : A ∈ NP) :
    ∃ c : ℕ, ∀ N j : ℕ, 1 ≤ j → N ≤ 2 ^ j → Certifiable (c * j) fun x : Fin N → Bool => List.ofFn x ∈ A := by
  obtain ⟨c, hc⟩ := mem_withAdvice_NP_iff.1 (subset_withAdvice hA)
  refine ⟨5 * c + 33, fun N j hj hN => ?_⟩
  obtain ⟨w, short, V, circuit, hV⟩ := hc N
  have small : poly c N ≤ 2 ^ (j * c + j) := calc
    poly c N ≤ 2 ^ (j * c) + 2 ^ (j * c) := Nat.add_le_add (pow_mul 2 j c ▸ Nat.pow_le_pow_left hN c)
      ((Nat.le_mul_of_pos_left c hj).trans Nat.lt_two_pow_self.le)
    _ ≤ _ := by rw [← mul_two, ← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega)
  have one : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact ((certifiable_of_circuit (circuit.mono small)
    (by simpa using hN.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left j (j * c)))) (short.trans small)).mono
      (by push_cast; linarith)).congr fun x => (hV x).symm

/-- If negation turns depth `k` into depth `f k`, then a language in `coNP` is certifiable in depth `f (O(log N))`. -/
theorem certifiable_of_mem_coNP {f : ℕ → ℝ} (h : ∀ᶠ k : ℕ in atTop, Complementable k (f k)) {A : Lang} (hA : A ∈ coNP) :
    ∃ c : ℕ, ∀ N : ℕ, Certifiable (f (c * (Nat.log 2 N + 1))) fun x : Fin N → Bool => List.ofFn x ∈ A := by
  obtain ⟨k₀, large⟩ := eventually_atTop.1 h
  obtain ⟨c, hc⟩ := certifiable_of_mem_NP (A := Aᶜ) hA
  refine ⟨c + k₀ + 1, fun N => ?_⟩
  have hN := (Nat.lt_pow_succ_log_self one_lt_two N).le
  refine (large _ (by nlinarith [Nat.zero_le ((c + k₀ + 1) * Nat.log 2 N)]) N _
    (lg_le_natCast_iff.2 (hN.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
    ((hc N _ (Nat.succ_pos _) hN).mono ?_)).congr fun _ => not_not
  exact_mod_cast Nat.mul_le_mul_right _ (by omega)

theorem coNP_subset_of_complementable {K : ℝ} (h : ∀ᶠ k : ℕ in atTop, Complementable k (K * k)) : coNP ⊆ withAdvice NP := by
  intro A hA
  obtain ⟨c, hc⟩ := certifiable_of_mem_coNP h hA
  obtain ⟨e, he⟩ := Shared.PolyBounded.const_pow (f := fun N => ⌈K⌉₊ * (c * (Nat.log 2 N + 1))) 2 (⌈K⌉₊ * c)
    fun _ => (mul_assoc _ _ _).ge
  refine mem_withAdvice_NP_iff.2 ⟨e, fun N => ?_⟩
  obtain ⟨w, short, V, circuit, hV⟩ := Certifiable.exists_circuit (k := ⌈K⌉₊ * (c * (Nat.log 2 N + 1))) ((hc N).mono (by
    rw [Nat.cast_mul ⌈K⌉₊]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg _)))
  exact ⟨w, short.trans (he N), V, circuit.mono (he N), hV⟩

theorem circuits_of_complementable {K a : ℝ} (ha : 1 ≤ a) (h : ∀ᶠ k : ℕ in atTop, Complementable k (K * (k : ℝ) ^ a)) :
    ∀ A ∈ coNP, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ (w s : ℕ) (V : BoolFn (Fin N ⊕ Fin w)), InSize .binary V s ∧
      lg s ≤ C * lg N ^ a ∧ ∀ x, List.ofFn x ∈ A ↔ ∃ y, V (Sum.elim x y) := by
  intro A hA
  obtain ⟨c, hc⟩ := certifiable_of_mem_coNP h hA
  refine ⟨|K| * (c * 2) ^ a + 1, (eventually_le_lg 1).mono fun N one => ?_⟩
  have log : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * lg N := by
    have : Nat.log 2 N ≤ lg N := Real.natLog_two_le_logb N
    push_cast
    linarith
  have bound : K * ((c * (Nat.log 2 N + 1) : ℕ) : ℝ) ^ a ≤ |K| * (c * 2) ^ a * lg N ^ a := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (lg_nonneg N), Nat.cast_mul, mul_assoc]
    exact mul_le_mul (le_abs_self K) (Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)) (by positivity) (abs_nonneg K)
  obtain ⟨w, -, V, cheap, hV⟩ := ((hc N).mono (bound.trans (Nat.le_ceil _))).exists_short
  obtain ⟨W, circuit, hW⟩ :=
    (cheap.comp_proj fun z : Fin N ⊕ Fin w → Bool => (fun i => z (.inl i), fun j => z (.inr j))).exists_circuit
  refine ⟨w, _, W, circuit.inSize, ?_, fun x => (hV x).trans (exists_congr fun y => (hW (Sum.elim x y)).symm)⟩
  rw [lg_two_pow]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ |K| * (c * 2) ^ a * lg N ^ a by positivity),
    Real.one_le_rpow one (zero_le_one.trans ha)]

end KRW
