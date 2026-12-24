import SatTimeSpace.Background.Nondeterminism.Paths
import SatTimeSpace.Background.PolynomialTime.Closure
/-!
# Subroutines

A subroutine is called on data that are polynomial in the size of the input. So its factor q^O(1) is
one for the caller too, and so is the range in which the supposed algorithm has to be correct.
-/
namespace SatTimeSpace

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ] {ok : α → ℕ → Prop} {P Q : α → Prop} {n m : α → ℚ}

/-! ## To and from programs -/

theorem NTime.of_program (e : Code) (K : ℕ) {T U : α → ℕ} (hT : Poly T) (hU : Poly U)
    (accepts : ∀ x (N : ℕ), n x ≤ (N : ℚ) → (∀ j ≤ K * (N + lg x), ok x j) →
      e.Accepts (enc x) (P x) (2 ^ N * T x + U x)) : NTime ok P n := by
  obtain ⟨K', factor⟩ := (hT.add hU).lg
  refine ⟨e, K + K', fun x N time correct => ?_⟩
  have fast : 2 ^ N * T x + U x ≤ 2 ^ (N + (K + K') * lg x) := calc
    _ ≤ 2 ^ N * (T x + U x) := by
      rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos N)) _
    _ ≤ 2 ^ N * 2 ^ (K' * lg x) := Nat.mul_le_mul_left _ (factor x).le
    _ ≤ _ := by rw [← Nat.pow_add, Nat.add_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨complete, sound⟩ :=
    (accepts x N time fun j hj => correct j (by rw [Nat.add_mul]; omega)).mono fast
  exact ⟨complete, sound⟩

/-- A nondeterministic subroutine, on arguments `y` of size at most `B x`. -/
theorem NTime.exists_program {ok : β → ℕ → Prop} {P : β → Prop} {n : β → ℚ} (h : NTime ok P n)
    {B : α → ℕ} (hB : Poly B) :
    ∃ (e : Code) (K : ℕ) (T : α → ℕ), Poly T ∧ ∀ (x : α) (y : β) (N : ℕ), sz y ≤ B x →
      n y ≤ (N : ℚ) → (∀ j ≤ K * (N + lg x), ok y j) → e.Accepts (enc y) (P y) (2 ^ N * T x) := by
  obtain ⟨e, K, accepts⟩ := h
  obtain ⟨K', proportional⟩ := Poly.lg_le (β := β) hB
  refine ⟨e, K * (K' + 1), _, Poly.two_pow_lg (K * K'), fun x y N short time correct => ?_⟩
  have logarithm := proportional x y short
  obtain ⟨complete, sound⟩ := accepts y N time fun j hj => correct j <| hj.trans <| by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.succ_mul, Nat.mul_add]; omega)
  refine Code.Accepts.mono ⟨complete, sound⟩ ?_
  rw [← Nat.pow_add, Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left _ logarithm) _)

/-- A deterministic subroutine, on arguments `y` of size at most `B x`. -/
theorem PolyTime.exists_program {f : β → γ} (hf : PolyTime f) {B : α → ℕ} (hB : Poly B) :
    ∃ (e : Code) (T : α → ℕ), Poly T ∧ ∀ x y, sz y ≤ B x → e.Computes (enc y) (enc (f y)) (T x) := by
  obtain ⟨e, t, det, time, -, runs⟩ := hf
  obtain ⟨T, hT, quick⟩ := time.uniformly hB
  exact ⟨e, T, hT, fun x y short => ⟨⟨t y, quick x y short, runs y⟩, (runs y).unique det⟩⟩

/-- The proviso of a machine with two subroutines covers both of theirs. -/
theorem split_proviso {p : ℕ → Prop} {K K' a : ℕ} (h : ∀ j ≤ (K + K') * a, p j) :
    (∀ j ≤ K * a, p j) ∧ ∀ j ≤ K' * a, p j := by
  rw [Nat.add_mul] at h
  exact ⟨fun j _ => h j (by omega), fun j _ => h j (by omega)⟩

namespace NTime

/-! ## The same machine, described differently -/

/-- More time may be allowed, or a factor q^O(1) less. -/
theorem mono (h : NTime ok P n) (more : n ≼ m) : NTime ok P m := by
  obtain ⟨e, K, T, hT, accepts⟩ := h.exists_program (Poly.sz (α := α))
  obtain ⟨K', more⟩ := more
  refine of_program e (K * (K' + 1)) ((Poly.two_pow_lg K').mul hT) (Poly.const (c := 0))
    fun x N time correct => ?_
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  refine accepts x x (N + K' * lg x) le_rfl ?_ fun j hj => correct j (hj.trans ?_)
  · push_cast
    linarith [more x]
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [Nat.succ_mul, Nat.mul_add]; omega)

/-- The exponent matters only through the natural numbers above it. -/
theorem round (h : NTime ok P n) (above : ∀ x (N : ℕ), m x ≤ (N : ℚ) → n x ≤ (N : ℚ)) :
    NTime ok P m :=
  let ⟨e, K, accepts⟩ := h
  ⟨e, K, fun x N time => accepts x N (above x N time)⟩

/-- The proviso may be strengthened. -/
theorem weaken {ok' : α → ℕ → Prop} (h : NTime ok P n) (stronger : ∀ x j, ok' x j → ok x j) :
    NTime ok' P n :=
  let ⟨e, K, accepts⟩ := h
  ⟨e, K, fun x N time correct => accepts x N time fun j hj => stronger x j (correct j hj)⟩

/-- The property may be replaced by one that is equivalent under the proviso. -/
protected theorem congr (h : NTime ok P n) (K : ℕ)
    (same : ∀ x (N : ℕ), n x ≤ (N : ℚ) → (∀ j ≤ K * (N + lg x), ok x j) → (Q x ↔ P x)) :
    NTime ok Q n := by
  obtain ⟨e, K', T, hT, accepts⟩ := h.exists_program (Poly.sz (α := α))
  refine of_program e (K + K') hT (Poly.const (c := 0)) fun x N time correct => ?_
  obtain ⟨forProperty, forMachine⟩ := split_proviso correct
  exact (accepts x x N le_rfl time forMachine).iff (same x N time forProperty)

theorem iff (h : NTime ok P n) (same : ∀ x, Q x ↔ P x) : NTime ok Q n :=
  h.congr 0 fun x _ _ _ => same x

/-! ## A call -/

/-- The machine is run on an input that is computed in polynomial time. -/
theorem comp (h : NTime ok P n) {φ : β → α} (hφ : PolyTime φ) :
    NTime (fun y => ok (φ y)) (fun y => P (φ y)) (fun y => n (φ y)) := by
  obtain ⟨e, K, T, hT, accepts⟩ := h.exists_program hφ.poly
  obtain ⟨argument, U, hU, computes⟩ := hφ.exists_program (Poly.sz (α := β))
  refine of_program (.comp e argument) K hT (hU.add (Poly.const (c := 1))) fun x N time correct => ?_
  exact ((accepts x (φ x) N le_rfl time correct).after (computes x x le_rfl)).mono
    (by omega)

end NTime
end SatTimeSpace
