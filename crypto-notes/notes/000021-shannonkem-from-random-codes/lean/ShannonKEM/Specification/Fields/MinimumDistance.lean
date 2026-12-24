import ShannonKEM.Specification.Fields.SymbolsAsNumbers
import ShannonKEM.Background.GroupedSums
/-! This file proves the minimum distance of the Reed–Solomon codes in the message code, assuming
that multiplication of symbols has no zero divisors and that the evaluation points are distinct. By
`roots`, a polynomial with `k` coefficients that vanishes at `k` of the points is zero, so two
codewords that agree in `k` inner blocks are equal. The main result, `lin`, shows that the code of
length `L.k + e` is additive and has minimum distance greater than `e`, and it bounds the number of
codewords that vanish outside a given set of inner blocks. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting
variable {κ : Type} {h n p k : ℕ}
/-- A product is additive in the symbol. -/
theorem mul_ad (k x : ℕ) (a b : Symbol h) :
    shiftAndAdd p k x (a + b) = shiftAndAdd p k x a + shiftAndAdd p k x b :=
  element_injective p (by simp only [map_add, element_shiftAndAdd, mul_add])
/-- The value of a polynomial is additive in its coefficients. -/
theorem ev_add (x : ℕ) {k : ℕ} (c c' : Fin k → Symbol h) :
    evalAt p x (fun j => c j + c' j) = evalAt p x c + evalAt p x c' :=
  element_injective p (by simp only [map_add, element_evalAt, add_mul, Finset.sum_add_distrib])
/-- There are no zero divisors modulo X^h + p, where the number `p` stands for the binary polynomial
whose coefficients are its lowest `h` bits. -/
def Whole (h p : ℕ) : Prop := ∀ x (a : Symbol h), 0 < x → x < 2 ^ h → shiftAndAdd p h x a = 0 → a = 0
/-- Without zero divisors, the modulus is prime. -/
theorem Whole.prime (q : Whole h p) (h0 : 0 < h) : Prime (modulus h p) := by
  refine ⟨(modulus_monic p).ne_zero,
    Polynomial.not_isUnit_of_degree_pos _ (by rw [degree_modulus]; exact_mod_cast h0), fun f g => ?_⟩
  simp only [← AdjoinRoot.mk_eq_zero]
  rw [map_mul, ← mk_modByMonic p f, ← mk_modByMonic p g]
  generalize Polynomial.toFn h (f %ₘ _) = a, Polynomial.toFn h (g %ₘ _) = b
  rw [← Numerals.of_val a, ← element_mul, mul_eq_shiftAndAdd]
  simp only [map_eq_zero_iff _ (element_injective p)]
  exact fun zero => (Nat.eq_zero_or_pos (val a)).imp (fun e => by rw [e, of_nil])
    fun pos => q _ b pos (Numerals.val_lt a) zero
/-- A polynomial with `k` coefficients that vanishes at `k` distinct points is zero, by Vandermonde's
determinant. -/
theorem roots (q : Whole h p) {x : Fin n → ℕ} (hn : (∀ i, x i < 2 ^ h) ∧ ∀ i j, x i = x j → i = j) : ∀ {k : ℕ} (c : Fin k → Symbol h) (R : Fin n → Prop), k ≤ cn R → (∀ i, R i → evalAt p (x i) c = 0) → c = fun _ => 0 := by
  intro k c R many vanish
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · exact Subsingleton.elim _ _
  have := AdjoinRoot.isDomain_of_prime (q.prime h0)
  obtain ⟨e⟩ := inj_of_le (α := Fin k) (β := {i // R i}) ((Nat.card_fin k).trans_le many)
  have zero := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (f := fun i => element p (symbolOf (x (e i)))) (v := fun j => element p (c j))
    (fun i j same => e.injective <| Subtype.ext <| hn.2 _ _ <|
      Numerals.of_inj (hn.1 _) (hn.1 _) (element_injective p same))
    fun i => by rw [← element_evalAt, vanish _ (e i).2, map_zero]
  exact funext fun j => element_injective p ((congrFun zero j).trans (map_zero _).symm)
/-- The evaluation points of the `n` inner blocks are distinct numbers below `2 ^ L.h`. -/
def Level.Apart (L : Level) (n : ℕ) : Prop := (∀ i : Fin n, L.point i < 2 ^ L.h) ∧ ∀ i j : Fin n, L.point i = L.point j → i = j
/-- The Reed–Solomon code with `e` blocks to spare is additive and has minimum distance above `e`. At
most `2 ^ (h * (w - e))` of its words vanish outside a given set of `w` blocks. -/
theorem lin (L : Level) {e : ℕ} (q : Whole L.h L.poly) (hn : L.Apart (L.k + e)) : Lin e (L.codeword (n := L.k + e)) where
  add c c' i := ev_add _ c c'
  far c l := roots q hn c (fun i => ¬ L.codeword c i ≠ 0) (by rw [cn_not, Nat.card_fin]; omega) fun i => Classical.not_not.1
  few W := by
    have := cn_le W
    obtain ⟨K, a, b⟩ := Tables.aside (fun i => if W i then 0 else 1) (cn W - e) (by omega)
    have k := Nat.card_le_card_of_injective (α := {c // ∀ i, ¬ W i → L.codeword c i = 0}) (β := {i // ¬ K i} → Symbol L.h) (fun c i => L.codeword c.1 i.1) fun c c' w => Subtype.ext (funext fun j => eq_of (congrFun
      (roots q hn (fun j => c.1 j + c'.1 j) (fun i => ¬ W i ∨ ¬ K i) ?_ fun i m => (ev_add ..).trans (m.elim (fun m => (congrArg₂ (· + ·) (c.2 i m) (c'.2 i m)).trans (add_self _)) fun m => (congrArg (· + _) (congrFun w ⟨i, m⟩)).trans (add_self _))) j))
    · rwa [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
        show Nat.card {i // ¬ K i} = _ from a, ← pow_mul] at k
    · by_cases o : ∃ i, ¬ K i ∧ ¬ W i
      · obtain ⟨i, u, v⟩ := o
        rw [cn_congr (q := fun _ => True) fun j => iff_true_intro (byContradiction fun z => ?_), cn_true]; omega
        have := b i j u (byContradiction fun y => z (.inr y))
        rw [ite_eq_right v, ite_eq_left (byContradiction fun y => z (.inl y))] at this; omega
      · rw [cn_split _ W, cn_congr (q := fun i => ¬ K i) fun i => ⟨fun w => w.2.resolve_left (· w.1), fun w => ⟨byContradiction fun y => o ⟨i, w, y⟩, .inr w⟩⟩, a,
          cn_congr (p := fun i => ¬ W i ∧ (¬ W i ∨ ¬ K i)) (q := fun i => ¬ W i) fun i => ⟨(·.1), fun w => ⟨w, .inl w⟩⟩, cn_not, Nat.card_fin]; omega
end ShannonKEM.ReedSolomon
