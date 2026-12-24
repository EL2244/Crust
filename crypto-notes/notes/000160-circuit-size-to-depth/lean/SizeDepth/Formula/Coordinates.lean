import SizeDepth.Formula.Procedure
import SizeDepth.Identity.TensorPower

/-!
# From the tensor power back to bits

The tensor power has a very high dimension, but a formula computes each coordinate separately. A multiplication becomes a sum
over two multi-indices, so its depth is only the logarithm of the dimension (Lemma 7.5). A multi-index is written with `ℓ`
bits for each block, and three summation variables take turns in holding them.
-/

noncomputable section

namespace SizeDepth.Shape

open Complexity Finset Expr
open scoped TensorProduct

variable (S : Shape) {ι : Type}

/-- The entry `v` of the multi-index `J` is `p`. -/
def entryIs (J : Fin 3) (v p : ℕ) : Expr SumVariable ι :=
  prodRange S.ℓ fun l => 1 + const (p.testBit l) + guess (.inr J) (v * S.ℓ + l)

/-- The multi-index `J` has `p` in the place `v`, and zeros elsewhere. -/
def indexIs (J : Fin 3) (v p : ℕ) : Expr SumVariable ι :=
  prodRange S.h fun w => S.entryIs J w ((if w = v then p else 0) % (2 * S.u))

/-- The sum over the multi-index `J`. A string with an entry that is out of range contributes nothing. -/
def sumIndex (J : Fin 3) (a : Expr SumVariable ι) : Expr SumVariable ι :=
  sum (.inr J) (S.h * S.ℓ) ((prodRange S.h fun v => sumRange (2 * S.u) fun p => S.entryIs J v p) * a)

/-- The value of `a` when the first of the three multi-indices is zero. -/
def atZero (a : Expr SumVariable ι) : Expr SumVariable ι := S.sumIndex 0 (S.indexIs 0 0 0 * a)

/-- The structure constant `Γ(J', J'', J)`. -/
def structureConstant (J' J'' J : Fin 3) : Expr SumVariable ι :=
  prodRange S.h fun v =>
    sumRange (2 * S.u) fun p => S.entryIs J' v p *
      sumRange (2 * S.u) fun q => S.entryIs J'' v q *
        sumRange (2 * S.u) fun r => S.entryIs J v r * const (rootBit S.u r (p + q))

/-- The coordinate of a formula over the tensor power, at the multi-index in the variable `J`. -/
def coordinate (J : Fin 3) : Expr Guess (Leaf ι) → Expr SumVariable ι
  | const b => const b * S.indexIs J 0 0
  | var (.inl i) => var i * S.indexIs J 0 0
  | var (.inr (v, p)) => 1 * S.indexIs J v.val p.val
  | guess n j => guess (.inl n) j * S.indexIs J 0 0
  | add a b => coordinate J a + coordinate J b
  | .sum n k a => sum (.inl n) k (coordinate J a)
  | mul a b => S.sumIndex (J + 1) <| S.sumIndex (J + 2) <|
    S.structureConstant (J + 1) (J + 2) J * (coordinate (J + 1) a * coordinate (J + 2) b)

/-! ## Values -/

/-- The values of the leaves on the input `x`. -/
def leafValue (P : Packing S.u) (x : ι → Bool) : Leaf ι → ⨂[F2]^S.h P.F
  | .inl i => ofBit (x i)
  | .inr (v, p) => ⨂ₜ[F2] w, P.β (.ofNat _ (if w.val = v.val then p.val else 0))

/-- An entry of a multi-index in binary. -/
def digits (p : Fin (2 * S.u)) (l : Fin S.ℓ) : Bool := p.val.testBit l

theorem digits_injective : S.digits.Injective := fun p q eq => Fin.ext <| Nat.eq_of_testBit_eq fun l => by
  rcases lt_or_ge l S.ℓ with lt | le
  · exact congrFun eq ⟨l, lt⟩
  · have := S.two_u_le.trans (Nat.pow_le_pow_right two_pos le)
    rw [Nat.testBit_lt_two_pow (p.2.trans_le this), Nat.testBit_lt_two_pow (q.2.trans_le this)]

/-- A multi-index as a string of bits. -/
def written (I : MultiIndex S.u S.h) : List Bool := List.ofFn (concat (.refl _) S.h fun v => S.digits (I v))

section
variable {S} {x : ι → F2} {γ : SumVariable → List Bool} {J : Fin 3} {I : MultiIndex S.u S.h}

theorem eval_entryIs_of_strings {c : Fin S.h → Fin S.ℓ → Bool} (h : γ (.inr J) = List.ofFn (concat (.refl _) S.h c))
    (v : Fin S.h) (p : Fin (2 * S.u)) : (S.entryIs J v p).eval x γ = if c v = S.digits p then 1 else 0 := by
  have agree : ∀ a b, (1 + ofBit a + ofBit b : F2) = 1 ↔ b = a := by decide
  have get (l : Fin S.ℓ) : (γ (.inr J)).getD (v * S.ℓ + l) false = c v l := by rw [h, getD_concat _ _ _ l.2]; simp
  rw [entryIs, eval_prodRange, prod_range]
  exact (F2.prod_eq_ite _ _ (by simp only [eval_add, eval_one, eval_const, eval_guess, get, agree]; simp [funext_iff, digits])).symm

theorem eval_entryIs (h : γ (.inr J) = S.written I) (v : Fin S.h) (p : Fin (2 * S.u)) :
    (S.entryIs J v p).eval x γ = if I v = p then 1 else 0 := by
  simp only [eval_entryIs_of_strings h, S.digits_injective.eq_iff]

theorem eval_indexIs (h : γ (.inr J) = S.written I) (v p : ℕ) :
    (S.indexIs J v p).eval x γ = if (fun w => .ofNat _ (if w.val = v then p else 0)) = I then 1 else 0 := by
  rw [indexIs, eval_prodRange, prod_range]
  refine (prod_congr rfl fun w _ => eval_entryIs h w (.ofNat _ (if w.val = v then p else 0))).trans (F2.prod_eq_ite _ _ ?_).symm
  simp only [funext_iff, eq_comm (a := I _), mem_univ, true_implies, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

theorem eval_sumIndex (a : Expr SumVariable ι) :
    (S.sumIndex J a).eval x γ = ∑ I, a.eval x (Function.update γ (.inr J) (S.written I)) := by
  rw [sumIndex, eval_sum, ← (concat (.refl _) S.h).sum_comp]
  simp only [eval_mul, eval_prodRange, eval_sumRange, prod_range, sum_range, eval_entryIs_of_strings (Function.update_self ..),
    Fintype.prod_sum, Fintype.prod_boole, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => by simp [← funext_iff, written]

theorem eval_atZero (a : Expr SumVariable ι) : (S.atZero a).eval x γ = a.eval x (Function.update γ (.inr 0) (S.written 0)) := by
  simp [atZero, eval_sumIndex, eval_indexIs (Function.update_self ..), Pi.zero_def]

end

/-- The formula `coordinate J a` computes what it should (Lemma 7.3). -/
theorem eval_coordinate (P : Packing S.u) (explicit : P.Explicit) (x : ι → Bool) (a : Expr Guess (Leaf ι))
    {γ : SumVariable → List Bool} {J : Fin 3} {I : MultiIndex S.u S.h} (h : γ (.inr J) = S.written I) :
    (S.coordinate J a).eval (fun i => ofBit (x i)) γ = P.coord I (a.eval (S.leafValue P x) fun n => γ (.inl n)) := by
  have scalar {γ : SumVariable → List Bool} {J I} (h : γ (.inr J) = S.written I) (b : Bool) :
      ofBit b * (S.indexIs J 0 0).eval (fun i => ofBit (x i)) γ = P.coord I (ofBit b : ⨂[F2]^S.h P.F) := by
    cases b <;> simp [eval_indexIs h, P.coord_one, Pi.zero_def]
  induction a generalizing γ J I with
  | const | guess => exact scalar h _
  | var leaf =>
    rcases leaf with i | ⟨v, p⟩
    exacts [scalar h _, (one_mul _).trans ((eval_indexIs h ..).trans (P.coord_basis ..).symm)]
  | add a b ha hb => rw [coordinate, eval_add, ha h, hb h, ← map_add]; rfl
  | sum n k a ha =>
    rw [coordinate, eval_sum, eval_sum, map_sum]
    refine sum_congr rfl fun y _ => (ha (I := I) (by simpa using h)).trans ?_
    congr 2
    exact funext fun n' => by simp [Function.update_apply]
  | mul a b ha hb =>
    obtain ⟨ne₁, ne₂, ne₁₂⟩ : J ≠ J + 1 ∧ J ≠ J + 2 ∧ J + 1 ≠ J + 2 := by clear h; revert J; decide
    simp only [coordinate, eval_sumIndex]
    refine (sum_congr rfl fun I' _ => sum_congr rfl fun I'' _ => ?_).trans (P.coord_mul ..).symm
    generalize eq : Function.update (Function.update γ (.inr (J + 1)) (S.written I')) (.inr (J + 2)) (S.written I'') = γ'
    have h₀ : γ' (.inr J) = S.written I := by simp only [← eq, Function.update_apply, Sum.inr.injEq, ne₁, ne₂, ite_false, h]
    have h₁ : γ' (.inr (J + 1)) = S.written I' := by simp only [← eq, Function.update_apply, Sum.inr.injEq, ne₁₂, ↓reduceIte]
    have h₂ : γ' (.inr (J + 2)) = S.written I'' := by rw [← eq, Function.update_self]
    have rest (n) : γ' (.inl n) = γ (.inl n) := by simp [← eq]
    simp only [eval_mul, ha h₁, hb h₂, rest]
    congr 1
    simp only [structureConstant, eval_prodRange, eval_sumRange, eval_mul, eval_const, prod_range, sum_range, eval_entryIs h₀,
      eval_entryIs h₁, eval_entryIs h₂, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Packing.Γ, explicit.mul]

/-! ## Costs -/

variable {s : ℕ}

theorem cost_entryIs_le (J : Fin 3) (v p : ℕ) : (S.entryIs J v p : Expr SumVariable ι).cost s ≤ 2 * (s * S.ℓ) :=
  (cost_prodRange_le (c := s + s) Nat.lt_two_pow_self.le fun _ _ => by simp).trans (by have := S.three_mul_le s; omega)

theorem cost_indexIs_le (J : Fin 3) (v p : ℕ) : (S.indexIs J v p : Expr SumVariable ι).cost s ≤ s * S.ℓ + 2 * (s * S.ℓ) :=
  cost_prodRange_le S.blocks_le fun _ _ => S.cost_entryIs_le ..

theorem cost_sumIndex_le {a : Expr SumVariable ι} {c : ℕ} (J : Fin 3) (h : a.cost s ≤ c) (large : 4 * (s * S.ℓ) ≤ c) :
    (S.sumIndex J a).cost s ≤ s + S.h * S.ℓ + (s + c) :=
  Nat.add_le_add_left (cost_mul_le ((cost_prodRange_le S.blocks_le fun _ _ => cost_sumRange_le S.two_u_le fun _ _ =>
    S.cost_entryIs_le ..).trans (by omega)) h) _

theorem cost_structureConstant_le (J' J'' J : Fin 3) :
    (S.structureConstant J' J'' J : Expr SumVariable ι).cost s ≤ 7 * (s * S.ℓ) := by
  have select (J v) {f : ℕ → Expr SumVariable ι} {c} (h : ∀ p, (f p).cost s ≤ 2 * (s * S.ℓ) + c) :
      (sumRange (2 * S.u) fun p => S.entryIs J v p * f p).cost s ≤ 2 * (s * S.ℓ) + (c + s * S.ℓ + s) :=
    (cost_sumRange_le S.two_u_le fun p _ => cost_mul_le ((S.cost_entryIs_le ..).trans (Nat.le_add_right ..)) (h p)).trans (by omega)
  exact (cost_prodRange_le S.blocks_le fun v _ => select J' v fun _ => select J'' v fun _ => select J v (c := 0) fun _ =>
    by exact Nat.zero_le _).trans (by have := S.three_mul_le s; omega)

/-- In coordinates, each node costs two multi-indices more. -/
theorem cost_coordinate_le (a : Expr Guess (Leaf ι)) (J : Fin 3) :
    (S.coordinate J a).cost s ≤ a.cost (6 * s + 2 * (S.h * S.ℓ)) + 7 * (s * S.ℓ) := by
  have leaf {a : Expr SumVariable ι} (h : a.cost s = 0) (J v p) : (a * S.indexIs J v p).cost s ≤ 0 + 7 * (s * S.ℓ) :=
    (cost_mul_le (h.trans_le (Nat.zero_le _)) (S.cost_indexIs_le ..)).trans (by have := S.three_mul_le s; omega)
  induction a generalizing J with
  | const | guess => exact leaf rfl ..
  | var i => rcases i with _ | ⟨_, _⟩ <;> exact leaf rfl ..
  | add a b ha hb => have := ha J; have := hb J; rw [coordinate, cost_add, add_eq, cost_add]; omega
  | sum n k a ha => have := ha J; rw [coordinate, cost_sum, cost_sum]; omega
  | mul a b ha hb =>
    have := ha (J + 1); have := hb (J + 2); have := S.cost_structureConstant_le (ι := ι) (s := s) (J + 1) (J + 2) J
    rw [coordinate, mul_eq, cost_mul]
    refine (S.cost_sumIndex_le _ (S.cost_sumIndex_le _
      (c := 2 * s + max (a.cost (6 * s + 2 * (S.h * S.ℓ))) (b.cost (6 * s + 2 * (S.h * S.ℓ))) + 7 * (s * S.ℓ))
      (by rw [cost_mul, cost_mul]; omega) (by omega)) (by omega)).trans (by omega)

end SizeDepth.Shape
