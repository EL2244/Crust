import ConcreteGap.HardFunction.InFields
import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# The hard function takes polynomial time

Modulo `X²ᵈ + Xᵈ + 1` we have `X³ᵈ = 1`, so every power of `X` has one or two terms. This gives a formula for the bits of a
product, and the rest is iteration.
-/

noncomputable section
namespace ConcreteGap.HardFunction
open Complexity Finset Modulus

/-- The bit `i` of `Xᵏ`. -/
def powerBit (d k i : ℕ) : F2 :=
  if k % (3 * d) < 2 * d then (if i = k % (3 * d) then 1 else 0)
  else (if i + d = k % (3 * d) then 1 else 0) + if i + 2 * d = k % (3 * d) then 1 else 0

/-- Multiplication, on the bits. -/
def times (d : ℕ) (x y : Fin (2 * d) → F2) : Fin (2 * d) → F2 :=
  fun i => ∑ j, ∑ l, x j * y l * powerBit d (j.val + l.val) i.val

/-- Evaluation of the polynomial that is listed in `x` from the place `start` on, on the bits. -/
def evaluateBits (d n start : ℕ) (x : List F2) (ξ : Fin (2 * d) → F2) : Fin (2 * d) → F2 :=
  fun i => ∑ k : Fin n, ((times d ξ)^[k.val] fun b => x.getD (start + (k.val * (2 * d) + b.val)) 0) i

/-- The bits of a residue. -/
def bitVector (d : ℕ) (a : (cyclotomic d).Residue) : Fin (2 * d) → F2 := fun i => (cyclotomic d).toBits a i

section
variable {d : ℕ} (pos : 0 < d)
include pos

theorem toBits_root_pow (k i : ℕ) : (cyclotomic d).toBits (AdjoinRoot.root _ ^ k) i = powerBit d k i := by
  have low {k : ℕ} (h : k < 2 * d) : (cyclotomic d).toBits (AdjoinRoot.root _ ^ k) i = if i = k then 1 else 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, toBits_mk, (Polynomial.modByMonic_eq_self_iff (monic _)).2, Polynomial.coeff_X_pow]
    rw [degree_poly, Polynomial.degree_X_pow]
    exact_mod_cast h
  have root := (congrArg (AdjoinRoot.mk (cyclotomic d).poly) (poly_cyclotomic pos)).symm.trans AdjoinRoot.mk_self
  simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at root
  generalize AdjoinRoot.root (cyclotomic d).poly = X at low root
  have small := Nat.mod_lt k (show 0 < 3 * d by omega)
  rw [pow_eq_pow_mod k (show X ^ (3 * d) = 1 by linear_combination (X ^ d - 1) * root), powerBit]
  generalize k % (3 * d) = k at small
  rcases lt_or_ge k (2 * d) with h | h
  · rw [ite_eq_left h, low h]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ite_eq_right (by omega), show X ^ (2 * d + j) = X ^ (d + j) + X ^ j by
    linear_combination X ^ j * root - (X ^ (d + j) + X ^ j) * (cyclotomic d).two_eq_zero,
    toBits_add, low (by omega), low (by omega)]
  exact congrArg₂ _ (if_congr (by omega) rfl rfl) (if_congr (by omega) rfl rfl)

theorem bitVector_mul (a b : (cyclotomic d).Residue) : bitVector d (a * b) = times d (bitVector d a) (bitVector d b) := by
  have expand (a : (cyclotomic d).Residue) : a = ∑ j : Fin (2 * d), bitVector d a j • AdjoinRoot.root _ ^ j.val :=
    (ofBits_toBits _ a).symm.trans (sum_range _)
  funext i
  have product : a * b = ∑ j : Fin (2 * d), ∑ l : Fin (2 * d),
      (bitVector d a j * bitVector d b l) • AdjoinRoot.root (cyclotomic d).poly ^ (j.val + l.val) :=
    ((congrArg₂ (· * ·) (expand a) (expand b)).trans (sum_mul_sum _ _ _ _)).trans <|
      sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [pow_add]; exact smul_mul_smul_comm _ _ _ _
  rw [bitVector, product]
  simp only [toBits_sum, toBits_smul, toBits_root_pow pos, times]

theorem bitVector_evaluate (n start : ℕ) (x : List F2) :
    Function.Semiconj (bitVector d) (evaluate (cyclotomic d) n (skip start (bitsOf x))) (evaluateBits d n start x) := fun ξ => by
  have power (a : (cyclotomic d).Residue) (k : ℕ) : bitVector d (a * ξ ^ k) = (times d (bitVector d ξ))^[k] (bitVector d a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ← ih, ← bitVector_mul pos, pow_succ', mul_left_comm]
  funext i
  rw [bitVector, evaluate, toBits_sum, sum_range]
  refine sum_congr rfl fun k _ => (congrFun (power _ k) i).trans (congrFun (congrArg _ (funext fun b => ?_)) i)
  exact (toBits_ofBits _ _ _).trans (ite_eq_left b.2)

end

section
universe u
variable {α : Type u} {e : α → Tree} {d n start k i : α → ℕ} {x : α → List F2}

@[ptime] theorem ptime_powerBit (hd : PTime e d) (hk : PTime e k) (hi : PTime e i) :
    PTime e fun a => powerBit (d a) (k a) (i a) := by
  unfold powerBit
  polytime

@[ptime] theorem ptime_times {v w : ∀ a, Fin (2 * d a) → F2} (hd : PTime e d) (hv : PTime e v) (hw : PTime e w) :
    PTime e fun a => times (d a) (v a) (w a) := by
  unfold times
  polytime

@[ptime] theorem ptime_evaluateBits {ξ : ∀ a, Fin (2 * d a) → F2} (hd : PTime e d) (hn : PTime e n) (hs : PTime e start)
    (hx : PTime e x) (hξ : PTime e ξ) : PTime e fun a => evaluateBits (d a) (n a) (start a) (x a) (ξ a) := by
  unfold evaluateBits
  polytime

theorem ptime_chainBit (pos : ∀ a, 0 < d a) (hk : PTime e k) (hd : PTime e d) (hn : PTime e n) (hx : PTime e x) :
    PTime e fun a => chainBit (k a) (d a) (n a) (bitsOf (x a)) := by
  obtain ⟨u, hu, address⟩ : ∃ u : α → List F2, PTime e u ∧ ∀ a, bitsOf (u a) = (cyclotomic (3 * d a)).toBits
      ((evaluate (cyclotomic (3 * d a)) (n a) (skip (6 * d a) (bitsOf (x a))))^[k a] (ofBits _ (bitsOf (x a)))) := by
    refine ⟨fun a => List.ofFn ((evaluateBits (3 * d a) (n a) (6 * d a) (x a))^[k a] fun i => (x a).getD i.val 0), by polytime,
      fun a => ?_⟩
    have seed : bitVector (3 * d a) (ofBits _ (bitsOf (x a))) = fun i => (x a).getD i.val 0 :=
      funext fun i => (toBits_ofBits _ _ _).trans (ite_eq_left i.2)
    rw [bitsOf_ofFn, ← seed, ← (bitVector_evaluate (Nat.mul_pos three_pos (pos a)) _ _ _).iterate_right]
    funext i
    rcases lt_or_ge i (2 * (3 * d a)) with h | h
    exacts [pad_of_lt _ h, (pad_of_le _ h).trans (toBits_of_le (cyclotomic (3 * d a)) _ h).symm]
  have program : PTime e fun a => ∑ i : Fin (2 * d a),
      evaluateBits (d a) (n a) (6 * d a) (x a) (fun b => (u a).getD b.val 0) i * (u a).getD (2 * d a + i.val) 0 := by polytime
  refine program.congr fun a => ?_
  have third : bitVector (d a) (ofBits _ (bitsOf (u a))) = fun b => (u a).getD b.val 0 :=
    funext fun i => (toBits_ofBits _ _ _).trans (ite_eq_left i.2)
  rw [chainBit, ← address, lastBit, sum_range, ← third, ← bitVector_evaluate (pos a)]
  rfl

end

/-- **The hard function is computable in polynomial time.** -/
theorem polyTime_hardFunction : PolyTime hardFunction := by
  have root : PTime (enc : List F2 → Tree) fun x => 3 ^ Nat.log 9 x.length :=
    PTime.powNat (.const 3) (by ptime) <| (show PTime (enc : List F2 → Tree) fun x => x.length + 1 by ptime).pbound.of_le fun x =>
      (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_log_le_add_one 9 _)
  rw [funext hardFunction_eq]
  exact (ptime_chainBit (fun _ => by positivity) (.const 63) root (by ptime) (by ptime)).polyTime

end ConcreteGap.HardFunction
