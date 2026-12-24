import Foundations.Bits.Field
import Foundations.Math.MvPolyFun
import Foundations.Math.Sizes
import LearningDnf.Equations.Defs

/-! # The count is a sum of values of a polynomial of low degree

Represent each pointer by a unit vector. A lookup is then an inner product, so the degree does not depend on the length of
the pointers. The polynomial is read over a field K of characteristic two. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace LearningDnf.Equations
open Pke Finset

variable {h : ℕ} {K : BinField h}

/-! ## Arithmetic formulas -/

section
variable {σ ι : Type} [Finite σ] [Fintype ι] {P Q : (σ → K) → K} {F : ι → (σ → K) → K} {d e s t n : ℕ}

/-- The number of gates for one operation of the field. -/
def gates (h : ℕ) : ℕ := 2 ^ h * 2 ^ h * (h + h + 2 * h)

/-- P has degree at most d, and is computed with s operations. -/
structure Arithmetic (P : (σ → K) → K) (d s : ℕ) : Prop where
  low : DegLT P (d + 1)
  circuit : HasCirc P (s * gates h)

theorem hasCirc_op (op : K → K → K) (hP : HasCirc P (s * gates h)) (hQ : HasCirc Q (t * gates h)) :
    HasCirc (fun x => op (P x) (Q x)) ((s + t + 1) * gates h) :=
  (HasCirc.comp₂ (HasCirc.table fun p : K × K => op p.1 p.2) hP hQ).mono
    (by simp only [Fintype.card_prod, K.card, len_prod, K.len_eq, gates]; exact le_of_eq (by ring))

theorem Arithmetic.var (i : σ) : Arithmetic (fun x : σ → K => x i) 1 0 := ⟨.var i, IsProj.hasCirc (by fun_prop)⟩

theorem Arithmetic.const (c : K) : Arithmetic (fun _ : σ → K => c) d 0 := ⟨.const c, (IsProj.const c).hasCirc⟩

theorem Arithmetic.mono (hP : Arithmetic P d s) (hd : d ≤ e) (hs : s ≤ t) : Arithmetic P e t :=
  ⟨hP.low.mono (by omega), hP.circuit.mono (Nat.mul_le_mul_right _ hs)⟩

theorem Arithmetic.add (hP : Arithmetic P d s) (hQ : Arithmetic Q d t) : Arithmetic (fun x => P x + Q x) d (s + t + 1) :=
  ⟨hP.low.add hQ.low, hasCirc_op (· + ·) hP.circuit hQ.circuit⟩

theorem Arithmetic.mul (hP : Arithmetic P d s) (hQ : Arithmetic Q e t) : Arithmetic (fun x => P x * Q x) (d + e) (s + t + 1) :=
  ⟨hP.low.mul hQ.low, hasCirc_op (· * ·) hP.circuit hQ.circuit⟩

theorem Arithmetic.sum (few : Fintype.card ι ≤ n) (hF : ∀ i, Arithmetic (F i) d s) :
    Arithmetic (fun x => ∑ i, F i x) d (n * (s + 1)) := by
  classical
  suffices ∀ T : Finset ι, Arithmetic (fun x => ∑ i ∈ T, F i x) d (#T * (s + 1)) from
    (this univ).mono le_rfl (Nat.mul_le_mul_right _ few)
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using Arithmetic.const (σ := σ) (d := d) (0 : K)
  | insert i T new ih =>
    simp only [sum_insert new, card_insert_of_notMem new]
    exact ((hF i).add ih).mono le_rfl (le_of_eq (by ring))

theorem Arithmetic.prod (few : Fintype.card ι ≤ n) (hF : ∀ i, Arithmetic (F i) d s) :
    Arithmetic (fun x => ∏ i, F i x) (n * d) (n * (s + 1)) := by
  classical
  suffices ∀ T : Finset ι, Arithmetic (fun x => ∏ i ∈ T, F i x) (#T * d) (#T * (s + 1)) from
    (this univ).mono (Nat.mul_le_mul_right _ few) (Nat.mul_le_mul_right _ few)
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using Arithmetic.const (σ := σ) (d := 0) (1 : K)
  | insert i T new ih =>
    simp only [prod_insert new, card_insert_of_notMem new]
    exact ((hF i).mul ih).mono (le_of_eq (by ring)) (le_of_eq (by ring))

end

/-! ## The polynomial -/

variable (I I' W : Type) (k : ℕ) (D : Type) [Fintype I] [Fintype I'] [Fintype W] [Fintype D]

/-- The variables: coefficients, entries of the tables, weights, and the entries of the k unit vectors. -/
abbrev Variable : Type := (((I × I' × W) ⊕ (I × I' × W) × Fin k × D) ⊕ Fin k × D) ⊕ Fin k × D

def polynomial (x : Variable I I' W k D → K) : K :=
  (∏ i, (∏ i', (∑ w, x (.inl (.inl (.inl (i, i', w)))) *
      ∏ a, ∑ v, x (.inl (.inl (.inr ((i, i', w), a, v)))) * x (.inr (a, v)) + 1) + 1)) *
    ∏ a, ∑ v, x (.inl (.inr (a, v))) * x (.inr (a, v))

variable {I I' W k D}

/-- With at most n unknowns, clauses and equations in a clause, the degree is O(n³). -/
theorem polynomial_is_cheap {n y : ℕ} (two : 2 ≤ y) (hk : k ≤ n) (hI : Fintype.card I ≤ n) (hI' : Fintype.card I' ≤ n)
    (hn : n ≤ y) (hW : Fintype.card W ≤ y) (hD : Fintype.card D ≤ y) (field : 2 ^ h ≤ y) :
    DegLT (polynomial (K := K) I I' W k D) (n * (n * (1 + n * 2)) + n * 2 + 1) ∧
      HasCirc (polynomial (K := K) I I' W k D) (y ^ 20) := by
  have lookups (table : Fin k → D → Variable I I' W k D) := Arithmetic.prod (K := K) ((Fintype.card_fin k).trans_le hk) fun a =>
    .sum hD fun v => .mul (.var (table a v)) (.var (.inr (a, v)))
  have all : Arithmetic (polynomial (K := K) I I' W k D) _ _ := .mul
    (.prod hI fun i => .add (.prod hI' fun i' => .add (.sum hW fun w =>
      .mul (.var _) (lookups fun a v => .inl (.inl (.inr ((i, i', w), a, v))))) (.const 1)) (.const 1))
    (lookups fun a v => .inl (.inr (a, v)))
  refine ⟨all.low, all.circuit.mono ?_⟩
  have := Nat.lt_two_pow_self.le.trans field
  unfold gates
  clear all lookups
  generalize 2 ^ h = size at field ⊢
  monomial_bound two

/-- For n = 2^l, a field with 8 n³ elements is large enough for this degree. -/
theorem degree_le (l : ℕ) : 2 ^ l * (2 ^ l * (1 + 2 ^ l * 2)) + 2 ^ l * 2 + 1 ≤ 2 ^ (l * 3 + 3) - 1 := by
  have cube (i : ℕ) (le : i ≤ 3) := Nat.pow_le_pow_right l.two_pow_pos le
  refine Nat.le_sub_of_add_le ?_
  rw [pow_add, pow_mul]
  generalize 2 ^ l = x at cube
  linarith only [cube 0 (by decide), cube 1 (by decide), cube 2 (by decide), Nat.zero_le (x ^ 3)]

theorem card_variable_le {y : ℕ} (two : 2 ≤ y) (hk : k ≤ y) (hI : Fintype.card I ≤ y) (hI' : Fintype.card I' ≤ y)
    (hW : Fintype.card W ≤ y) (hD : Fintype.card D ≤ y) : Fintype.card (Variable I I' W k D) ≤ y ^ 20 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  monomial_bound two

/-- A bit as an element of the field. -/
def toField (K : BinField h) : F2 →+* K := ZMod.castHom dvd_rfl K

/-- The point that holds a system and weights, and zeros in place of the unit vectors. -/
def start (K : BinField h) (p : System I I' W k D × (Fin k → D → F2)) (x : Variable I I' W k D) : K :=
  toField K <| match x with
    | .inl (.inl (.inl (i, i', w))) => (p.1 i i' w).1
    | .inl (.inl (.inr ((i, i', w), a, v))) => (p.1 i i' w).2 a v
    | .inl (.inr (a, v)) => p.2 a v
    | .inr _ => 0

open Classical in
/-- The unit vector that gives pointer a the value v. -/
def unitVector (K : BinField h) (a : Fin k) (v : D) (x : Variable I I' W k D) : K := if x = .inr (a, v) then 1 else 0

theorem isProj_start : IsProj (start (I := I) (I' := I') (W := W) (k := k) (D := D) K) := by
  have embedding : IsProj (toField K) := fun j => by
    have each (b : F2) : bit j (toField K b) = bit j (1 : K) * b := by
      rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [bit_zero]
    rw [funext each]
    exact IsProj.const_mul _ IsProj.id ()
  refine .pi fun x => embedding.comp ?_
  rcases x with ((⟨i, i', w⟩ | ⟨⟨i, i', w⟩, a, v⟩) | ⟨a, v⟩) | _ <;> dsimp only <;> fun_prop

theorem sum_polynomial (p : System I I' W k D × (Fin k → D → F2)) :
    ∑ j : Fin k → D, polynomial I I' W k D (start K p + ∑ a, unitVector K a (j a)) = toField K (weightedCount p) := by
  classical
  rw [weightedCount, map_sum]
  refine sum_congr rfl fun j _ => ?_
  have given (x) : (start K p + ∑ a, unitVector K a (j a) : Variable I I' W k D → K) (.inl x) = start K p (.inl x) := by
    simp [Finset.sum_apply, unitVector]
  have unit (a v) : (start K p + ∑ a, unitVector K a (j a) : Variable I I' W k D → K) (.inr (a, v)) =
      if v = j a then 1 else 0 := by
    rw [Pi.add_apply, Finset.sum_apply, Fintype.sum_eq_single a fun b ne => by simp [unitVector, ne.symm]]
    simp [unitVector, start]
  simp only [polynomial, given, unit, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [start, solves, value, map_mul, map_prod, map_add, map_sum, map_one]

end LearningDnf.Equations
