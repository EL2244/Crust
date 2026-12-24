import Nechiporuk.Permanent.Valiant
import Nechiporuk.Polynomials.Minors
import Shared.Complexity.Boolean.GateSets

/-!
# The permanent can evaluate a circuit, and take the submatrix that it selects (Lemma 9.7)

There is a Boolean variable for each wire of the circuit. One small matrix checks each gate, and one more takes the submatrix
that the output wires select. In the sum over all assignments to the wires, only the true computation passes every check, and
Valiant's lemma turns the sum into a single permanent.
-/

noncomputable section

namespace Nechiporuk.Permanent

open Finset Complexity

variable {ι κ U V W R : Type} [CommRing R]

/-! ## Matrices in which each row depends on one variable -/

/-- `F` is the permanent of a matrix of order `n`, each row of which depends on one of the Boolean variables. -/
def IsSwitched (F : (W → Bool) → R) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (var : V → W) (M : Bool → Matrix V V R),
    Fintype.card V = n ∧ ∀ e, (switch M (e ∘ var)).permanent = F e

theorem switch_fromBlocks (M : Bool → Matrix U U R) (N : Bool → Matrix V V R) (e : W → Bool) (u : U → W) (v : V → W) :
    switch (fun b => .fromBlocks (M b) 0 0 (N b)) (e ∘ Sum.elim u v) =
      .fromBlocks (switch M (e ∘ u)) 0 0 (switch N (e ∘ v)) := by
  ext (i | i) (j | j) <;> rfl

theorem IsSwitched.mul {F G : (W → Bool) → R} {m n : ℕ} (hF : IsSwitched F m) (hG : IsSwitched G n) :
    IsSwitched (fun e => F e * G e) (m + n) := by
  obtain ⟨U, _, _, u, M, rfl, hM⟩ := hF
  obtain ⟨V, _, _, v, N, rfl, hN⟩ := hG
  exact ⟨U ⊕ V, inferInstance, inferInstance, Sum.elim u v, fun b => .fromBlocks (M b) 0 0 (N b), Fintype.card_sum,
    fun e => by rw [switch_fromBlocks, permanent_fromBlocks, hM, hN]⟩

theorem IsSwitched.prod (s : Finset U) {F : U → (W → Bool) → R} {n : ℕ} (h : ∀ g, IsSwitched (F g) n) :
    IsSwitched (fun e => ∏ g ∈ s, F g e) (#s * n) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, 0, by simp, fun _ => Matrix.permanent_isEmpty⟩
  | cons g s _ ih => simpa only [prod_cons, card_cons, Nat.succ_mul, add_comm n] using (h g).mul ih

/-- Any function of three of the variables has a matrix of order four. -/
theorem isSwitched_of_three (T : Bool → Bool → Bool → R) (a b c : W) : IsSwitched (fun e => T (e a) (e b) (e c)) 4 := by
  -- The first row takes a column for the value of `a`, and the second for that of `c`. One entry of `T` is left to be taken.
  refine ⟨Fin 4, inferInstance, inferInstance, ![a, c, b, b], fun z =>
    let yes : R := if z then 1 else 0
    let no : R := if z then 0 else 1
    !![no, yes, 0,               0;
       0,  0,   yes,             no;
       1,  0,   T false z false, T false z true;
       0,  1,   T true z false,  T true z true], rfl, fun e => permanent_eq_of_prod_rows fun Z _ _ x square => ?_⟩
  have := square 0
  have := square 1
  have := square 2
  have := square 3
  clear square
  cases ha : e a <;> cases hc : e c <;>
    simp [switch, Fin.prod_univ_four, Fin.sum_univ_four, ha, hc, Algebra.smul_def] <;> grind

/-- The permanent of the principal submatrix that some of the variables select. -/
theorem isSwitched_selectRows [Fintype κ] [DecidableEq κ] (X : Matrix κ κ R) (out : κ → W) :
    IsSwitched (fun e => (selectRows X {i | e (out i)}).permanent) (Fintype.card κ) := by
  refine ⟨κ, inferInstance, inferInstance, out, fun b => if b then X else 1, rfl, fun e => congrArg _ ?_⟩
  ext i j
  cases h : e (out i) <;> simp [switch, selectRows, h, Matrix.one_apply]

/-! ## Matrices in which each literal occurs once -/

/-- The matrix `A y` holds the value of the literal `l` in row `row l` and column `col l`. Its other entries do not depend
on `y`. -/
structure HasLiteralsAt (A : (ι → Bool) → Matrix V V R) (row col : ι × Bool → V) : Prop where
  literal : ∀ y l, A y (row l) (col l) = if y l.1 = l.2 then 1 else 0
  constant : ∀ y y' i j, (∀ l, row l = i → col l ≠ j) → A y i j = A y' i j

/-- `F` is the permanent of a matrix of order at most `n`, with one entry for each literal and with constants elsewhere. -/
def IsProjection (F : (ι → Bool) → R) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A : (ι → Bool) → Matrix V V R) (row col : ι × Bool → V),
    Fintype.card V ≤ n ∧ HasLiteralsAt A row col ∧ ∀ y, (A y).permanent = F y

/-- Sum out the variables in `U`. Those in `ι` may be used many times, but are copied from literals that occur once. -/
theorem IsSwitched.isProjection_sum [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] {half : R} (two : 2 * half = 1)
    {F : (ι ⊕ U → Bool) → R} {n k : ℕ} (h : IsSwitched F n) (room : 4 * (Fintype.card ι + Fintype.card U + n) ≤ k) :
    IsProjection (fun y => ∑ u, F (Sum.elim y u)) k := by
  obtain ⟨V, _, _, var, M, rfl, hM⟩ := h
  -- Each variable gets one more row. For an input, its only entry is the literal that says that the copy is right.
  let copy (y : ι → Bool) (b : Bool) : ι ⊕ U → R := Sum.elim (fun i => if y i = b then 1 else 0) 1
  obtain ⟨next, sums⟩ := valiant two (var := Sum.elim id var) fun w => ⟨.inl w, rfl⟩
  refine ⟨Fin 4 × ((ι ⊕ U) ⊕ V), inferInstance, inferInstance,
    fun y => valiantMatrix half next fun b => .fromBlocks (.diagonal (copy y b)) 0 0 (M b),
    fun l => (if l.2 then 0 else 1, .inl (.inl l.1)), fun l => (0, .inl (.inl l.1)), by simpa using room,
    ⟨?_, ?_⟩, fun y => ?_⟩
  · rintro y ⟨i, _ | _⟩ <;> simp [valiantMatrix, copy]
  · rintro y y' ⟨a, i⟩ ⟨c, j⟩ elsewhere
    refine valiantMatrix_congr ?_
    rintro b (rfl : a = _) (rfl : c = _)
    rcases i with (i | i) | i <;> rcases j with j | j <;> try rfl
    have : .inl i ≠ j := by simpa using elsewhere (i, b) rfl
    simp [this]
  · have copies (e : ι ⊕ U → Bool) :
        (switch (fun b => .diagonal (copy y b)) e).permanent = if y = e ∘ .inl then 1 else 0 := by
      rw [show switch (fun b => .diagonal (copy y b)) e = .diagonal fun w => copy y (e w) w from rfl]
      simp [Fintype.prod_sum_type, copy, prod_boole, funext_iff]
    simp only [sums, switch_fromBlocks, permanent_fromBlocks, hM, copies]
    rw [← (Equiv.sumArrowEquivProdArrow ι U Bool).symm.sum_comp, Fintype.sum_prod_type_right]
    simp [Equiv.sumArrowEquivProdArrow]

/-! ## Circuits -/

/-- A circuit is a system of equations, one for each gate and each of the two constants, with exactly one solution. -/
theorem exists_equations {f : (ι → Bool) → κ → Bool} {γ : ℕ} (circuit : MapInSize .binary f γ) :
    ∃ (U : Type) (_ : Fintype U) (op : U → Bool → Bool → Bool) (left right : U → ι ⊕ U) (out : κ → ι ⊕ U),
      Fintype.card U ≤ γ + 2 ∧ ∀ y, ∃ solution, (∀ i, f y i = Sum.elim y solution (out i)) ∧
        ∀ u, (∀ g, u g = op g (Sum.elim y u (left g)) (Sum.elim y u (right g))) ↔ u = solution := by
  obtain ⟨C, binary, size, rfl⟩ := circuit
  let wire : Source ι C.size → ι ⊕ Fin C.size ⊕ Bool
    | .input i => .inl i
    | .gate j => .inr (.inl j)
    | .const b => .inr (.inr b)
  have value (y v s) : Sum.elim y (Sum.elim v id) (wire s) = s.value y v := by cases s <;> rfl
  have (j : Fin C.size) : ∃ (op : Bool → Bool → Bool) (left right : Source ι C.size),
      ∀ z : Source ι C.size → Bool, (C.gate j).fn (fun a => z (C.arg j a)) = op (z left) (z right) := by
    obtain ⟨b, h⟩ | ⟨op, a, b, h⟩ := GateSet.binary.cases (binary j)
    exacts [⟨fun _ _ => b, .const b, .const b, fun _ => h _⟩, ⟨op, _, _, fun _ => h _⟩]
  choose op left right gate using this
  have equation (y v j) := (congrArg₂ (op j) (value y v (left j)) (value y v (right j))).trans (gate j (·.value y v)).symm
  refine ⟨Fin C.size ⊕ Bool, inferInstance, Sum.elim op fun b _ _ => b, fun g => wire (g.elim left .const),
    fun g => wire (g.elim right .const), fun i => wire (C.out i), by simpa using size,
    fun y => ⟨Sum.elim (C.value y) id, fun i => by rw [value, C.eval_eq], fun u => ⟨fun h => ?_, ?_⟩⟩⟩
  · obtain ⟨v, rfl⟩ : ∃ v, u = Sum.elim v id := ⟨u ∘ .inl, funext (Sum.rec (fun _ => rfl) fun b => h (.inr b))⟩
    rw [C.value_unique y (v := v) fun j => (h (.inl j)).trans (equation y v j)]
  · rintro rfl (j | b)
    · exact (C.value_eq y j).trans (equation y (C.value y) j).symm
    · rfl

/-- **Lemma 9.7.** Let a circuit with `γ` gates select a principal submatrix of `X`. The permanent of this submatrix is
that of a matrix of linear order, in which each literal of an input of the circuit occurs once. -/
theorem select [Fintype ι] [Fintype κ] [DecidableEq κ] {half : R} (two : 2 * half = 1) {f : (ι → Bool) → κ → Bool} {γ k : ℕ}
    (circuit : MapInSize .binary f γ) (X : Matrix κ κ R) (room : 4 * (Fintype.card ι + 5 * (γ + 2) + Fintype.card κ) ≤ k) :
    IsProjection (fun y => (selectRows X {i | f y i}).permanent) k := by
  classical
  obtain ⟨U, _, op, left, right, out, size, solves⟩ := exists_equations circuit
  have checks := IsSwitched.prod univ fun g =>
    isSwitched_of_three (fun a b c => if c = op g a b then (1 : R) else 0) (left g) (right g) (.inr g)
  convert (checks.mul (isSwitched_selectRows X out)).isProjection_sum two (k := k) (by rw [card_univ]; omega) using 1
  funext y
  obtain ⟨solution, outputs, unique⟩ := solves y
  simp only [prod_boole]
  simp [unique, outputs]

end Nechiporuk.Permanent
