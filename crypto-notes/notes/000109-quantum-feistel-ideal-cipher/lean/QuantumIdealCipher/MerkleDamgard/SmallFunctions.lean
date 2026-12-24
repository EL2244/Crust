import QuantumIdealCipher.Equivalence.Adaptive
import QuantumIdealCipher.Equivalence.Stateless
import QuantumIdealCipher.Equivalence.Words

/-! # A small random function from a random permutation

Pair up the inputs of the permutation, and for each pair ask which of its two outputs is the larger. These bits are
exactly uniform and independent. Conversely, any given bits are explained by a private permutation in which some pairs
are swapped. So this step needs no memory of the queries. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum Complexity IdealModel
set_option synthInstance.maxSize 2048

/-- A random function from `a n` bits to `b n` bits. -/
@[reducible] def functionModel (a b : ℕ → ℕ) : IdealModel := ⟨fun n => randomOracle (Word (a n)) (Word (b n))⟩

theorem plain_functionModel (a b : ℕ → ℕ) (ha : PolyTime a := by polytime) (hb : PolyTime b := by polytime) :
    (functionModel a b).Plain :=
  { point := .word ha, answer := .word hb }

namespace Pairs
variable {n a b : ℕ}

/-! ## Which inputs form a pair -/

/-- A pair stands for one bit of one answer. -/
abbrev Pair (a b : ℕ) : Type := Word a × Fin b

/-- The bits of a member of a pair: the input of the function, which member it is, and the place of the bit. -/
def addressBit (p : Pair a b × F2) (j : ℕ) : F2 :=
  if j < a then orZero p.1.1 j else if j = a then p.2 else if p.1.2.val.testBit (j - (a + 1)) then 1 else 0

/-- A member of a pair, as an input of the permutation. -/
def address (n : ℕ) (p : Pair a b × F2) : Word n × Word n := (fun j => addressBit p j, fun j => addressBit p (n + j))

def blockBit (y : Word n × Word n) (j : ℕ) : F2 := if j < n then orZero y.1 j else orZero y.2 (j - n)

/-- The member of a pair that has the address `y`, if its bit has the place `i`. -/
def readAs (a : ℕ) (y : Word n × Word n) (i : Fin b) : Pair a b × F2 := ((fun j => blockBit y j, i), blockBit y a)

/-- The member of a pair that has the address `y`, if there is one. -/
def addressed (a b : ℕ) (y : Word n × Word n) : Option (Pair a b × F2) :=
  ((List.finRange b).map fun i => readAs a y i).find? fun p => address n p = y

variable (n a b) in
/-- A block has room for an address. -/
structure Room : Prop where
  input : a < 2 * n
  place : b ≤ 2 ^ (2 * n - (a + 1))

theorem blockBit_address (p : Pair a b × F2) {j : ℕ} (lt : j < 2 * n) : blockBit (address n p) j = addressBit p j := by
  by_cases low : j < n
  · rw [blockBit, ite_eq_left low, orZero_of_lt _ low, address]
  · rw [blockBit, ite_eq_right low, orZero_of_lt (m := n) _ (by omega)]
    simp only [address, Nat.add_sub_cancel' (not_lt.1 low)]

theorem readAs_address (room : Room n a b) (p : Pair a b × F2) : readAs a (address n p) p.1.2 = p := by
  refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) ((blockBit_address p room.input).trans (by simp [addressBit]))
  exact (blockBit_address p (j.2.trans room.input)).trans ((ite_eq_left j.2).trans (orZero_of_lt _ j.2))

theorem address_injective (room : Room n a b) : Function.Injective (address (a := a) (b := b) n) := by
  intro p p' same
  suffices place : p.1.2 = p'.1.2 by rw [← readAs_address room p, same, place, readAs_address room]
  refine Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases low : j < 2 * n - (a + 1)
  · have bit := congrArg (blockBit · (a + 1 + j)) same
    simp only [blockBit_address _ (show a + 1 + j < 2 * n by omega), addressBit, Nat.add_sub_cancel_left,
      ite_eq_right (show ¬ a + 1 + j < a by omega), ite_eq_right (show ¬ a + 1 + j = a by omega)] at bit
    exact (by decide : ∀ x y : Bool, (if x then 1 else 0 : F2) = (if y then 1 else 0) → x = y) _ _ bit
  · have big := room.place.trans (Nat.pow_le_pow_right two_pos (not_lt.1 low))
    rw [Nat.testBit_lt_two_pow (p.1.2.2.trans_le big), Nat.testBit_lt_two_pow (p'.1.2.2.trans_le big)]

theorem addressed_eq_some (room : Room n a b) {y : Word n × Word n} {p : Pair a b × F2} :
    addressed a b y = some p ↔ address n p = y := by
  have sound {p} (found : addressed a b y = some p) : address n p = y := by simpa using List.find?_some found
  refine ⟨sound, fun same => ?_⟩
  cases found : addressed a b y with
  | none =>
    refine (List.find?_eq_none.1 found p ?_ (decide_eq_true same)).elim
    exact List.mem_map.2 ⟨p.1.2, List.mem_finRange _, same ▸ readAs_address room p⟩
  | some p' => rw [address_injective room ((sound found).trans same.symm)]

/-! ## Comparing and swapping -/

/-- The first bit of `r` in which it differs from `r'`. -/
def larger (r r' : Word n × Word n) : F2 :=
  ((allOf (Fin n ⊕ Fin n)).find? fun i => Sum.elim r.1 r.2 i ≠ Sum.elim r'.1 r'.2 i).elim 0 fun i => Sum.elim r.1 r.2 i

theorem larger_swap {r r' : Word n × Word n} (distinct : r ≠ r') : larger r' r = larger r r' + 1 := by
  simp only [larger, ne_comm (a := Sum.elim r'.1 r'.2 _)]
  cases found : (allOf (Fin n ⊕ Fin n)).find? fun i => Sum.elim r.1 r.2 i ≠ Sum.elim r'.1 r'.2 i with
  | none => exact absurd (by simpa [Prod.ext_iff, funext_iff] using found) distinct
  | some i => exact (by decide : ∀ x y : F2, decide (x ≠ y) = true → y = x + 1) _ _ (List.find?_some found :)

/-- The construction: the function that a permutation defines. -/
def compared (P : Word n × Word n → Word n × Word n) (x : Word a) : Word b :=
  fun i => larger (P (address n ((x, i), 0))) (P (address n ((x, i), 1)))

/-- Swaps the pairs that `δ` marks. -/
def swapped (δ : Word a → Word b) (y : Word n × Word n) : Word n × Word n :=
  (addressed a b y).elim y fun p => address n (p.1, p.2 + δ p.1.1 p.1.2)

/-- The simulator: the permutation `R`, with pairs swapped so that it defines the function `f`. -/
def explained (f : Word a → Word b) (R : Bool × Word n × Word n → Word n × Word n) (z : Bool × Word n × Word n) :
    Word n × Word n :=
  let δ := f + compared fun y => R (false, y)
  if z.1 then swapped δ (R z) else R (false, swapped δ z.2)

section
variable (room : Room n a b) (δ : Word a → Word b)
include room

theorem swapped_address (p) : swapped δ (address n p) = address n (p.1, p.2 + δ p.1.1 p.1.2) := by
  rw [swapped, (addressed_eq_some room).2 rfl, Option.elim_some]

theorem swapped_involutive : Function.Involutive (swapped (n := n) δ) := fun y => by
  cases found : addressed a b y with
  | none => simp [swapped, found]
  | some p => rw [← (addressed_eq_some room).1 found, swapped_address room, swapped_address room, add_add_cancel_right]

/-- Swapping a pair flips its bit. -/
theorem compared_swapped (R : Equiv.Perm (Word n × Word n)) : compared (fun y => R (swapped δ y)) = δ + compared R := by
  funext x i
  have distinct : R (address n ((x, i), 0)) ≠ R (address n ((x, i), 1)) :=
    (R.injective.comp (address_injective room)).ne (by simp)
  simp only [compared, Pi.add_apply, swapped_address room]
  rcases F2.eq_zero_or_one (δ x i) with kept | flipped
  · simp only [kept, zero_add, add_zero]
  · rw [flipped, zero_add, ZModModule.add_self, larger_swap distinct, add_comm]

/-- The simulation is exact. -/
theorem ex_explained (φ : _ → (Word a → Word b) → ℝ) :
    (randomPermutation (Word n × Word n)).ex (fun P => φ P (compared fun y => P (false, y))) =
      (unif (Word a → Word b)).ex fun f => (randomPermutation (Word n × Word n)).ex fun R => φ (explained f R) f := by
  simp only [randomPermutation, Law.ex_map]
  let ψ (R : Equiv.Perm (Word n × Word n)) := φ (bothWays R) (compared R)
  let swap (δ : Word a → Word b) := (swapped_involutive room δ).toPerm
  calc (unif _).ex ψ = (unif (Word a → Word b)).ex fun δ => (unif _).ex fun R => ψ (R * swap δ) :=
        ((Law.ex_congr _ fun δ => ex_unif_equiv (Equiv.mulRight (swap δ)) ψ).trans (Law.ex_const _ _)).symm
    _ = _ := by
      rw [Law.ex_comm, Law.ex_comm (unif (Word a → Word b))]
      refine Law.ex_congr _ fun R => (ex_unif_equiv (Equiv.addRight (compared R)) _).symm.trans ?_
      exact Law.ex_congr _ fun f => congrArg₂ φ (funext fun ⟨back, _⟩ => by cases back <;> rfl)
        ((compared_swapped room _ R).trans (add_add_cancel_right f _))

end

/-! ## Both take polynomial time -/

section
variable {α : Type} {e : α → Complexity.Tree} {n a b : α → ℕ} (hn : PTime e n)
include hn

@[ptime] theorem ptime_address (ha : PTime e a) {p : ∀ x, Pair (a x) (b x) × F2} (hp : PTime e p) :
    PTime e fun x => address (n x) (p x) := by
  unfold address
  polytime

@[ptime] theorem ptime_addressed (ha : PTime e a) (hb : PTime e b) {y : ∀ x, Word (n x) × Word (n x)} (hy : PTime e y) :
    PTime e fun x => addressed (a x) (b x) (y x) := by
  unfold addressed
  polytime

@[ptime] theorem ptime_larger {r r' : ∀ x, Word (n x) × Word (n x)} (hr : PTime e r) (hr' : PTime e r') :
    PTime e fun x => larger (r x) (r' x) := by
  unfold larger
  polytime

end

variable {a b : ℕ → ℕ} (ha : PolyTime a) (hb : PolyTime b)
include ha hb

theorem computed_compared :
    permutationModel.Computed (functionModel a b) fun _ P => compared fun y => P (false, y) := by
  have := plain_functionModel a b
  have first := Evaluates.adaptive (A := permutationModel) (Z := fun n => Word (a n)) (t := b)
    (fun n x i _ => (false, address n ((x, i), 0))) (fun n P x i => P (false, address n ((x, i), 0))) fun _ _ _ _ => rfl
  have second := Evaluates.adaptive (A := permutationModel) (Z := fun n => Word (a n) × (Fin (b n) → Word n × Word n))
    (t := b) (fun n x i _ => (false, address n ((x.1, i), 1))) (fun n P x i => P (false, address n ((x.1, i), 1)))
    fun _ _ _ _ => rfl
  have both := first.bind (second.map fun n x y (i : Fin (b n)) => larger (x.2 i) (y i))
  exact both.computed (B := functionModel a b)

variable (a b) in
/-- The function, and a private cipher with a single key. -/
abbrev withPermutation : IdealModel := (functionModel a b).withCipher fun _ => 0

def functionOf {n : ℕ} (F : (withPermutation a b).Point n → (withPermutation a b).Answer n) (x : Word (a n)) :
    Word (b n) := (F (x, false, 0, 0)).1

def permutationOf {n : ℕ} (F : (withPermutation a b).Point n → (withPermutation a b).Answer n)
    (z : Bool × Word n × Word n) : Word n × Word n := (F (0, z.1, 0, z.2)).2

theorem plain_withPermutation : (withPermutation a b).Plain :=
  have := plain_functionModel a b
  (functionModel a b).plain_withCipher (by polytime)

theorem evaluates_functionOf : (withPermutation a b).Evaluates fun _ F => functionOf F :=
  have := plain_withPermutation ha hb
  ((Evaluates.query (A := withPermutation a b) fun n (x : Word (a n)) => (x, false, 0, 0)).map
    (Z'' := fun n => Word (b n)) fun _ _ y => y.1 :)

theorem evaluates_permutationOf : (withPermutation a b).Evaluates fun _ F => permutationOf F :=
  have := plain_withPermutation ha hb
  ((Evaluates.query (A := withPermutation a b) fun n (z : Bool × Word n × Word n) => (fun _ => 0, z.1, 0, z.2)).map
    fun _ _ y => y.2 :)

/-- To swap an input, ask the function for its bit, and the private permutation for both members of its pair. -/
theorem evaluates_swapped : (withPermutation a b).Evaluates
    fun n F => swapped (n := n) (functionOf F + compared fun y => permutationOf F (false, y)) := by
  have input := Evaluates.pure (A := withPermutation a b) fun n (y : Word n × Word n) => y
  have bit := input.call (evaluates_functionOf ha hb) fun n y _ => (addressed (a n) (b n) y).elim 0 (·.1.1)
  have first := bit.call (evaluates_permutationOf ha hb)
    fun n y _ => (false, (addressed (a n) (b n) y).elim y fun p => address n (p.1, 0))
  have second := first.call (evaluates_permutationOf ha hb)
    fun n y _ => (false, (addressed (a n) (b n) y).elim y fun p => address n (p.1, 1))
  have swap := second.map fun n y u => (addressed (a n) (b n) y).elim y fun p =>
    address n (p.1, p.2 + (u.1.1.2 p.1.2 + larger u.1.2 u.2))
  refine swap.congr fun n F y => ?_
  rw [swapped]
  generalize addressed (a n) (b n) y = pair
  cases pair <;> rfl

theorem computed_explained :
    (withPermutation a b).Computed permutationModel fun _ F => explained (functionOf F) (permutationOf F) := by
  have := plain_withPermutation ha hb
  have permutation := evaluates_permutationOf ha hb
  have swap := permutation.call (evaluates_swapped ha hb) fun _ z y => if z.1 then y else z.2
  have answer := (swap.call permutation fun _ _ u => (false, u.2)).map fun _ z u => if z.1 then u.1.2 else u.2
  refine Evaluates.computed (B := permutationModel) (answer.congr ?_)
  rintro n F ⟨_ | _, y⟩ <;> simp only [explained, Bool.false_eq_true, ite_true, ite_false]

end Pairs

variable {a b : ℕ → ℕ}

/-- **A random permutation gives a random function** on slightly fewer bits. -/
theorem permutation_yields_function (ha : PolyTime a) (hb : PolyTime b)
    (room : ∀ᶠ n in Filter.atTop, Pairs.Room n (a n) (b n)) : permutationModel.Yields (functionModel a b) := by
  have := plain_functionModel a b
  refine ⟨_, Pairs.computed_compared ha hb, .of_stateless (by polytime) (Pairs.computed_explained ha hb) ?_⟩
  refine room.mono fun n room φ => (Pairs.ex_explained room φ).trans (Law.ex_congr _ fun f => ?_)
  -- A cipher with one key is a permutation.
  simp only [idealCipher, randomPermutation, Law.ex_map]
  exact (ex_unif_comp (law_apply (K := fun _ : Word 0 => Equiv.Perm (Word n × Word n)) 0) _).symm

/-- Spare output bits are dropped, and the simulator makes them up. -/
theorem function_yields_shorter {spare : ℕ → ℕ} (ha : PolyTime a) (hspare : PolyTime spare) (few : ∀ n, spare n ≤ n) :
    (functionModel a fun n => n + spare n).Yields (functionModel a fun n => n) := by
  have := plain_functionModel a fun n => n + spare n
  have := plain_functionModel a fun n => n
  have build := (Evaluates.query (A := functionModel a fun n => n + spare n) fun n (x : Word (a n)) => x).bind
    (.pure fun _ p => outerPart p.2)
  refine ⟨_, build.computed (B := functionModel a fun n => n), .of_oneQuery (fun _ x => x)
    (fun _ _ asked own => Fin.append asked fun j => orZero own j) (.of_forall fun n φ => ?_)⟩
  let join (p : (Word (a n) → Word n) × (Word (a n) → Word n)) (x) : Word (n + spare n) :=
    Fin.append (p.1 x) fun j => orZero (p.2 x) j
  have bits (x : Word n) (j : Fin (spare n)) := orZero_of_lt x (j.2.trans_le (few n))
  have additive (p q) : join (p + q) = join p + join q :=
    funext₂ fun x => Fin.addCases (by simp [join]) (by simp [join, bits])
  have onto : join.Surjective := fun F =>
    ⟨(fun x => outerPart (F x), fun x j => orZero (innerPart (F x)) j),
      funext fun x => by simp [join, bits, orZero_of_lt]⟩
  refine (ex_unif_comp (e := join) (law_of_surjective (.mk' join additive) onto) _).symm.trans ?_
  simp only [ex_unif_pair, join, outerPart_append]
  rfl

end QuantumIdealCipher
