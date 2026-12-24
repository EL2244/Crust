import Shared.Algebra.Fields.Basic
import Shared.Algebra.Fields.Defs
import Shared.Algebra.Polynomial.Lagrange
import Shared.Algebra.MvPolynomial.Lines
import Shared.Algebra.MvPolynomial.Nullstellensatz
import LongSecrets.Programs.Paths
/-!
# More turns with a small memory (Sections 4.3 and 7.2)

The memory is a point `u` and the marked bit. The servers move `u` along the line through the input point `y` and the initial point.
At each position the first server adds one term of the interpolation formula for `P y` to the marked bit.

The multiplication by `ω` is merged into the first server's instruction, where the paper merges it into the next one.
-/
noncomputable section
namespace LongSecrets
open Finset Module Equiv Function
variable {X₁ : Type} {k : ℕ} {len : Fin k → ℕ}

section Walk
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] (ω : Kˣ) (part : ∀ i, (Fin (len i) → Bool) → E)
  (term : ℕ → X₁ → E → ZMod 2)

/-- The first server adds the `j`th term, which it computes from `u`, to the marked bit. Then it multiplies `u` by `ω`. -/
def addTerm (j : ℕ) : Reads (Input X₁ len) (Perm (E × ZMod 2)) :=
  ⟨none, fun x₁ => prodShear (MulAction.toPerm ω) fun u => Equiv.addRight (term j x₁ u)⟩

/-- Another server adds `1 - ω` times its part of `y` to `u`. -/
def move (i : Fin k) : Reads (Input X₁ len) (Perm (E × ZMod 2)) :=
  ⟨some i, fun a => Equiv.addRight (((1 - ω : K) • part i a, 0) : E × ZMod 2)⟩

/-- The program that visits the positions `0` to `D`. -/
def walk : ℕ → Program (Input X₁ len) (E × ZMod 2)
  | 0 => [addTerm ω term 0]
  | D + 1 => walk D ++ (List.finRange k).map (move ω part) ++ [addTerm ω term (D + 1)]

theorem run_moves (l : List (Fin k)) (x : ∀ i, Input X₁ len i) (u : E) (z : ZMod 2) :
    run (l.map (move ω part)) x (u, z) = (u + (1 - ω : K) • (l.map fun i => part i (x (some i))).sum, z) := by
  induction l generalizing u with
  | nil => simp
  | cons i l ih =>
    have : (move ω part i).on x (u, z) = (u + (1 - ω : K) • part i (x (some i)), z + 0) := rfl
    simp [this, ih, add_assoc]

/-- Position `j` is `y + ω ^ j (u - y)`. -/
theorem run_walk (D : ℕ) (x : ∀ i, Input X₁ len i) {y : E} (hy : ∑ i, part i (x (some i)) = y) (u : E) (z : ZMod 2) :
    run (walk ω part term D) x (u, z) =
      ((ω : K) • (y + (ω : K) ^ D • (u - y)), z + ∑ j ∈ range (D + 1), term j (x none) (y + (ω : K) ^ j • (u - y))) := by
  have add (j u z) : (addTerm ω term j).on x (u, z) = ((ω : K) • u, z + term j (x none) u) := rfl
  induction D with
  | zero => simp [walk, add]
  | succ D ih =>
    have next : (ω : K) • (y + (ω : K) ^ D • (u - y)) + (1 - ω : K) • y = y + (ω : K) ^ (D + 1) • (u - y) := by
      rw [pow_succ', mul_smul, smul_add, sub_smul, one_smul]; abel
    rw [walk, run_append, run_append, ih, run_moves, ← Fin.sum_univ_def, hy, next, run_cons, run_nil, add, sum_range_succ _ (D + 1),
      add_assoc z]

theorem turns_walk (D : ℕ) (i : Option (Fin k)) : turns (walk ω part term D) i = if i = none then D + 1 else D := by
  have moves : turns ((List.finRange k).map (move (X₁ := X₁) ω part)) i = if i = none then 0 else 1 := by
    rw [turns, List.map_map]
    refine (@List.Nodup.count _ instBEqOfDecidableEq _ _ _ ((List.nodup_finRange k).map (Option.some_injective _))).trans ?_
    cases i <;> simp
  have add (j) : turns [addTerm (len := len) ω term j] i = if i = none then 1 else 0 := by cases i <;> simp [turns, addTerm]
  induction D with
  | zero => exact add 0
  | succ D ih => rw [walk, turns_append, turns_append, ih, moves, add]; split_ifs <;> rfl

theorem opensAndCloses_walk (D : ℕ) : OpensAndCloses (walk ω part term D) none := by
  induction D with
  | zero => exact ⟨rfl, rfl⟩
  | succ D ih =>
    obtain ⟨I, head, server⟩ := Option.map_eq_some_iff.1 ih.1
    exact ⟨by simp [walk, head, server], by rw [walk, List.getLast?_concat]; rfl⟩

theorem lt_length_walk (D : ℕ) : D < (walk ω part term D).length := by
  induction D <;> simp [walk]
  omega

end Walk

section Field
variable (K : Type) [Field K] [Fintype K]

/-- The value at `0` of a polynomial of degree at most `D` is a fixed combination of its values at `ω⁰, …, ω ^ D`. -/
theorem exists_interpolation {D : ℕ} (hD : D + 2 ≤ Fintype.card K) : ∃ (ω : Kˣ) (β : ℕ → K),
    ∀ p : Polynomial K, p.natDegree ≤ D → ∑ j ∈ range (D + 1), p.eval ((ω : K) ^ j) * β j = p.eval 0 := by
  classical
  obtain ⟨ω, primitive, -⟩ := FiniteField.exists_generator (K := K)
  have distinct := primitive.injOn_pow.mono (coe_subset.2 (range_mono (show D + 1 ≤ _ by omega)))
  exact ⟨.mk0 ω (primitive.ne_zero (by omega)), _, fun p hp => (Lagrange.eval_eq_sum distinct
    (Polynomial.mem_degreeLT.1 (by rwa [card_range, Polynomial.mem_degreeLT_succ])) 0).symm⟩

variable [Algebra (ZMod 2) K]

/-- Pack the input bits linearly into a point with `b` coordinates, each from a subspace with `2 ^ w` elements. The point is a sum of
one part for each server, and every function of the bits extends to a polynomial of degree at most `b (2 ^ w - 1)` in the point. -/
theorem exists_low_degree_extension {w b : ℕ} (hw : w ≤ finrank (ZMod 2) K) (fits : ∑ i, len i ≤ b * w) :
    ∃ part : ∀ i, (Fin (len i) → Bool) → Fin b → K, ∀ g : (∀ i, Fin (len i) → Bool) → K,
      ∃ P : MvPolynomial (Fin b) K, P.totalDegree ≤ b * (2 ^ w - 1) ∧ ∀ y, MvPolynomial.eval (∑ i, part i (y i)) P = g y := by
  classical
  let U := pad (ZMod 2) (Fin w → ZMod 2) K
  let blocks := pad (ZMod 2) (∀ i, Fin (len i) → ZMod 2) (Fin b → Fin w → ZMod 2)
  let bit (c : Bool) : ZMod 2 := if c then 1 else 0
  let ι (y : ∀ i, Fin (len i) → Bool) : Fin b → K := U ∘ blocks fun i => bit ∘ y i
  have injective : Injective ι := fun y y' h => by
    have := pad_injective (F := ZMod 2) (W := Fin b → Fin w → ZMod 2) (by simpa [finrank_pi_fintype] using fits)
      ((pad_injective (F := ZMod 2) (V := Fin w → ZMod 2) (W := K) (by simpa using hw)).comp_left h)
    exact funext fun i => (by decide : Injective bit).comp_left (congrFun this i)
  refine ⟨fun i a => U ∘ blocks (Pi.single i (bit ∘ a)), fun g =>
    ⟨MvPolynomial.lowDegreeExtension (fun _ => univ.image U) (extend ι g 0), ?_, fun y => ?_⟩⟩
  · refine (MvPolynomial.totalDegree_lowDegreeExtension_le _ _).trans ?_
    have : #(univ.image U) ≤ 2 ^ w := card_image_le.trans (by simp)
    simpa using Nat.mul_le_mul_left b (Nat.sub_le_sub_right this 1)
  · have : ∑ i, U ∘ blocks (Pi.single i (bit ∘ y i)) = ι y := by
      funext c
      simp only [ι, Finset.sum_apply, comp_apply]
      rw [← map_sum, ← Finset.sum_apply, ← map_sum, univ_sum_single]
    rw [this, MvPolynomial.eval_lowDegreeExtension_of_mem (fun _ => univ.image U) _ (x := ι y)
      fun c => mem_image_of_mem U (mem_univ _), injective.extend_apply]

end Field

/-- The size `q` of the field, for `b` blocks of `w` bits. -/
def fieldSize (w b : ℕ) : ℕ := 2 ^ (w + Nat.clog 2 (b + 1))

/-- **Proposition 7.5.** If the input bits fit in `b` blocks of `w` bits, then `f` is computed from every initial state by a program
of width `2 q ^ b`. With `D = b (2 ^ w - 1)`, the first server has `D + 1` instructions, including the first and the last, and every
other server has `D`. -/
theorem exists_line_program {w b : ℕ} (hw : 1 ≤ w) (hb : 1 ≤ b) (fits : ∑ i, len i ≤ b * w) (f : (∀ i, Input X₁ len i) → Bool) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (p : Program (Input X₁ len) V),
      ComputesFromEveryState p f ∧ 2 ≤ p.length ∧ Fintype.card V = 2 * fieldSize w b ^ b ∧ OpensAndCloses p none ∧
        ∀ i, turns p i = if i = none then b * (2 ^ w - 1) + 1 else b * (2 ^ w - 1) := by
  let K := GaloisField 2 (w + Nat.clog 2 (b + 1))
  have card : Fintype.card K = fieldSize w b := GaloisField.fintype_card 2 _ (by omega)
  have two_le : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
  obtain ⟨ω, β, interpolate⟩ := exists_interpolation K (D := b * (2 ^ w - 1)) <| by
    rw [card, fieldSize, pow_add]
    linarith [Nat.mul_le_mul_left (2 ^ w) (Nat.le_pow_clog one_lt_two (b + 1)), Nat.mul_le_mul_left b (Nat.sub_le (2 ^ w) 1)]
  -- The linear map `φ` takes the "lowest bit" of a field element.
  obtain ⟨φ, φ_one⟩ := Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero (α := K))
  obtain ⟨part, extension⟩ := exists_low_degree_extension K (by rw [GaloisField.finrank 2 (by omega)]; omega) fits
  choose P degree value using fun x₁ : X₁ => extension fun y => if f (fun | none => x₁ | some i => y i) then 1 else 0
  let term (j : ℕ) (x₁ : X₁) (u : Fin b → K) := φ (MvPolynomial.eval u (P x₁) * β j)
  refine ⟨(Fin b → K) × ZMod 2, inferInstance, inferInstance, walk ω part term (b * (2 ^ w - 1)),
    ⟨Prod.snd, card_equiv (Equiv.addRight (0, 1)) (by simp), fun x (u, z) => ?_⟩,
    Nat.lt_of_le_of_lt (Nat.mul_pos hb (by omega)) (lt_length_walk ..), by simp [card, mul_comm],
    opensAndCloses_walk .., turns_walk _ _ _ _⟩
  -- The terms add up to the value of `P` at `y`, because `P` has low degree on the line.
  set y := ∑ i, part i (x (some i)) with hy
  have total := interpolate (MvPolynomial.restrictLine y (u - y) (P (x none)))
    ((MvPolynomial.natDegree_restrictLine_le ..).trans (degree _))
  simp only [MvPolynomial.eval_restrictLine, zero_smul, add_zero] at total
  have at_y : MvPolynomial.eval y (P (x none)) = if f x then 1 else 0 :=
    (value (x none) fun i => x (some i)).trans
      (congrArg (fun x => if f x then (1 : K) else 0) (funext fun | none => rfl | some _ => rfl))
  rw [run_walk ω part term _ x hy.symm]
  simp only [term, ← map_sum, total, at_y]
  split_ifs <;> simp [φ_one]

end LongSecrets
