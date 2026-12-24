import Shared.Complexity.Circuit.Boolean
import Shared.Complexity.PolyTime.Bits.Space
import Shared.Probability.Basic

/-! Linear and affine hash functions on bit strings. The affine one is a one-time message authentication code. -/

noncomputable section

namespace Cryptography
open Complexity

variable {X W : Type} [Bits X]

/-- The sum of those rows of `B` whose index is a position at which `x` has bit one. -/
def linearHash (B : Idx X → W → F2) (x : X) : W → F2 := ∑ j, bit j x • B j

/-- The key space of the affine hash. -/
abbrev HashKey (X W : Type) [Bits X] : Type := (Idx X → W → F2) × (W → F2)

/-- The affine hash: a shift added to the linear hash. -/
def affineHash (k : HashKey X W) (x : X) : W → F2 := linearHash k.1 x + k.2

theorem law_linearHash_add [Finite W] [Faithful X] {x x' : X} (ne : x ≠ x') :
    (law fun B : Idx X → W → F2 => linearHash B x + linearHash B x') = unif (W → F2) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h : bits x = bits x' => ne (Faithful.inj h)
  have one : bit j x + bit j x' = 1 := F2.add_eq_one_iff.2 hj
  simp only [linearHash, ← Finset.sum_add_distrib, ← add_smul]
  exact law_of_surjective (.mk' (fun B : Idx X → W → F2 => ∑ i, (bit i x + bit i x') • B i) fun _ _ => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]) fun v => ⟨fun i => if i = j then v else 0, by simp [one]⟩

variable [Fintype W]

theorem hasCirc_linearHash :
    HasCirc (fun p : (Idx X → W → F2) × X => linearHash p.1 p.2) (2 * len (Idx X → W → F2)) := by
  have := HasCirc.sum Finset.univ fun (j : Idx X) _ =>
    (IsProj.hasCirc (f := fun p : (Idx X → W → F2) × X => bit j p.2) (s := 0) (by fun_prop)).smul
      (IsProj.hasCirc (f := fun p : (Idx X → W → F2) × X => p.1 j) (s := 0) (by fun_prop))
  refine this.mono (le_of_eq ?_)
  rw [len_fun (ι := Idx X), Finset.card_univ, Nat.mul_left_comm, Nat.two_mul, Nat.zero_add]

theorem hasCirc_affineHash : HasCirc (fun p : HashKey X W × X => affineHash p.1 p.2) (2 * len (HashKey X W)) := by
  have := (hasCirc_linearHash.comp_proj (f := fun p : HashKey X W × X => (p.1.1, p.2)) (by fun_prop)).add
    (IsProj.hasCirc (f := fun p => p.1.2) (s := 0) (by fun_prop))
  exact this.mono (by rw [len_prod]; omega)

/-- A circuit checking that the value following a string is the hash of that string. -/
theorem hasCirc_affineHash_eq : HasCirc (fun p : HashKey X W × X × (W → F2) =>
    if affineHash p.1 p.2.1 = p.2.2 then (1 : F2) else 0) (4 * len (HashKey X W)) := by
  have := (hasCirc_affineHash.comp_proj (f := fun p : HashKey X W × X × (W → F2) => (p.1, p.2.1)) (by fun_prop)).eqTest
    (IsProj.hasCirc (f := fun p => p.2.2) (s := 0) (by fun_prop))
  exact this.mono (by rw [len_prod]; omega)

/-- Under a uniform key, the hash of `x` equals a given value `y` with probability at most `1 / 2 ^ |W|`. -/
theorem pr_affineHash_eq (x : X) (y : W → F2) :
    ((unif (HashKey X W)).pr fun k => affineHash k x = y) ≤ 1 / 2 ^ Fintype.card W :=
  open Classical in
  (pr_eq_of_unif (law_prod_const fun B => law_add_left (linearHash B x)) y).trans_le (by simp)

/-- Given the hash of `x` under a uniform key, a string different from `x` together with its correct hash is
produced with probability at most `1 / 2 ^ |W|`. -/
theorem pr_affineHash_forged [Faithful X] (x : X) (f : (W → F2) → X × (W → F2)) :
    ((unif (HashKey X W)).pr fun k => (f (affineHash k x)).1 ≠ x ∧
      affineHash k (f (affineHash k x)).1 = (f (affineHash k x)).2) ≤ 1 / 2 ^ Fintype.card W := by
  -- the pair of the matrix and the hash of `x` is uniform, so the two are independent
  have coins : (law fun k : HashKey X W => (k.1, affineHash k x)) = unif (HashKey X W) :=
    law_pair_unif law_id fun B => law_add_left (linearHash B x)
  let E (k : HashKey X W) : Prop :=
    (f k.2).1 ≠ x ∧ linearHash k.1 (f k.2).1 + linearHash k.1 x = (f k.2).2 + k.2
  calc _ ≤ (unif (HashKey X W)).pr fun k => E (k.1, affineHash k x) := Law.pr_mono _ fun k h => ⟨h.1, by
          rw [← h.2, affineHash, affineHash, add_add_add_comm, LinearBits.add_self, add_zero]⟩
    _ = (unif (W → F2)).ex fun u => (unif _).pr fun B => E (B, u) := by
          rw [← pr_law _ E, coins, ← law_id, law_prod']
          rfl
    _ ≤ _ := (Law.ex_mono _ fun u => ?_).trans_eq (Law.ex_const _ _)
  by_cases ne : (f u).1 = x
  · simp [E, ne, Law.pr_eq]
  · classical
    exact (Law.pr_mono _ fun B h => h.2).trans
      ((pr_eq_of_unif (law_linearHash_add ne) ((f u).2 + u)).trans_le (by simp))

section PolynomialTime
universe u
variable {α : Type u} {e : α → Tree} {X W : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Coded (W a)] [∀ a, Finite (W a)] {x : ∀ a, X a}

@[ptime] theorem ptime_linearHash {B : ∀ a, Idx (X a) → W a → F2} (hX : PBits e X) (hW : Listed e W) (hB : PTime e B)
    (hx : PTime e x) : PTime e fun a => linearHash (B a) (x a) := by
  have := hB.listed
  unfold linearHash
  ptime

@[ptime] theorem ptime_affineHash {k : ∀ a, HashKey (X a) (W a)} (hX : PBits e X) (hW : Listed e W) (hk : PTime e k)
    (hx : PTime e x) : PTime e fun a => affineHash (k a) (x a) := by
  unfold affineHash
  ptime

end PolynomialTime
end Cryptography
