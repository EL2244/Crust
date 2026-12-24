import Shared.Algebra.MvPolynomial.Cube
import TestableCodes.Chance
import TestableCodes.Construction.ReedMuller

/-!
# Lemma 5.1, Case 1: some short hash has many odd buckets

That `D + 1` given buckets are odd is the nonvanishing of a polynomial of low degree in the hash. So if one short hash
does it, then a random one has a fair chance, and a long random hash contains many independent short ones.
-/

noncomputable section

namespace TestableCodes
open Finset

variable {n m K D : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {R : Submodule F₂ (Fin n → F₂)} {w : Word n}

/-- The number `|ψ⁎ w|` of odd buckets of the hash that consists of the forms `ψ i`. -/
def numOdd (ψ : ι → R) (w : Word n) : ℕ := hammingNorm (push (hash ψ) w)

/-- Appending forms to a hash does not decrease the number of odd buckets. -/
theorem numOdd_comp_le (ψ : ι → R) (e : κ → ι) : numOdd (ψ ∘ e) w ≤ numOdd ψ w := by
  have coarser := hammingNorm_push_le (· ∘ e) (push (hash ψ) w)
  rwa [push_push] at coarser

/-- A nonzero polynomial function of degree `d` on a binary vector space is nonzero with probability at least
`2 ^ -d`. -/
theorem inv_two_pow_le_pr {Ω σ : Type} [AddCommGroup Ω] [Module F₂ Ω] [Finite Ω] (v : σ → Ω →ₗ[F₂] F₂) {f : Ω → F₂}
    {d : ℕ} (low : HasDegreeLEIn (fun ω i => v i ω) f d) {ω₀ : Ω} (nonzero : f ω₀ ≠ 0) :
    1 / 2 ^ d ≤ (unif Ω).pr (f · ≠ 0) := by
  let e := (Module.finBasis F₂ Ω).equivFun.symm
  have inCoordinates : HasDegreeLE (fun x => f (e x)) d := low.comp_affine fun i => (v i ∘ₗ e.toLinearMap).hasDegreeLE
  have many := inCoordinates.two_pow_le_card fun zero => nonzero (by simpa using congrFun zero (e.symm ω₀))
  have count : Fintype.card (Fin (Module.finrank F₂ Ω) → F₂) ≤ #{x | f (e x) ≠ 0} * 2 ^ d := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ many)
    rw [Fintype.card_fun, ZMod.card, ← pow_add]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [← pr_unif_comp (law_bijective e.bijective), pr_unif,
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 Fintype.card_pos), one_mul]
  exact_mod_cast count

/-- If one hash of `m` forms has more than `D` odd buckets, then a random one has a fair chance. -/
theorem pr_many_odd_of_one {ψ₀ : Fin m → R} (many : D < numOdd ψ₀ w) :
    1 / 2 ^ ((D + 1) * m) ≤ (unif (Fin m → R)).pr (D < numOdd · w) := by
  obtain ⟨Y, odd, size⟩ := exists_subset_card_eq (s := {y | push (hash ψ₀) w y ≠ 0}) (n := D + 1) many
  -- The values of the forms depend linearly on the hash, and the parity of a bucket has degree `m` in these values.
  let value (p : Fin m × Position n) : (Fin m → R) →ₗ[F₂] F₂ :=
    { toFun ψ := (ψ p.1).1 ⬝ᵥ p.2, map_add' _ _ := add_dotProduct .., map_smul' _ _ := smul_dotProduct .. }
  have parity (y) : HasDegreeLEIn (fun ψ p => value p ψ) (fun ψ => push (hash ψ) w y) m := by
    simp only [push_hash]
    refine HasDegreeLEIn.sum fun z _ => .mul_const ?_ (w z)
    exact (HasDegreeLEIn.prod fun i _ => (HasDegreeLEIn.coord (i, z)).add (.const _)).mono (by simp)
  have product : HasDegreeLEIn (fun ψ p => value p ψ) (fun ψ => ∏ y ∈ Y, push (hash ψ) w y) ((D + 1) * m) := by
    simpa only [sum_const, size, smul_eq_mul] using HasDegreeLEIn.prod (I := Y) fun y _ => parity y
  have nonzero : ∏ y ∈ Y, push (hash ψ₀) w y ≠ 0 := prod_ne_zero_iff.2 fun y hy => (mem_filter.1 (odd hy)).2
  refine (inv_two_pow_le_pr value product nonzero).trans (Law.pr_mono _ fun ψ all_odd => ?_)
  calc D < #Y := by omega
    _ ≤ numOdd ψ w := card_le_card fun y hy => mem_filter.2 ⟨mem_univ y, prod_ne_zero_iff.1 all_odd y hy⟩

/-- **Case 1.** If some hash of `m` forms has more than `D` odd buckets, then so does a long random hash, with
probability at least `1 / 2`. -/
theorem pr_many_odd_of_short {ψ₀ : Fin m → R} (many : D < numOdd ψ₀ w) (long : 2 ^ ((D + 1) * m) * m ≤ K) :
    1 / 2 ≤ (unif (Fin K → R)).pr (D < numOdd · w) := by
  have one_block := pr_many_odd_of_one many
  generalize (D + 1) * m = d at one_block long
  -- The long hash has room for `2 ^ d` disjoint blocks of `m` forms, and it fails only if all of them do.
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ d) × Fin m) (β := Fin K) (by simpa using long)
  have rare : (unif (Fin K → R)).pr (¬D < numOdd · w) ≤ 1 / 2 ^ 1 := calc
    _ ≤ (unif (Fin K → R)).pr fun ψ => ∀ i, ¬D < numOdd (fun j => ψ (place (i, j))) w :=
      Law.pr_mono _ fun ψ few i many => few (many.trans_le (numOdd_comp_le ψ fun j => place (i, j)))
    _ ≤ 1 / 2 ^ 1 := pr_blocks_fail_le place.injective (fun ψ : Fin m → R => D < numOdd ψ w)
      (by simpa using (div_le_iff₀' (by positivity)).1 one_block)
  rw [Law.pr_not] at rare
  linarith

end TestableCodes
