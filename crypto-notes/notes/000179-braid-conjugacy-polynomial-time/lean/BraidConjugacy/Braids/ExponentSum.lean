import BraidConjugacy.Braids.Faithful
import BraidConjugacy.Braids.Cable

/-!
# The exponent sum of a braid

Artin's relations preserve the sum of the exponents of a word. As the action on loops is faithful, this sum depends only
on the braid. The full twist on `n` strands has the exponent sum `n (n - 1)`, as in the paper's Fact 18.1(a).
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {i : ℕ}

/-- The number of positive letters of a word minus the number of negative ones. -/
def writhe (w : Word) : ℤ := (w.map fun l => cond l.2 1 (-1)).sum

theorem writhe_congr {u w : Word} (h : braid u = braid w) : writhe u = writhe w := by
  have eval (w : Word) : evalWord (fun _ => Multiplicative.ofAdd (1 : ℤ)) w = .ofAdd (writhe w) := by
    induction w with
    | nil => rfl
    | cons l w ih => rw [evalWord_cons, ih]; obtain ⟨_, _ | _⟩ := l <;> rfl
  obtain ⟨n, hn⟩ := exists_onStrands (u ++ invRev w)
  have := ArtinRelations.evalWord_eq_one (s := fun _ => Multiplicative.ofAdd (1 : ℤ))
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩ hn (by simp [h])
  rw [evalWord_append, evalWord_invRev, mul_inv_eq_one, eval, eval] at this
  exact this

/-- The sum of the exponents in any word for `β`. -/
def exponentSum (β : Braid) : ℤ := writhe (braid_surjective β).choose

theorem exponentSum_braid (w : Word) : exponentSum (braid w) = writhe w := writhe_congr (braid_surjective _).choose_spec

@[simp] theorem exponentSum_one : exponentSum 1 = 0 := exponentSum_braid []

@[simp] theorem exponentSum_σ : exponentSum (σ i) = 1 := by
  simpa [braid_cons, writhe] using exponentSum_braid [(i, true)]

@[simp] theorem exponentSum_mul (β γ : Braid) : exponentSum (β * γ) = exponentSum β + exponentSum γ := by
  obtain ⟨⟨u, rfl⟩, w, rfl⟩ := And.intro (braid_surjective β) (braid_surjective γ)
  simp only [← braid_append, exponentSum_braid, writhe, List.map_append, List.sum_append]

@[simp] theorem exponentSum_inv (β : Braid) : exponentSum β⁻¹ = -exponentSum β :=
  eq_neg_of_add_eq_zero_left (by rw [← exponentSum_mul, inv_mul_cancel, exponentSum_one])

@[simp] theorem exponentSum_pow (β : Braid) (k : ℕ) : exponentSum (β ^ k) = k * exponentSum β := by
  induction k <;> simp [pow_succ, add_mul, *]

@[simp] theorem exponentSum_zpow (β : Braid) (k : ℤ) : exponentSum (β ^ k) = k * exponentSum β := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;> simp

theorem exponentSum_crossWord (lo a b : ℕ) : exponentSum (braid (crossWord lo a b)) = a * b := by
  have pass (lo : ℕ) : exponentSum (braid (passWord lo a)) = a := by
    induction a <;> simp_all [passWord, List.range_succ, braid_cons, add_comm]
  induction b <;> simp_all [crossWord, List.range_succ, mul_add]

theorem exponentSum_fullTwist (n : ℕ) : exponentSum (fullTwist n) = n * (n - 1) := by
  induction n with
  | zero => simp [fullTwist, fullTwistWord]
  | succ n ih =>
    simp only [fullTwist, fullTwistWord] at ih
    simp [fullTwist, fullTwistWord, List.range_succ, exponentSum_crossWord, ih]
    ring

end BraidConjugacy
