import Shared.LinearAlgebra.Estimates
import VariableDensity.Reduction.Locks.Blocks
import VariableDensity.Reduction.Locks.Waiting
import VariableDensity.Reduction.Reader

/-!
# One copy of a share (Sections 2.3 and 4.2)

Let `y` be a guess for the string `k_q` of the unknown key, `d` a dummy string and `σ` a bit. Wait for a sample in which
`x_q` is `y` or `d`, erase `x_q`, and replace the label by `σ + label + [x_q = y]`.

If `k_q = y`, then the last term cancels the contribution of the erased string, and whoever knows the other short
strings of the key can read off `σ`. If `k_q` is neither `y` nor `d`, then that term is a coin flip that shows nowhere
else, and it hides `σ`.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset Function

variable {Block : Type} [DecidableEq Block] {g a : ℕ} {q : Block × Place g a} {y d : Str (q.2.2 + 2)}

/-- Overwrites the string number `q` with `v`. -/
def overwrite (q : Block × Place g a) (v : Str (q.2.2 + 2)) (x : Short Block g a) : Short Block g a := (x.1, update x.2 q v)

variable [Fintype Block]

theorem shortF_overwrite (k x : Short Block g a) (v : Str (q.2.2 + 2)) :
    shortF k (overwrite q v x) = shortF k x + ((if x.2 q = k.2 q then 1 else 0) + if v = k.2 q then 1 else 0) := by
  simp only [shortF, overwrite, agreement_update, add_assoc]

/-- How the program sees the strings `x` and the bit `b` of a copy. At each block it adds the terms of that block under
its guess. At the block `B₀` it also adds `b` and the strings of one bit. -/
def ballot (B₀ : Block) (x : Short Block g a) (b : F2) : Ballot Block (Guess g a) :=
  fun B guess => agreement guess (blockOf x B) + if B = B₀ then b + ∑ j, x.1 j else 0

/-- What the key's strings of one bit add to every label. This is the paper's `w + ∑ k_{1,j}`. -/
def offset (k : Short Block g a) : F2 := ∑ j, (k.1 j + 1)

/-- Under the right guesses, the program subtracts the whole function from the bit, except for the offset. -/
theorem vote_ballot (k x : Short Block g a) (B₀ : Block) (b : F2) :
    vote (blockOf k) (ballot B₀ x b) = b + shortF k x + offset k := by
  have linear : agreement k.1 x.1 = ∑ j, x.1 j + offset k := by
    simp only [agreement, offset, F2.ite_eq, add_assoc, ← sum_add_distrib]
  have blocks : agreement k.2 x.2 = ∑ B, agreement (blockOf k B) (blockOf x B) := Fintype.sum_prod_type _
  simp only [vote, ballot, shortF, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, linear, blocks]
  linear_combination -CharTwo.add_self_eq_zero (offset k)

/-- One copy of the share `σ`, under the guess `y` for the string number `q` and with the dummy `d`. It looks at
`2 ^ (l₀ + 2)` samples from `μ`, and erases `x_q` by overwriting it with the dummy. -/
def copy (μ : Law (Short Block g a × F2)) (q : Block × Place g a) (y d : Str (q.2.2 + 2)) (σ : F2) :
    Law (Ballot Block (Guess g a)) :=
  waitFor μ (fun z => z.1.2 q = y ∨ z.1.2 q = d)
    (fun (x, label) => ballot q.1 (overwrite q d x) (σ + label + if x.2 q = y then 1 else 0)) (2 ^ (a + 3))

/-! ## Secrecy -/

/-- If the labels are coin flips, then a copy is independent of its share. -/
theorem copy_unif (σ σ' : F2) : copy (unif _) q y d σ = copy (unif _) q y d σ' := by
  refine waitFor_congr (μ := unif (Short Block g a × F2)) (· + (0, σ' - σ)) (law_add_right _) (fun _ => ?_)
    (fun (_, _) _ => ?_) _
  · simp
  · simp only [Prod.mk_add_mk, add_zero]
    exact congrArg _ (by ring)

/-- If the key has neither the guess nor the dummy, then a copy is independent of its share: exchanging the two in every
sample keeps the labels and flips the share. -/
theorem copy_wrong {k : Short Block g a} (χ : Law F2) (differ : d ≠ y) (guess : k.2 q ≠ y) (dummy : k.2 q ≠ d) (σ σ' : F2) :
    copy (sample (shortF k) χ) q y d σ = copy (sample (shortF k) χ) q y d σ' := by
  rcases eq_or_ne σ' σ with rfl | flipped
  · rfl
  let exchange (x : Short Block g a) := overwrite q (Equiv.swap y d (x.2 q)) x
  have twice : Involutive exchange := fun x => by simp [exchange, overwrite]
  have label (x) : shortF k (exchange x) = shortF k x := by
    simp only [exchange, shortF_overwrite, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne guess dummy,
      CharTwo.add_self_eq_zero, add_zero]
  refine waitFor_congr (fun z => (exchange z.1, z.2)) ?_ (fun z => ?_) (fun (x, _) found => ?_) _
  · conv_rhs => rw [sample, ← law_bijective twice.bijective]
    simp only [sample, law_bind, Law.bind_map, Law.map_map, label]
  · simp [exchange, overwrite, Equiv.swap_apply_eq_iff, or_comm]
  · simp only [exchange, overwrite, update_idem, update_self, ← F2.add_one_eq_of_ne flipped]
    exact congrArg _ (by grind)

/-! ## Opening -/

omit [DecidableEq Block] in
/-- At least eight suitable samples are expected, so with probability at most 1/8 there is none. -/
theorem rarely_none_suitable (differ : d ≠ y) :
    (1 - (unif (Short Block g a)).pr fun x => x.2 q = y ∨ x.2 q = d) ^ 2 ^ (a + 3) ≤ 1 / 8 := by
  have uniform : (law fun x : Short Block g a => x.2 q) = unif _ :=
    (law_snd fun x : (q : Block × Place g a) → Str (q.2.2 + 2) => x q).trans (law_apply q)
  have expected : 8 ≤ ((2 ^ (a + 3) : ℕ) : ℝ) * (unif (Short Block g a)).pr fun x => x.2 q = y ∨ x.2 q = d := by
    rw [pr_unif_comp uniform fun v => v = y ∨ v = d, Law.pr_or_of_disjoint _ fun v eq eq' => differ (eq'.symm.trans eq),
      pr_unif_eq, pr_unif_eq, ← add_div, mul_div_assoc', le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    have few := card_le_two_pow_len.trans (Nat.pow_le_pow_right two_pos (len_le_of_place q.2))
    exact_mod_cast (Nat.mul_le_mul_left 8 few).trans_eq (by ring : 8 * 2 ^ (a + 1) = 2 ^ (a + 3) * (1 + 1))
  refine (Real.one_sub_pow_le_inv (Law.pr_nonneg _ _) (Law.pr_le_one _ _) _).trans ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Under the right guesses, the result of a copy is its share plus the offset, unless its label was noisy or no sample
was found. -/
theorem copy_right {k : Short Block g a} {χ : Law F2} (rate : χ.mass 1 ≤ 1 / 8) (differ : d ≠ k.2 q) (σ : F2) :
    ((copy (sample (shortF k) χ) q (k.2 q) d σ).pr fun c => vote (blockOf k) c ≠ σ + offset k) ≤ 1 / 4 := by
  have inputs (E : Short Block g a → Prop) : ((sample (shortF k) χ).pr fun z => E z.1) = (unif _).pr E :=
    congrArg (Law.pr · E) ((unif _).prod_map_fst χ)
  have errs (x : Short Block g a) (e : F2) : vote (blockOf k)
      (ballot q.1 (overwrite q d x) (σ + (shortF k x + e) + if x.2 q = k.2 q then 1 else 0)) ≠ σ + offset k ↔ e = 1 := by
    have cancel : ∀ σ f e term c : F2, σ + (f + e) + term + (f + (term + 0)) + c ≠ σ + c ↔ e = 1 := by decide
    rw [vote_ballot, shortF_overwrite, ite_eq_right differ]
    exact cancel _ _ _ _ _
  refine (waitFor_pr_le (χ.mass_nonneg 1) ?_ _).trans ?_ <;> rw [inputs fun x => x.2 q = k.2 q ∨ x.2 q = d]
  · simp only [sample, Law.pr_bind, Law.pr_map, errs]
    exact ((unif (Short Block g a)).pr_prod_and χ (fun x => x.2 q = k.2 q ∨ x.2 q = d) (· = 1)).le
  · linarith [rarely_none_suitable differ]

/-! ## Cost -/

/-- A bound on the number of gates for one sample and one bit of a ballot, when there are `J` blocks. -/
def ballotCost (J g a : ℕ) : ℕ := g * a * (a + 2) + J * g + 3 * a + 12

theorem fromSamples_copy (σ : F2) : FromSamples (fun μ => copy μ q y d σ)
    (2 ^ (a + 3) * (Fintype.card Block * Fintype.card (Guess g a) * ballotCost (Fintype.card Block) g a)) := by
  have strings : IsProj fun z : Short Block g a × F2 => z.1.2 := by fun_prop
  have equals (v) : HasCirc (fun z : Short Block g a × F2 => if z.1.2 q = v then (1 : F2) else 0) (a + 1) :=
    ((hasCirc_eq_const v).comp_proj ((IsProj.apply q).comp strings)).mono (len_le_of_place q.2)
  have test : HasCirc (fun z : Short Block g a × F2 => if z.1.2 q = y ∨ z.1.2 q = d then (1 : F2) else 0) (2 * a + 3) :=
    (((equals y).op (fun u v => if u = 1 ∨ v = 1 then 1 else 0) (equals d)).congr fun z => by simp).mono (by omega)
  have terms (B : Block) (guess : Guess g a) :
      HasCirc (fun z : Short Block g a × F2 => agreement guess (blockOf (overwrite q d z.1) B)) (g * a * (a + 2)) :=
    ((hasCirc_agreement len_le_of_place guess).comp_proj
      (.pi fun p => (IsProj.apply (B, p)).comp (strings.update q (.const d)))).mono (by simp)
  have own (B : Block) : HasCirc (fun z : Short Block g a × F2 =>
      if B = q.1 then σ + z.2 + (if z.1.2 q = y then 1 else 0) + ∑ j, z.1.1 j else 0) (Fintype.card Block * g + a + 4) := by
    split_ifs
    · have label := (IsProj.const (α := Short Block g a × F2) σ).op (· + ·) IsProj.id.snd
      have bits := HasCirc.sum (s := 0) (f := fun j (z : Short Block g a × F2) => z.1.1 j) univ fun j _ =>
        IsProj.hasCirc (by fun_prop)
      exact ((label.add (equals y)).add bits).mono (by simp; omega)
    · exact (IsProj.const _).hasCirc
  refine fromSamples_waitFor test (.pi_const fun B => .pi_const fun guess => (terms B guess).add (own B)) ?_ _
  have : Nonempty Block := ⟨q.1⟩
  have pos : 0 < Fintype.card Block * Fintype.card (Guess g a) := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  simp only [ballotCost, len_fun, len_F2]
  linarith [Nat.le_mul_of_pos_left (2 * a + 4) pos]

end VariableDensity
