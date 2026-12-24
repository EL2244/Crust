import WeightedVote.Limits.TopLevel
import WeightedVote.Circuits.Simulations
import Shared.Algebra.Codes.ReedMuller
import Shared.Complexity.Bits.Degree
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# The levels must be large

A nonzero polynomial of degree `T` vanishes at all examples on which the vote is 0. For `N ^ O(T)` uniform examples there
is probably no such polynomial, and Gaussian elimination tells the two cases apart. This is from Section 3.4.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset Matrix

namespace SmallLevels
variable {N R T q : ℕ}

/-- A monomial of degree at most `T` has `T` factors, each of which is a variable or 1. -/
abbrev Monomial (N T : ℕ) : Type := Fin T → Option (Fin N)

/-- The polynomial with the coefficients `c`. -/
def polynomial (c : Monomial N T → F2) (x : Str N) : F2 := ∑ m, monVal m x * c m

/-- The test: some polynomial of degree `T` is 1 at the origin, and vanishes at every example whose label is 0. -/
def Annihilated (T : ℕ) (w : Fin q → Str N × F2) : Prop :=
  ∃ c : Monomial N T → F2, polynomial c 0 = 1 ∧ ∀ i, (w i).2 = 0 → polynomial c (w i).1 = 0

/-- Examples of the vote always pass the test. -/
theorem annihilated_vote (pos : 0 < T) (σ : Fin (R + 1) → Fin T → Str N) (x : Fin q → Str N) :
    Annihilated T fun i => (x i, vote N (R + 1) T σ (x i)) := by
  have expand (x : Str N) : polynomial (fun m : Monomial N T => ∏ t, (m t).elim 1 (σ (Fin.last R) t)) x =
      ∏ t, (1 + x ⬝ᵥ σ (Fin.last R) t) := by
    simp only [polynomial, monVal, ← prod_mul_distrib]
    rw [← Fintype.prod_sum fun t (o : Option (Fin N)) => o.elim 1 x * o.elim 1 (σ (Fin.last R) t)]
    simp [dotProduct]
  exact ⟨_, (expand 0).trans (by simp), fun i loses => (expand _).trans (top_level_polynomial_vanishes pos loses)⟩

/-- A nonzero polynomial of degree `T` is nonzero at a fraction `2 ^ (-T)` of all points. -/
theorem le_pr_ne_zero {c : Monomial N T → F2} (one : polynomial c 0 = 1) :
    1 / 2 ^ T ≤ (unif (Str N)).pr (polynomial c · ≠ 0) := by
  have factor (o : Option (Fin N)) : HasDegreeLE (fun x : Str N => o.elim 1 x) 1 := o.rec (.const 1) hasDegreeLE_apply
  have degree : HasDegreeLE (polynomial c) T := HasDegreeLEIn.sum fun m _ =>
    ((HasDegreeLEIn.prod (I := univ) fun t _ => factor (m t)).mono (by simp)).mul_const _
  have far := LinearCode.distanceAtLeast_reedMuller_two T _ (mem_lowDegree.2 degree) fun zero => by simp [zero] at one
  rw [pr_unif, le_div_iff₀ (by simp)]
  simpa [hammingNorm, inv_mul_eq_div] using far

/-- Enough uniform examples probably fail the test, by a union bound over all polynomials. -/
theorem pr_annihilated_le (enough : 2 ^ (T + 1) * ((N + 1) ^ T + 2) ≤ q) :
    (unif (Fin q → Str N × F2)).pr (Annihilated T) ≤ 1 / 4 := by
  have each (c : Monomial N T → F2) : ((unif (Fin q → Str N × F2)).pr fun w =>
      polynomial c 0 = 1 ∧ ∀ i, (w i).2 = 0 → polynomial c (w i).1 = 0) ≤ 1 / 2 ^ ((N + 1) ^ T + 2) := by
    by_cases one : polynomial c 0 = 1
    swap
    · simp [one]
    have single : ((unif (Str N × F2)).pr fun p => p.2 = 0 → polynomial c p.1 = 0) ≤ Real.exp (-(1 / 2 ^ (T + 1))) := by
      have caught := Law.pr_prod_and (unif (Str N)) (unif F2) (polynomial c · ≠ 0) (· = 0)
      rw [unif_prod_unif, show (unif F2).pr (· = 0) = 1 / 2 from (mass_unif 0).trans (by simp)] at caught
      have passes (p : Str N × F2) : (p.2 = 0 → polynomial c p.1 = 0) ↔ ¬(polynomial c p.1 ≠ 0 ∧ p.2 = 0) := by tauto
      rw [Law.pr_congr _ passes, Law.pr_not, caught, pow_succ, ← div_div]
      linarith [le_pr_ne_zero one, Real.one_sub_le_exp_neg (1 / 2 ^ T / 2)]
    have many : (((N + 1) ^ T + 2 : ℕ) : ℝ) ≤ q / 2 ^ (T + 1) := (le_div_iff₀' (by positivity)).2 (mod_cast enough)
    calc _ = ((unif (Str N × F2)).pr fun p => p.2 = 0 → polynomial c p.1 = 0) ^ q := by
          simpa [one, unif_fun] using Law.pr_pi_forall (fun _ : Fin q => unif (Str N × F2))
            fun _ p => p.2 = 0 → polynomial c p.1 = 0
      _ ≤ Real.exp (-(1 / 2 ^ (T + 1))) ^ q := pow_le_pow_left₀ (Law.pr_nonneg ..) single q
      _ ≤ 1 / Real.exp 1 ^ ((N + 1) ^ T + 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg, mul_neg, mul_one_div, mul_one]
          gcongr
      _ ≤ _ := by gcongr; exact Real.exp_one_gt_two.le
  refine (Law.pr_exists_le ..).trans ((sum_le_sum fun c _ => each c).trans_eq ?_)
  simp [pow_add]
  field_simp
  norm_num

/-- The test asks whether a system of linear equations in the coefficients can be solved. -/
theorem annihilated_iff (w : Fin q → Str N × F2) : Annihilated T w ↔ ∃ c,
    (of fun (o : Option (Fin q)) (m : Monomial N T) =>
      o.elim (monVal m fun _ => 0) fun i => if (w i).2 = 0 then monVal m (w i).1 else 0) *ᵥ c =
        fun o => o.elim 1 fun _ => 0 := by
  refine exists_congr fun c => ?_
  rw [funext_iff, Option.forall]
  refine and_congr .rfl (forall_congr' fun i => ?_)
  by_cases label : (w i).2 = 0 <;> simp [mulVec, dotProduct, polynomial, label]

theorem pdec_annihilated {α : Type} {e : α → Tree} {N T q : α → ℕ} {w : ∀ a, Fin (q a) → Str (N a) × F2}
    (monomials : Listed e fun a => Monomial (N a) (T a)) (hT : PTime e T) (hw : PTime e w) :
    PDec e fun a => Annihilated (T a) (w a) := by
  have := hw.listed
  refine .congr ?_ fun a => annihilated_iff (w a)
  exact .solvable (.const F2) monomials (by unfold monVal; ptime) (by ptime)

open Classical in
/-- So its size is polynomial in the number of monomials and of examples. -/
theorem hasCirc_annihilated : ∃ c, ∀ B N T q, N ≤ B → T ≤ B → q ≤ B → (N + 1) ^ T ≤ B →
    HasCirc (fun w : Fin q → Str N × F2 => if Annihilated T w then (1 : F2) else 0) ((B + 2) ^ c) := by
  let Sizes (B : ℕ) := {s : Fin (B + 1) × Fin (B + 1) × Fin (B + 1) // (s.1.val + 1) ^ s.2.1.val ≤ B}
  have monomials : Listed (ext enc Sizes) fun p => Monomial p.2.1.1 p.2.1.2.1 :=
    .pi (by ptime) (by ptime) ((PTime.self (α := ℕ)).weaken.pbound.of_le fun p => by simpa using p.2.2)
  obtain ⟨s, hs, circ⟩ := PTime.hasCirc (e := ext enc Sizes)
    (f := fun p (w : Fin p.2.1.2.2 → Str p.2.1.1 × F2) => if Annihilated p.2.1.2.1 w then (1 : F2) else 0)
    (.ite (pdec_annihilated (monomials.pull Sigma.fst ptree_ext) (by ptime) .var) (.const _) (.const _))
    (by ptime) (by ptime)
  obtain ⟨b, hb, le⟩ := hs.exists_forall_le (.subtype (by ptime))
  obtain ⟨c, small⟩ := exists_le_add_two_pow hb
  exact ⟨c, fun B N T q hN hT hq few =>
    (circ ⟨B, (⟨N, by omega⟩, ⟨T, by omega⟩, ⟨q, by omega⟩), few⟩).mono ((le _).trans (small B))⟩

end SmallLevels

open SmallLevels in
theorem small_levels_broken : SmallLevelsBroken := by
  obtain ⟨c, circ⟩ := hasCirc_annihilated
  refine ⟨5 * (c + 1), fun N R T pos => ?_⟩
  rw [mul_comm, pow_mul]
  have hN : N + 2 ≤ (N + 2) ^ T := Nat.le_self_pow pos.ne' _
  have hT : 2 ^ T ≤ (N + 2) ^ T := Nat.pow_le_pow_left (by omega) T
  have few : (N + 1) ^ T ≤ (N + 2) ^ T := Nat.pow_le_pow_left (by omega) T
  generalize (N + 2) ^ T = B at *
  have two : 2 ≤ B := by omega
  have le : B ≤ B ^ 4 := Nat.le_self_pow (by omega) B
  have size : (B ^ 4 + 2) ^ c ≤ B ^ (5 * (c + 1)) := calc
    _ ≤ (B ^ 5) ^ c := Nat.pow_le_pow_left (by rw [pow_succ B 4]; nlinarith) c
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have enough : 2 ^ (T + 1) * ((N + 1) ^ T + 2) ≤ B ^ 4 := calc
    _ ≤ B * B * (B * B) := Nat.mul_le_mul (Nat.mul_le_mul hT two) (by nlinarith)
    _ = _ := by ring
  refine ⟨B ^ 4, Nat.pow_le_pow_right (by omega) (by omega), fun secure => ?_⟩
  have close := secure _ ((circ (B ^ 4) N T _ (by omega) (by have := T.lt_two_pow_self; omega) le_rfl (by omega)).mono size)
  have real : ((law (vote N (R + 1) T)).bind (examples (B ^ 4))).pr (Annihilated T) = 1 := by
    simp [examples, annihilated_vote pos]
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, real] at close
  linarith [(abs_le.1 close).2, pr_annihilated_le enough]

end WeightedVote
