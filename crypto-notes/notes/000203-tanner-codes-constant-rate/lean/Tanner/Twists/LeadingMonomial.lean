import Shared.Algebra.Fields.Basic

/-!
# Leading monomials (Lemma C.4, Steps 2 and 3)

The functions here live on a set `Ω` with coordinates `v g i`, and the coordinate `i` has the weight `w i`. A
function has the leading monomial `E` if it is that monomial plus a combination of lighter ones. Leading monomials
multiply, a determinant is led by its diagonal if the weights are convex, and a function led by `∏ xᵢ ^ (q - 1)` has
a nonzero sum.
-/

namespace Tanner.Twists
open Finset

variable {F Ω σ ι : Type} [Field F] [Fintype σ] (v : Ω → σ → F) (w : σ → ℕ)

/-- The monomial with the exponents `E`. -/
def monomial (E : σ → ℕ) (g : Ω) : F := ∏ i, v g i ^ E i

def weight (E : σ → ℕ) : ℕ := ∑ i, E i * w i

/-- The span of the monomials of weight less than `D`. -/
def lighter (D : ℕ) : Submodule F (Ω → F) := Submodule.span F (monomial v '' {E | weight w E < D})

/-- `f` is the monomial `E` plus lighter ones. -/
def Leads (E : σ → ℕ) (f : Ω → F) : Prop := f - monomial v E ∈ lighter v w (weight w E)

theorem monomial_add (E E' : σ → ℕ) : monomial v (E + E') = monomial v E * monomial v E' := by
  ext g; simp [monomial, pow_add, prod_mul_distrib]

theorem weight_add (E E' : σ → ℕ) : weight w (E + E') = weight w E + weight w E' := by
  simp [weight, add_mul, sum_add_distrib]

theorem leads_monomial (E : σ → ℕ) : Leads v w E (monomial v E) := by simp [Leads]

variable {v w} {E E' : σ → ℕ} {f f' : Ω → F}

theorem monomial_mem_lighter {D : ℕ} (h : weight w E < D) : monomial v E ∈ lighter v w D :=
  Submodule.subset_span ⟨E, h, rfl⟩

theorem mul_mem_lighter {D D' : ℕ} (hf : f ∈ lighter v w D) (hf' : f' ∈ lighter v w (D' + 1)) :
    f * f' ∈ lighter v w (D + D') := by
  refine (Submodule.span_le (p := (lighter v w (D + D')).comap (LinearMap.mulRight F f'))).2 ?_ hf
  rintro _ ⟨E, hE : weight w E < D, rfl⟩
  refine (Submodule.span_le (p := (lighter v w (D + D')).comap (LinearMap.mulLeft F (monomial v E)))).2 ?_ hf'
  rintro _ ⟨E', hE' : weight w E' < D' + 1, rfl⟩
  show monomial v E * monomial v E' ∈ lighter v w (D + D')
  exact monomial_add v E E' ▸ monomial_mem_lighter (by rw [weight_add]; omega)

theorem Leads.mem_lighter (hf : Leads v w E f) : f ∈ lighter v w (weight w E + 1) := by
  rw [← sub_add_cancel f (monomial v E)]
  exact add_mem (Submodule.span_mono (Set.image_mono fun _ h => Nat.lt_succ_of_lt h) hf)
    (monomial_mem_lighter (Nat.lt_succ_self _))

/-- **Leading monomials multiply.** -/
theorem Leads.mul (hf : Leads v w E f) (hf' : Leads v w E' f') : Leads v w (E + E') (f * f') := by
  have split : f * f' - monomial v E * monomial v E' =
      (f - monomial v E) * f' + (f' - monomial v E') * monomial v E := by ring
  rw [Leads, monomial_add, weight_add, split]
  exact add_mem (mul_mem_lighter hf hf'.mem_lighter)
    (Nat.add_comm .. ▸ mul_mem_lighter hf' (leads_monomial v w E).mem_lighter)

theorem Leads.prod {E : ι → σ → ℕ} {f : ι → Ω → F} (h : ∀ j, Leads v w (E j) (f j)) (S : Finset ι) :
    Leads v w (∑ j ∈ S, E j) (∏ j ∈ S, f j) := by
  induction S using Finset.cons_induction with
  | empty => exact (funext (by simp [monomial]) : monomial v 0 = ∏ j ∈ ∅, f j) ▸ leads_monomial v w 0
  | cons j S hj ih => rw [sum_cons, prod_cons]; exact (h j).mul ih

theorem Leads.pow (h : Leads v w E f) (n : ℕ) : Leads v w (n • E) (f ^ n) := by
  simpa only [sum_const, prod_const, card_range] using Leads.prod (fun _ => h) (range n)

/-! ## Determinants -/

section
variable [DecidableEq σ] [Fintype ι]

/-- The exponents of the product of the variables `x a`. -/
def exponents (x : ι → σ) (i : σ) : ℕ := ∑ a, if x a = i then 1 else 0

theorem monomial_exponents (x : ι → σ) (g : Ω) : monomial v (exponents x) g = ∏ a, v g (x a) := by
  simp only [monomial, exponents, ← prod_pow_eq_pow_sum]
  rw [prod_comm]
  simp [apply_ite (v g _ ^ ·)]

theorem weight_exponents (x : ι → σ) : weight w (exponents x) = ∑ a, w (x a) := by
  simp only [weight, exponents, sum_mul]
  rw [sum_comm]
  simp

/-- **A determinant of variables is led by its diagonal**, if every other entry is lighter than the mean of the two
diagonal entries in its row and its column. -/
theorem leads_det [DecidableEq ι] (x : ι → ι → σ) (convex : ∀ a b, a ≠ b → 2 * w (x a b) < w (x a a) + w (x b b)) :
    Leads v w (exponents fun a => x a a) fun g => (Matrix.of fun a b => v g (x a b)).det := by
  have expand : (fun g => (Matrix.of fun a b => v g (x a b)).det) =
      ∑ π : Equiv.Perm ι, ((π.sign : ℤ) : F) • monomial v (exponents fun a => x (π a) a) := by
    ext g; simp [Matrix.det_apply', monomial_exponents]
  rw [Leads, expand, ← add_sum_erase _ _ (mem_univ 1)]
  simp only [map_one, Units.val_one, Int.cast_one, one_smul, Equiv.Perm.one_apply, add_sub_cancel_left]
  refine sum_mem fun π hπ => Submodule.smul_mem _ _ (monomial_mem_lighter ?_)
  obtain ⟨a, moved⟩ : ∃ a, π a ≠ a := not_forall.1 fun h => ne_of_mem_erase hπ (Equiv.ext h)
  have less : ∑ a, 2 * w (x (π a) a) < ∑ a, (w (x (π a) (π a)) + w (x a a)) := by
    refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, convex _ _ moved⟩
    by_cases fixed : π b = b
    · rw [fixed, two_mul]
    · exact (convex _ _ fixed).le
  rw [← mul_sum, sum_add_distrib, Equiv.sum_comp π fun a => w (x a a)] at less
  rw [weight_exponents, weight_exponents]
  omega

end

/-! ## Sums -/

/-- **A reduced leading monomial gives a nonzero sum**, after multiplying by the monomial that raises all its
exponents to `q - 1`. Every lighter monomial has an exponent below `q - 1`, and so has the sum zero. -/
theorem Leads.sum_ne_zero [Fintype F] [Fintype Ω] (hv : v.Bijective) (hf : Leads v w E f)
    (reduced : ∀ i, E i ≤ Fintype.card F - 1) : ∑ g, monomial v (fun i => Fintype.card F - 1 - E i) g * f g ≠ 0 := by
  classical
  let top : σ → ℕ := fun _ => Fintype.card F - 1
  let total : (Ω → F) →ₗ[F] F := ∑ g, LinearMap.proj g
  have total_apply (f : Ω → F) : total f = ∑ g, f g := by simp [total]
  have total_monomial (E : σ → ℕ) : total (monomial v E) = ∏ i, ∑ x : F, x ^ E i := by
    rw [total_apply, Fintype.prod_sum]
    exact hv.sum_comp fun x => ∏ i, x i ^ E i
  have vanish : lighter v w (weight w top) ≤ LinearMap.ker total := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨E, hE : ∑ i, E i * w i < ∑ i, top i * w i, rfl⟩
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt hE
    exact (total_monomial E).trans
      (prod_eq_zero (mem_univ i) (FiniteField.sum_pow_lt_card_sub_one F _ (Nat.lt_of_mul_lt_mul_right hi)))
  have leads := (leads_monomial v w fun i => Fintype.card F - 1 - E i).mul hf
  rw [show (fun i => Fintype.card F - 1 - E i) + E = top from funext fun i => Nat.sub_add_cancel (reduced i)] at leads
  have same := LinearMap.mem_ker.1 (vanish leads)
  rw [map_sub, sub_eq_zero, total_monomial, total_apply] at same
  refine ne_of_eq_of_ne same (prod_ne_zero_iff.2 fun i _ => ?_)
  rw [FiniteField.sum_pow, ite_eq_left ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card, dvd_rfl⟩]
  simp

end Tanner.Twists
