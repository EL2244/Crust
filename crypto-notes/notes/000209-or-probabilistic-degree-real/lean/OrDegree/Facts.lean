import OrDegree.Background.Cube

/-!
# Section 3: conventions and four standard facts

A function on the cube has degree at most `k` (`HasCubeDegreeLE`) if some polynomial of degree at most `k` takes its
values. Where the argument looks at monomials, it uses the coefficients of the multilinear polynomial (`Multilinear`).
-/

noncomputable section

namespace OrDegree

open Finset Function

/-- A real multilinear polynomial, with one coefficient for each set of variables. -/
structure Multilinear (ι : Type) where
  coeff : Finset ι → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-! ## Monomials, derivatives and restrictions -/

namespace Multilinear

variable (Q : Multilinear ι) {S T W : Finset ι}

def eval (x : ι → Bool) : ℝ := ∑ S, Q.coeff S * ∏ i ∈ S, cubePoint x i

def monomials : Finset (Finset ι) := {S | Q.coeff S ≠ 0}

/-- The mixed partial derivative `∂_W Q`, as a function on the cube. -/
def deriv (W : Finset ι) (x : ι → Bool) : ℝ := ∑ S with W ⊆ S, Q.coeff S * ∏ i ∈ S \ W, cubePoint x i

/-- Set the variables outside `T` to `0`. -/
def restrict (T : Finset ι) : Multilinear ι := ⟨fun S => if S ⊆ T then Q.coeff S else 0⟩

@[simp] theorem deriv_empty : Q.deriv ∅ = Q.eval := by
  ext x
  simp [deriv, eval]

theorem deriv_insert {i : ι} (hi : i ∉ W) (x : ι → Bool) :
    Q.deriv (insert i W) x = Q.deriv W (update x i true) - Q.deriv W (update x i false) := by
  simp only [deriv, sum_filter, ← sum_sub_distrib, prod_cubePoint, insert_subset_iff]
  refine sum_congr rfl fun S _ => ?_
  have value (b : Bool) : (∀ j ∈ S \ W, update x i b j) ↔ (i ∈ S → b) ∧ ∀ j ∈ S \ insert i W, x j := by
    simp only [update_apply, mem_sdiff, mem_insert]
    grind
  simp only [value]
  generalize S \ insert i W = V
  by_cases h : i ∈ S <;> simp [h]

theorem deriv_origin (S : Finset ι) : Q.deriv S origin = Q.coeff S := by
  rw [deriv, sum_eq_single_of_mem S (by simp), Finset.sdiff_self, prod_empty, mul_one]
  intro S' hS' ne
  obtain ⟨i, hi⟩ : (S' \ S).Nonempty := sdiff_nonempty.2 fun h => ne (h.antisymm (mem_filter.1 hS').2)
  rw [prod_eq_zero hi rfl, mul_zero]

theorem eval_indicator (T : Finset ι) : Q.eval (· ∈ T) = ∑ S with S ⊆ T, Q.coeff S := by
  simp [eval, prod_cubePoint, sum_filter, subset_iff]

theorem eval_restrict (T : Finset ι) (x : ι → Bool) : (Q.restrict T).eval x = Q.eval fun i => i ∈ T && x i := by
  refine sum_congr rfl fun S _ => ?_
  simp only [restrict, prod_cubePoint]
  grind

variable {Q}

omit [DecidableEq ι] in
theorem mem_monomials : S ∈ Q.monomials ↔ Q.coeff S ≠ 0 := by simp [monomials]

theorem mem_monomials_restrict : S ∈ (Q.restrict T).monomials ↔ S ⊆ T ∧ S ∈ Q.monomials := by
  simp [mem_monomials, restrict]

theorem empty_mem_monomials (h : Q.eval origin ≠ 0) : ∅ ∈ Q.monomials := by
  rwa [mem_monomials, ← deriv_origin, deriv_empty]

omit [DecidableEq ι] in
/-- Passing to the multilinear polynomial does not increase the degree. -/
theorem exists_eval_eq {f : (ι → Bool) → ℝ} (hf : HasCubeDegreeLE f k) :
    ∃ Q : Multilinear ι, (∀ S ∈ Q.monomials, #S ≤ k) ∧ Q.eval = f := by
  obtain ⟨c, hc⟩ := hasCubeDegreeLE_iff_exists_sum.1 hf
  refine ⟨⟨fun S => if #S ≤ k then c S else 0⟩, by simp +contextual [mem_monomials], funext fun x => ?_⟩
  simp [hc, eval, sum_filter]

/-- **Lemma 3.1(a)**, as a bound on the degree of a derivative. -/
theorem degree_deriv (h : ∀ S ∈ Q.monomials, W ⊆ S → #S ≤ #W + k) : HasCubeDegreeLE (Q.deriv W) k := by
  refine HasDegreeLEIn.sum fun S hS => ?_
  by_cases zero : Q.coeff S = 0
  · simpa [zero] using HasDegreeLEIn.const 0
  · have sub : W ⊆ S := (mem_filter.1 hS).2
    have := h S (mem_monomials.2 zero) sub
    have := card_sdiff_add_card_eq_card sub
    exact ((HasDegreeLEIn.prod_coord _).const_mul _).mono (by omega)

/-- **Lemma 3.1(b).** Differentiating by further variables stays inside the cylinder along those variables. -/
theorem support_deriv_union (Q : Multilinear ι) (V W : Finset ι) :
    support (Q.deriv (V ∪ W)) ⊆ cylinder (support (Q.deriv W)) V := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert i V _ ih =>
    intro x hx
    obtain ⟨b, hb⟩ : ∃ b, Q.deriv (V ∪ W) (update x i b) ≠ 0 := by
      rw [insert_union, mem_support] at hx
      by_cases hi : i ∈ V ∪ W
      · exact ⟨x i, by rwa [update_eq_self, ← insert_eq_of_mem hi]⟩
      · by_contra! zero
        simp [deriv_insert Q hi, zero] at hx
    obtain ⟨y, hy, agree⟩ := ih hb
    refine ⟨y, hy, fun j hj => ?_⟩
    rw [mem_insert, not_or] at hj
    rw [agree j hj.2, update_of_ne hj.1]

/-- **Lemma 3.1(a)**, as a criterion for a derivative to be nonzero. -/
theorem support_deriv_nonempty (hS : S ∈ Q.monomials) (hW : W ⊆ S) : (support (Q.deriv W)).Nonempty := by
  have : origin ∈ support (Q.deriv (S ∪ W)) := by
    rwa [union_eq_left.2 hW, mem_support, deriv_origin, ← mem_monomials]
  obtain ⟨y, hy, -⟩ := Q.support_deriv_union S W this
  exact ⟨y, hy⟩

theorem exists_monomial_of_deriv_ne_zero {x : ι → Bool} (h : Q.deriv W x ≠ 0) : ∃ S ∈ Q.monomials, W ⊆ S := by
  obtain ⟨S, hS, ne⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨S, mem_monomials.2 (left_ne_zero_of_mul ne), (mem_filter.1 hS).2⟩

end Multilinear

/-! ## Supports -/

/-- **Lemma 3.1(c)**, the Schwartz–Zippel lemma on the cube. -/
theorem schwartz_zippel {F : Type*} [Field F] {f : (ι → Bool) → F} (hf : HasCubeDegreeLE f k)
    (ne : (support f).Nonempty) : 1 / 2 ^ k ≤ μ (support f) := by
  classical
  have count : 2 ^ Fintype.card ι ≤ #{x | f x ≠ 0} * 2 ^ k :=
    calc 2 ^ Fintype.card ι ≤ 2 ^ (Fintype.card ι - k) * 2 ^ k := by
          rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (hf.two_pow_le_card (support_nonempty_iff.1 ne))
  change _ ≤ (unif (ι → Bool)).pr fun x => f x ≠ 0
  rw [pr_unif, Fintype.card_fun, Fintype.card_bool, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast count

/-- `B` is the support of a real polynomial of degree at most `k`. -/
def IsSupport (k : ℕ) (B : Set (ι → Bool)) : Prop := ∃ Q : (ι → Bool) → ℝ, HasCubeDegreeLE Q k ∧ support Q = B

/-- A generic linear combination of two polynomials is nonzero wherever one of them is. -/
theorem IsSupport.union {B B' : Set (ι → Bool)} (hB : IsSupport k B) (hB' : IsSupport k B') :
    IsSupport k (B ∪ B') := by
  obtain ⟨Q, hQ, rfl⟩ := hB
  obtain ⟨Q', hQ', rfl⟩ := hB'
  obtain ⟨α, generic⟩ := Infinite.exists_notMem_finset (univ.image fun x => -Q x / Q' x)
  refine ⟨fun x => Q x + α * Q' x, hQ.add (hQ'.const_mul α), Set.ext fun x => ?_⟩
  by_cases h : Q' x = 0
  · simp [h]
  · refine iff_of_true (fun zero => generic (mem_image.2 ⟨x, mem_univ x, ?_⟩)) (Or.inr h)
    rw [div_eq_iff h]
    linarith [show Q x + α * Q' x = 0 from zero]

/-- **Lemma 3.1(d).** A union of supports of degree `k` is a support of degree `k`. -/
theorem IsSupport.biUnion {α : Type*} {s : Finset α} {B : α → Set (ι → Bool)} (h : ∀ a ∈ s, IsSupport k (B a)) :
    IsSupport k {x | ∃ a ∈ s, x ∈ B a} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, .const 0, by simp⟩
  | insert a s _ ih =>
    simp only [mem_insert, exists_eq_or_imp, forall_eq_or_imp] at h ⊢
    exact h.1.union (ih h.2)

/-- **A support over any field of characteristic zero is a real support.** Applying a `ℚ`-linear map `F → ℚ` to the
coefficients keeps every zero, and some such map keeps any one nonzero value. This takes the place of the linear system in
the proof of Lemma 6.1. -/
theorem isSupport_of_charZero {F : Type*} [Field F] [CharZero F] {f : (ι → Bool) → F} (hf : HasCubeDegreeLE f k) :
    IsSupport k (support f) := by
  choose! φ keeps using fun x (hx : f x ≠ 0) => Module.Projective.exists_dual_eq_one ℚ hx
  obtain ⟨c, hc⟩ := hasCubeDegreeLE_iff_exists_sum.1 hf
  have degree (x) : HasCubeDegreeLE (fun y => (φ x (f y) : ℝ)) k := by
    refine hasCubeDegreeLE_iff_exists_sum.2 ⟨fun S => φ x (c S), fun y => ?_⟩
    rw [hc, map_sum, Rat.cast_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [prod_cubePoint]
    split_ifs <;> simp
  have union : support f = {y | ∃ x ∈ univ, y ∈ support fun y => (φ x (f y) : ℝ)} :=
    Set.ext fun y => ⟨fun hy => ⟨y, by simp [keeps y hy]⟩, fun ⟨x, _, h⟩ zero => h (by simp [zero])⟩
  exact union ▸ .biUnion fun x _ => ⟨_, degree x, rfl⟩

theorem isSupport_supp {F : Type*} [Field F] [CharZero F] {Q : MvPolynomial ι F} (h : MvPolynomial.totalDegree Q ≤ k) :
    IsSupport k (supp Q) := isSupport_of_charZero (.of_eval h)

end OrDegree
