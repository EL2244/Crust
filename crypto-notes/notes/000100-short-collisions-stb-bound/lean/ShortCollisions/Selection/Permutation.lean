import ShortCollisions.Selection.Table

/-!
# Holes in a permutation

The rest of a permutation's table reveals which values are in the holes, though not in what order. That is harmless if those values
are spread evenly over the vertices. With `R ≫ L T` labels they are, since every vertex has many holes at either end of its edges.
-/

noncomputable section
namespace ShortCollisions.Selection
open Fintype Cryptography
open Real (exp exp_pos exp_add exp_neg exp_le_exp exp_one_lt_three two_mul_le_exp exp_neg_one_lt_half)

variable {G V : Type} [Fintype G] [Fintype V] [Nonempty V] {T : ℕ} {L ρ : ℝ}

/-- Given some entries of a permutation, the answer to a new query is uniform among the free ends of the other entries. -/
theorem ex_free_end_le {X : Type} [Fintype X] (π : Equiv.Perm X) {A : X → Prop} {q : Bool × X} (hidden : ¬A (inputOf π q))
    {g : X → ℝ} (nonneg : ∀ x, 0 ≤ g x) :
    count (¬A ·) * (((unif (Equiv.Perm X)).cond fun π' => ∀ x, A x → π' x = π x).ex fun π' => g (bothWays π' q)) ≤
      ∑ x, ind (¬A x) * g ((if q.1 then π else 1) x) := by
  classical
  have possible : 0 < (unif (Equiv.Perm X)).pr fun π' => ∀ x, A x → π' x = π x := pr_unif_pos ⟨π, fun _ _ => rfl⟩
  generalize hμ : ((unif (Equiv.Perm X)).cond fun π' => ∀ x, A x → π' x = π x) = μ
  have next {a b : X} (ha : ¬A a) (hb : ¬A b) : count (¬A ·) * μ.pr (· a = π b) = 1 := by
    have next := pr_perm_next (S := Finset.univ.filter A) (x := fun x => x) (y := π) π.injective.injOn (a := a) (b := π b)
      (fun x hx e => ha (e ▸ (Finset.mem_filter.1 hx).2)) fun x hx e => hb (π.injective e ▸ (Finset.mem_filter.1 hx).2)
    rw [← Finset.card_compl, ← count_mem] at next
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at next
    rw [← hμ, Law.pr_cond possible, ← mul_div_assoc, div_eq_one_iff_eq possible.ne', ← next]
    exact congrArg _ (Law.pr_congr _ fun _ => and_comm)
  -- Every free end is equally likely, and nothing else is possible.
  have uniform {x : X} (hx : ¬A x) : count (¬A ·) * μ.pr (bothWays · q = (if q.1 then π else 1) x) = 1 := by
    obtain ⟨_ | _, y⟩ := q
    · refine Eq.trans (congrArg _ (Law.pr_congr _ fun π' => ?_)) (next hx hidden)
      change π'.symm y = x ↔ π' x = π (π.symm y)
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq, eq_comm]
    · exact next hidden hx
  have free (π') (h : π' ∈ μ.support) : ∃ x, ¬A x ∧ bothWays π' q = (if q.1 then π else 1) x := by
    have agree := ((Law.mem_support_cond possible).1 (hμ ▸ h)).2
    obtain ⟨_ | _, y⟩ := q
    · refine ⟨π'.symm y, fun known => hidden ?_, rfl⟩
      have : π.symm y = π'.symm y := by rw [Equiv.symm_apply_eq, ← agree _ known, Equiv.apply_symm_apply]
      exact (congrArg A this).mpr known
    · refine ⟨π.symm (π' y), fun known => hidden ?_, (π.apply_symm_apply _).symm⟩
      exact (congrArg A (π'.injective ((agree _ known).trans (π.apply_symm_apply _)))).mp known
  calc _ ≤ count (¬A ·) * μ.ex fun π' =>
        ∑ x, ind (¬A x) * (ind (bothWays π' q = (if q.1 then π else 1) x) * g ((if q.1 then π else 1) x)) := by
        refine mul_le_mul_of_nonneg_left (μ.ex_mono_support fun π' h => ?_) (count_nonneg _)
        obtain ⟨x, hx, e⟩ := free π' h
        refine le_trans ?_ (Finset.single_le_sum
          (fun _ _ => mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (nonneg _))) (Finset.mem_univ x))
        rw [ind_of hx, ind_of e, one_mul, one_mul, e]
    _ = _ := by
        simp only [Law.ex_sum, Law.ex_const_mul, Law.ex_mul_const, ex_ind, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => (mul_left_comm _ _ _).trans (ind_mul_congr fun hx => ?_)
        rw [← mul_assoc, uniform hx, one_mul]

/-- The ends of the entries in `free` are spread evenly over the vertices, as far as moderate bets can tell. -/
def Balanced (T : ℕ) (e : Equiv.Perm (G × V)) (free : G × V → Prop) : Prop :=
  ∀ f : V → ℝ, (∀ v, 1 ≤ f v) → (∀ v, f v ≤ 2 * T) → ∑ x, ind (free x) * f (e x).2 ≤ count free * (64 * (unif V).ex f)

/-- **Random holes are balanced**, by Chernoff's bound for each vertex and for their total number. -/
theorem pr_unbalanced_le (hL : 1 ≤ L) (vertices : card V ≤ exp L) (labels : 2 ^ 10 * L * T ≤ card G) (e : Equiv.Perm (G × V))
    {K : G × V → Prop} (few : 2 * count K ≤ card V) {p : G × V → ℝ} (dense : 1 ≤ ρ * T) (lower : ∀ x, ρ ≤ p x)
    (upper : ∀ x, p x ≤ 1) (tilt : ∑ x, (p x - ρ) ≤ ρ * card V) :
    ((holes p).pr fun z => ¬Balanced T e fun x => z x ∧ ¬K x) ≤ exp (-L) + exp (-L) := by
  classical
  have hT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at dense))
  have pos : 0 < ρ := by nlinarith
  have hN : (1 : ℝ) ≤ card V := Nat.one_le_cast.2 card_pos
  have h0 (x) : 0 ≤ p x := pos.le.trans (lower x)
  have wide : 4 * (T : ℝ) ≤ card G := by nlinarith
  have many : 8 * L ≤ ρ * card G := by nlinarith [mul_le_mul_of_nonneg_left labels pos.le]
  -- Two things can go wrong: some vertex has too many holes, or there are too few in all.
  refine (Law.pr_le_add _
    (F := fun z => ∃ v, 2 * (∑ x, ind ((e x).2 = v) * p x) + 2 * L ≤ 1 * count fun x => z x ∧ (e x).2 = v)
    (G := fun z => L - (∑ x, ind (¬K x) * p x) / 2 ≤ -1 * count fun x => z x ∧ ¬K x) fun z uneven => ?_).trans (add_le_add ?_ ?_)
  · by_contra typical
    simp only [not_or, not_exists, not_le, one_mul] at typical
    refine uneven fun f one_le moderate => ?_
    have mean := (unif V).const_le_ex one_le
    have total := sum_eq_card_mul_ex_unif f
    have by_vertex (w : G × V → ℝ) : ∑ x, w x * f (e x).2 = ∑ v, (∑ x, ind ((e x).2 = v) * w x) * f v := by
      simp only [Finset.sum_mul]
      exact (Finset.sum_congr rfl fun x _ => by simp [ind_eq_ite]).trans Finset.sum_comm
    -- If neither happens, the bets on the holes add up to little more than twice their expectation,
    have bets : ∑ x, ind (z x ∧ ¬K x) * f (e x).2 ≤ 2 * ∑ x, p x * f (e x).2 + 2 * L * ∑ v, f v := by
      rw [by_vertex, by_vertex p, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have : ∑ x, ind ((e x).2 = v) * ind (z x ∧ ¬K x) ≤ count fun x => z x ∧ (e x).2 = v :=
        Finset.sum_le_sum fun x _ => (ind_and _ _).ge.trans (ind_mono fun h => ⟨h.2.1, h.1⟩)
      linarith [mul_le_mul_of_nonneg_right (this.trans (typical.1 v).le) (zero_le_one.trans (one_le v))]
    have expected : ∑ x, p x * f (e x).2 ≤ ρ * ∑ x, f (e x).2 + (∑ x, (p x - ρ)) * (2 * T) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => by linarith [mul_le_mul_of_nonneg_left (moderate (e x).2) (sub_nonneg.2 (lower x))]
    have all : ∑ x, f (e x).2 = card G * ∑ v, f v := by
      rw [Equiv.sum_comp e fun y => f y.2, Fintype.sum_prod_type]; simp
    -- and there are enough holes to share that sum.
    have plenty : ρ * (card G * card V - count K) ≤ ∑ x, ind (¬K x) * p x := by
      rw [← Nat.cast_mul, ← card_prod, ← count_true, count, count, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by by_cases h : K x <;> simp [h, lower x]
    have hρN : 0 ≤ ρ * card V := by positivity
    have number : ρ * card G * card V ≤ 8 * count fun x => z x ∧ ¬K x := by
      linarith [typical.2, mul_le_mul_of_nonneg_left few pos.le, mul_le_mul_of_nonneg_left hN (show 0 ≤ ρ * card G by positivity),
        mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ card G by linarith) hρN]
    rw [all, total] at expected
    rw [total] at bets
    have nonneg : 0 ≤ ρ * card G * card V := by positivity
    linarith [mul_le_mul_of_nonneg_right number (zero_le_one.trans mean), mul_le_mul_of_nonneg_left mean nonneg,
      mul_le_mul_of_nonneg_right tilt (zero_le_one.trans hT), mul_le_mul_of_nonneg_left wide hρN,
      mul_le_mul_of_nonneg_right many (mul_nonneg (zero_le_one.trans hN) (zero_le_one.trans mean))]
  · refine (Law.pr_exists_le_card_mul_const _ (p := exp (-(2 * L))) fun v =>
      (pr_count_holes_le h0 upper (fun x => (e x).2 = v) 1 _).trans (exp_le_exp.2 ?_)).trans ?_
    · have : 0 ≤ ∑ x, ind ((e x).2 = v) * p x := Finset.sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (h0 x)
      linarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le this]
    · exact (mul_le_mul_of_nonneg_right vertices (exp_pos _).le).trans (by rw [← exp_add, exp_le_exp]; linarith)
  · refine (pr_count_holes_le h0 upper (¬K ·) (-1) _).trans (exp_le_exp.2 ?_)
    have : 0 ≤ ∑ x, ind (¬K x) * p x := Finset.sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (h0 x)
    linarith [mul_le_mul_of_nonneg_right exp_neg_one_lt_half.le this]

variable [Nonempty G]

variable (G V) in
/-- The table of a random permutation. -/
abbrev permutationTable : Table (randomPermutation G V) (G × V) where
  value π := π
  entry := inputOf
  answer_eq_iff π π' q := bothWays_eq_iff_inputOf π' π q
  entry_congr π π' q h := by obtain ⟨_ | _, x⟩ := q; exacts [h, rfl]
  entry_eq_iff := inputOf_eq_iff

/-- A random permutation with enough labels hides the answer vertices of its holes. -/
theorem permutationTable_hides (hL : 1 ≤ L) (vertices : card V ≤ exp L) (labels : 2 ^ 10 * L * T ≤ card G) :
    (permutationTable G V).Hides T L := by
  intro π q K few unknown ρ p dense lower upper tilt sure
  refine le_trans (Law.pr_mono_support _ fun z hz => mt fun even f one_le moderate => ?_)
    ((pr_unbalanced_le hL vertices labels (if q.1 then π else 1) few dense lower upper tilt).trans ?_)
  · have free (x) : ¬(z x = false ∨ K x) ↔ z x ∧ ¬K x := by simp
    have hole : z (inputOf π q) ∧ ¬K (inputOf π q) := ⟨hole_of_sure sure hz, unknown⟩
    have uniform := ex_free_end_le π (A := fun x => z x = false ∨ K x) ((free _).2 hole) (g := fun y => f y.2)
      fun y => zero_le_one.trans (one_le y.2)
    simp only [free] at uniform
    exact le_of_mul_le_mul_left (uniform.trans (even f one_le moderate))
      (one_pos.trans_le (one_le_count (p := fun x => z x ∧ ¬K x) hole))
  · rw [exp_neg, ← two_mul, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos L) (by linarith), one_mul]
    exact two_mul_le_exp

end ShortCollisions.Selection
