import OptimalRounds.Sparse.SlowBiases

/-!
# Functions of a few words

A function that forgets a large set `K` of words is, off the tuples with a collision on `K`, a function of the other
words. By the birthday bound, a function of the other words has very little of its length on those tuples.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open scoped RealInnerProductSpace

/-! ## Restriction to a set of tuples -/

section
variable {Ω : Type}

open Classical in
/-- Multiplication by the indicator function of `P`. -/
def restrict (P : Ω → Prop) : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω where
  toFun f := .toLp 2 fun x => if P x then f x else 0
  map_add' f g := by ext x; by_cases h : P x <;> simp [h]
  map_smul' c f := by ext x; by_cases h : P x <;> simp [h]

theorem restrict_apply (P : Ω → Prop) (f : EuclideanSpace ℝ Ω) (x : Ω) [Decidable (P x)] :
    restrict P f x = if P x then f x else 0 := by
  by_cases h : P x <;> simp [restrict, h]

theorem restrict_eq_self {P : Ω → Prop} {f : EuclideanSpace ℝ Ω} (h : ∀ x, ¬P x → f x = 0) : restrict P f = f := by
  classical
  ext x
  by_cases hx : P x <;> simp [restrict_apply, hx, h]

variable [Fintype Ω]

theorem isProjection_restrict (P : Ω → Prop) : (restrict P).IsSymmetricProjection := by
  classical
  refine ⟨LinearMap.ext fun f => restrict_eq_self fun x hx => by rw [restrict_apply, ite_eq_right hx], fun f g => ?_⟩
  simp only [inner_eq_sum, restrict_apply, ite_mul, mul_ite, zero_mul, mul_zero]

theorem sq_norm_restrict (P : Ω → Prop) [DecidablePred P] (f : EuclideanSpace ℝ Ω) :
    ‖restrict P f‖ ^ 2 = ∑ x, if P x then f x ^ 2 else 0 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [restrict_apply, h]

/-- The union bound. -/
theorem sq_norm_restrict_le {ι : Type} {P : Ω → Prop} (s : Finset ι) (Q : ι → Ω → Prop) (f : EuclideanSpace ℝ Ω) {c : ℝ}
    (covers : ∀ x, P x → ∃ i ∈ s, Q i x) (each : ∀ i ∈ s, ‖restrict (Q i) f‖ ^ 2 ≤ c) :
    ‖restrict P f‖ ^ 2 ≤ #s * c := by
  classical
  refine le_trans ?_ ((sum_le_sum each).trans_eq (by simp))
  simp only [sq_norm_restrict]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have nonneg : ∀ i ∈ s, 0 ≤ if Q i x then f x ^ 2 else 0 := fun i _ => by split_ifs <;> positivity
  split_ifs with h
  · obtain ⟨i, hi, hx⟩ := covers x h
    exact (ite_eq_left hx).ge.trans (single_le_sum nonneg hi)
  · exact sum_nonneg nonneg

end

/-! ## Sets of words -/

variable {Pos : Type} [Fintype Pos] [DecidableEq Pos] {b t : ℕ} {K K' : Finset Pos}
  {u v : TupleSpace (State Pos b) t}

/-- The words of `x` in `A`, with zeros elsewhere. -/
def keep (A : Finset Pos) (x : State Pos b) : State Pos b := A.piecewise x 0

/-- The states, differences or masks that vanish outside `A`. -/
def statesOn (b : ℕ) (A : Finset Pos) : Finset (State Pos b) := Fintype.piFinset fun i => if i ∈ A then univ else {0}

theorem mem_statesOn {A : Finset Pos} {x : State Pos b} : x ∈ statesOn b A ↔ ∀ i ∉ A, x i = 0 := by
  rw [statesOn, Fintype.mem_piFinset]
  exact forall_congr' fun i => by by_cases h : i ∈ A <;> simp [h]

theorem card_statesOn (b : ℕ) (A : Finset Pos) : #(statesOn b A) = (2 ^ b) ^ #A := by
  simp [statesOn, apply_ite Finset.card]

/-- `u` does not depend on the words in `K`. -/
def Ignores (K : Finset Pos) (u : TupleSpace (State Pos b) t) : Prop :=
  ∀ x y, (∀ j, ∀ i ∉ K, x j i = y j i) → u x = u y

omit [Fintype Pos] [DecidableEq Pos] in
theorem Ignores.mono (h : Ignores K u) (sub : K' ⊆ K) : Ignores K' u := fun x y same =>
  h x y fun j i hi => same j i fun h => hi (sub h)

/-- Two given states agree on `K` with probability `q ^ (-|K|)`, whatever the other words are. -/
theorem Ignores.sq_norm_agree (hu : Ignores K u) {j j' : Fin t} (ne : j ≠ j') :
    ‖restrict (fun x => ∀ i ∈ K, x j i = x j' i) u‖ ^ 2 = ‖u‖ ^ 2 / (2 ^ b) ^ #K := by
  -- Adding `δ` to state `j` shows that every difference `δ` on `K` is as likely as zero.
  have shift : ∀ δ ∈ statesOn b K, ‖restrict (fun x => ∀ i ∈ K, x j i = x j' i) u‖ ^ 2 =
      ∑ x, if keep K (x j' - x j) = δ then u x ^ 2 else 0 := fun δ hδ => by
    rw [mem_statesOn] at hδ
    rw [sq_norm_restrict, ← Equiv.sum_comp (Equiv.addRight (Pi.single j δ))]
    refine sum_congr rfl fun x _ => if_congr ?_ (congrArg (· ^ 2) (hu _ _ fun l i hi => ?_)) rfl
    · rw [funext_iff (g := δ)]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ K
      · simp [keep, hi, ne.symm, sub_eq_iff_eq_add', eq_comm (a := x j' i)]
      · simp [keep, hi, hδ i hi]
    · by_cases hl : l = j <;> simp [hl, hδ i hi]
  have mem (x : State Pos b) : keep K x ∈ statesOn b K := mem_statesOn.2 fun _ hi => ite_eq_right hi
  have total := sum_congr rfl shift
  rw [sum_comm, sum_const, card_statesOn] at total
  simp only [sum_ite_eq, mem, ite_true, ← EuclideanSpace.real_norm_sq_eq] at total
  rw [← total, nsmul_eq_mul]
  push_cast
  field_simp

/-- The part of a function that lies on the tuples with a collision on `K`. -/
abbrev onCollisions (K : Finset Pos) : TupleSpace (State Pos b) t →ₗ[ℝ] TupleSpace (State Pos b) t :=
  restrict fun x => ¬DistinctOn K x

/-- A union bound over the pairs of states. -/
theorem sq_norm_onCollisions_le {c : ℝ} (hc : 0 ≤ c)
    (pair : ∀ j j', j ≠ j' → ‖restrict (fun x => ∀ i ∈ K, x j i = x j' i) u‖ ^ 2 ≤ c) :
    ‖onCollisions K u‖ ^ 2 ≤ t ^ 2 * c := by
  refine (sq_norm_restrict_le (c := c) {p : Fin t × Fin t | p.1 ≠ p.2}
    (fun p (x : Fin t → State Pos b) => ∀ i ∈ K, x p.1 i = x p.2 i) u (fun x collision => ?_) fun p hp => ?_).trans ?_
  · simp only [DistinctOn, not_forall] at collision
    obtain ⟨j, j', agree, ne⟩ := collision
    exact ⟨(j, j'), mem_filter.2 ⟨mem_univ _, ne⟩, agree⟩
  · exact pair p.1 p.2 (mem_filter.1 hp).2
  · gcongr
    exact_mod_cast (card_le_univ _).trans_eq (by simp [sq])

/-- **The birthday bound.** -/
theorem Ignores.sq_norm_onCollisions_le (hu : Ignores K u) :
    ‖onCollisions K u‖ ^ 2 ≤ t ^ 2 / (2 ^ b) ^ #K * ‖u‖ ^ 2 :=
  (Sparse.sq_norm_onCollisions_le (by positivity) fun _ _ ne => (hu.sq_norm_agree ne).le).trans_eq (by ring)

/-- A function that forgets `K` agrees, off the collisions, with a function that ignores `K` and is not much longer. -/
theorem Forgets.exists_ignores (hv : Forgets K v) (rare : (t : ℝ) ^ 2 / (2 ^ b) ^ #K ≤ 1 / 2) :
    ∃ u, Ignores K u ∧ (∀ x, DistinctOn K x → v x = u x) ∧ ‖u‖ ≤ 2 * ‖v‖ := by
  classical
  have same_iff (x y : Fin t → State Pos b) : keep Kᶜ ∘ x = keep Kᶜ ∘ y ↔ ∀ j, ∀ i ∉ K, x j i = y j i := by
    rw [funext_iff]
    refine forall_congr' fun j => funext_iff.trans (forall_congr' fun i => ?_)
    by_cases hi : i ∈ K <;> simp [keep, hi]
  have factors : FactorsThrough (fun x : {x : Fin t → State Pos b // DistinctOn K x} => v x.1) (keep Kᶜ ∘ ·.1) :=
    fun ⟨x, hx⟩ ⟨y, hy⟩ same => hv x y hx hy ((same_iff x y).1 same)
  obtain ⟨value, factored⟩ := (factorsThrough_iff _).1 factors
  let u : TupleSpace (State Pos b) t := .toLp 2 fun x => value (keep Kᶜ ∘ x)
  have ignores : Ignores K u := fun x y same => congrArg value ((same_iff x y).2 same)
  have agrees (x) (hx : DistinctOn K x) : v x = u x := congrFun factored ⟨x, hx⟩
  clear_value u
  have split : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖onCollisions K u‖ ^ 2 := by
    rw [sq_norm_restrict, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : DistinctOn K x <;> simp [hx, agrees, sq_nonneg]
  have birthday := ignores.sq_norm_onCollisions_le.trans (mul_le_mul_of_nonneg_right rare (sq_nonneg _))
  exact ⟨u, ignores, agrees, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith [sq_nonneg ‖v‖])⟩

end OptimalRounds.Sparse
