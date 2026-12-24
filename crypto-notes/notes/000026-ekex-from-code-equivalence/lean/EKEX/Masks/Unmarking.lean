import EKEX.Masks.Preparations

/-! # Letting the permutation move one more coordinate

An observer sees a code and a shuffled copy. If she noticed that the shuffle also moves the marked coordinate `a`, we could
test whether `o` corresponds to `o'`: put `o` in the place of `a` in the first code, put `o'` there in the second, and shuffle
the rest of both. -/

noncomputable section
namespace EKEX.Masks
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {O : Observers} {T T' τ ε ρ : ℝ} {h j q : ℕ}
  {pair : Fin q × Bool ↪ I} {A : Finset I} {a : I} {r : Code p I → Code p I → ℝ}

/-- `r` is the bias of an observer of two codes. It stays in an interval of length `2 ρ` and reads these pairs of coordinates
through their sums. -/
structure PairTest (O : Observers) (T ρ : ℝ) (pair : Fin q × Bool ↪ I) (r : Code p I → Code p I → ℝ) : Prop where
  bias : O.Bias (fun x : Code p I × Code p I => r x.1 x.2) T
  range : ∀ U V U' V', r U V - r U' V' ≤ 2 * ρ
  reads : ∀ U V U' V', keptBy pair U = keptBy pair U' → keptBy pair V = keptBy pair V' → r U V = r U' V'

theorem PairTest.mono (test : PairTest O T ρ pair r) (le : T ≤ T') : PairTest O T' ρ pair r :=
  { test with bias := O.mono test.bias le }

theorem PairTest.nonneg (test : PairTest O T ρ pair r) : 0 ≤ ρ := by linarith [test.range ⊥ ⊥ ⊥ ⊥]

/-- The mean bias on a uniform code and a copy that is shuffled outside `A`. -/
def onCopies (h : ℕ) (A : Finset I) (r : Code p I → Code p I → ℝ) : ℝ :=
  (shuffle A).ex fun π => (randomCode p I h).ex fun U => r U (U.restrict π)

/-- The code with its coordinate put in the place of `a`, and shuffled outside `A` and `a`. -/
def placed (A : Finset I) (a : I) (x : Pointed p I) : Law (Code p I) :=
  (shuffle (insert a A)).map fun π => x.code.restrict ⇑(Equiv.swap a x.point * π)

/-- The coordinate distinguisher made from `r`. -/
def placing (A : Finset I) (a : I) (r : Code p I → Code p I → ℝ) (x y : Pointed p I) : ℝ :=
  (placed A a x).ex fun U => (placed A a y).ex fun V => r U V

theorem placed_permute (ha : a ∉ A) {π : Equiv.Perm I} (fix : ∀ i ∈ A, π i = i) {x : Pointed p I} (hx : x.point ∉ A) :
    placed A a (x.permute π) = placed A a x := by
  refine Law.ext' fun φ => ?_
  simp only [placed, Law.ex_map, Pointed.permute, restrict_mul, ← mul_assoc]
  refine ex_shuffle_congr (fun i hi => ?_) fun σ => φ (x.code.restrict σ)
  rcases Finset.mem_insert.1 hi with rfl | hi
  · simp
  · rw [Equiv.Perm.mul_apply, swap_fixes ha (apply_notMem (inv_fixes fix) hx) i hi, fix i hi, swap_fixes ha hx i hi]

theorem ex_sub_ex_le {α β : Type} {μ : Law α} {ν : Law β} {φ : α → ℝ} {ψ : β → ℝ} {c : ℝ} (le : ∀ a b, φ a - ψ b ≤ c) :
    μ.ex φ - ν.ex ψ ≤ c := by
  obtain ⟨a, ha⟩ := μ.exists_ex_le φ
  obtain ⟨b, hb⟩ := ν.exists_le_ex ψ
  linarith [le a b]

theorem distinguisher_placing (bias : O.Bias (fun x : Code p I × Code p I => r x.1 x.2) T) (short : Fintype.card I ≤ 2 ^ 14)
    (ha : a ∉ A) : O.Distinguisher (T + overhead) A (placing A a r) where
  bias := by
    simpa only [placing, placed, Law.ex_bind, Law.ex_map] using bias_after bias (cheap_placing short (insert a A) a)
  left _ _ _ fix hx := by rw [placing, placed_permute ha fix hx, placing]
  right _ _ _ fix hy := by rw [placing, placed_permute ha fix hy, placing]

/-- The distinguisher shows the observer a copy in which the coordinate `σ a` has gone to the place of `a`. -/
theorem ex_placing (ha : a ∉ A) {σ : Equiv.Perm I} (fix : ∀ i ∈ A, σ i = i) :
    ((randomCode p I h).ex fun U => placing A a r ⟨U, a⟩ ⟨U, σ a⟩) =
      (shuffle (insert a A)).ex fun π => (shuffle (insert a A)).ex fun π' =>
        (randomCode p I h).ex fun U => r U (U.restrict ⇑(π⁻¹ * (σ * π'))) := by
  have same : ∀ i ∈ insert a A, Equiv.swap a (σ a) i = σ i := fun i hi => by
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp
    · rw [swap_fixes ha (apply_notMem fix ha) i hi, fix i hi]
  have one (π : Equiv.Perm I) : Equiv.swap a a * π = π := by ext; simp
  simp only [placing, placed, Law.ex_map, one]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun π => ?_
  rw [Law.ex_comm, ex_shuffle_congr same fun κ => (randomCode p I h).ex fun U => r (U.restrict π) (U.restrict κ)]
  refine Law.ex_congr _ fun π' => ?_
  rw [← ex_randomCode_restrict π fun U => r U (U.restrict ⇑(π⁻¹ * (σ * π')))]
  simp only [restrict_mul, mul_inv_cancel_left]

/-- **One marked coordinate.** If coordinates cannot be matched, it does not matter whether the shuffle moves `a`. -/
theorem unmark (hard : O.Unmatchable p (T + overhead) (Fintype.card I) h j q τ ε) (short : Fintype.card I ≤ 2 ^ 14)
    (test : PairTest O T ρ pair r) (few : A.card ≤ j) (marked : ∀ k, pair k ∈ A) (ha : a ∉ A) :
    |onCopies h (insert a A) r - onCopies h A r| ≤ τ * ρ + ε := by
  have right : onCopies h (insert a A) r = (randomCode p I h).ex fun U => placing A a r ⟨U, a⟩ ⟨U, a⟩ := by
    refine Eq.trans ?_ (ex_placing (σ := 1) ha fun _ _ => rfl).symm
    refine (Law.ex_const (shuffle (insert a A)) _).symm.trans (Law.ex_congr_support _ fun π hπ => ?_)
    simp only [one_mul]
    exact (ex_shuffle_left (inv_fixes (fixes_of_mem hπ)) _).symm
  have random : onCopies h A r = (shuffle A).ex fun σ => (randomCode p I h).ex fun U => placing A a r ⟨U, a⟩ ⟨U, σ a⟩ := by
    rw [Law.ex_congr_support (shuffle A) fun σ hσ => ex_placing (r := r) (h := h) ha (fixes_of_mem hσ), Law.ex_comm]
    refine (Law.ex_const (shuffle (insert a A)) _).symm.trans (Law.ex_congr_support _ fun π hπ => ?_)
    rw [Law.ex_comm]
    refine (Law.ex_const (shuffle (insert a A)) _).symm.trans (Law.ex_congr_support _ fun π' hπ' => ?_)
    exact ((ex_shuffle_right (fun i hi => fixes_of_mem hπ' i (Finset.mem_insert_of_mem hi))
      fun κ => (randomCode p I h).ex fun U => r U (U.restrict ⇑(π⁻¹ * κ))).trans
      (ex_shuffle_left (inv_fixes fun i hi => fixes_of_mem hπ i (Finset.mem_insert_of_mem hi))
        fun κ => (randomCode p I h).ex fun U => r U (U.restrict κ))).symm
  rw [right, random, ← Law.ex_const (shuffle A) ((randomCode p I h).ex _), ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun σ hσ => ?_)
  have unmarked := apply_notMem (fixes_of_mem hσ) ha
  by_cases same : a = σ a
  · rw [← same, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hard.1 test.nonneg) hard.2.1
  rw [← Law.ex_sub]
  refine hard.2.2 I A (placing A a r) a (σ a) pair ρ rfl few (distinguisher_placing test.bias short ha) ha unmarked same marked ?_ ?_
  · intro U V kept
    have step {o : I} (ho : o ∉ A) {π} (hπ : π ∈ (shuffle (insert a A)).support) :
        keptBy pair (U.restrict ⇑(Equiv.swap a o * π)) = keptBy pair (V.restrict ⇑(Equiv.swap a o * π)) := by
      have fix (k) : (Equiv.swap a o * π) (pair k) = pair k := by
        rw [Equiv.Perm.mul_apply, fixes_of_mem hπ _ (Finset.mem_insert_of_mem (marked k)), swap_fixes ha ho _ (marked k)]
      rw [keptBy_restrict fix, keptBy_restrict fix, kept]
    simp only [gap, placing, placed, Law.ex_map]
    exact congrArg₂ (· - ·)
      (Law.ex_congr_support _ fun _ hπ => Law.ex_congr_support _ fun _ hπ' => test.reads _ _ _ _ (step ha hπ) (step ha hπ'))
      (Law.ex_congr_support _ fun _ hπ => Law.ex_congr_support _ fun _ hπ' => test.reads _ _ _ _ (step ha hπ) (step unmarked hπ'))
  · exact fun U => abs_sub_le_iff.2 ⟨ex_sub_ex_le fun _ _ => ex_sub_ex_le fun _ _ => test.range _ _ _ _,
      ex_sub_ex_le fun _ _ => ex_sub_ex_le fun _ _ => test.range _ _ _ _⟩

/-- The coordinates of `S`, one after another. -/
theorem unmark_all {τ ε : ℕ → ℝ} (short : Fintype.card I ≤ 2 ^ 14) (test : PairTest O T ρ pair r) (marked : ∀ k, pair k ∈ A)
    (S : Finset I) (apart : Disjoint S A)
    (hard : ∀ i < S.card, O.Unmatchable p (T + overhead) (Fintype.card I) h (A.card + i) q (τ i) (ε i)) :
    |onCopies h (S ∪ A) r - onCopies h A r| ≤ (∑ i ∈ Finset.range S.card, τ i) * ρ + ∑ i ∈ Finset.range S.card, ε i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.disjoint_insert_left] at apart
    rw [Finset.card_insert_of_notMem ha] at hard ⊢
    have earlier := ih apart.2 fun i hi => hard i (by omega)
    have last := unmark (A := S ∪ A) (a := a) (hard S.card (by omega)) short test
      ((Finset.card_union_le _ _).trans (by omega)) (fun k => Finset.mem_union_right _ (marked k)) (by simp [ha, apart.1])
    rw [Finset.insert_union, Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [abs_sub_le (onCopies h (insert a (S ∪ A)) r) (onCopies h (S ∪ A) r) (onCopies h A r)]

end EKEX.Masks
