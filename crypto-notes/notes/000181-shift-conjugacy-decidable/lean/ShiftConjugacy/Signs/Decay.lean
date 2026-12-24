import ShiftConjugacy.Reducible.Blocks
/-!
# Negative entries die out

The estimate behind Lemma 14.1. Let y_n be a column of (RS)^n R, on the vertices U that a piece K of RS reaches. Suppose
that y_n is non-negative below K, and that the sign of R at K is not negative. Then some y_n is non-negative on K too.

Otherwise the positive and the negative part of y_n have comparable sizes. So a fixed fraction of the negative part
cancels at each step (`cancels`), and y_n grows exponentially more slowly than the number of paths in K (`decays`). But
S y_n is a column of (SR)^(n+1), which grows at least as fast as that number (`keeps_up`).
-/
namespace ShiftConjugacy.Signs
open Matrix Finset Components
variable {ι κ : Type} {U K : Finset ι} {U' K' : Finset κ} {x y : ι → ℤ} {i : ι}

/-! ## Sizes of vectors -/

/-- The 1-norm of `y` on the vertices `U`. -/
def mass (U : Finset ι) (y : ι → ℤ) : ℤ := ∑ i ∈ U, |y i|

theorem mass_nonneg (U : Finset ι) (y : ι → ℤ) : 0 ≤ mass U y := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_mass (y : ι → ℤ) (hi : i ∈ U) : |y i| ≤ mass U y :=
  single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) hi

theorem le_mass (y : ι → ℤ) (hi : i ∈ U) : y i ≤ mass U y := (le_abs_self _).trans (abs_le_mass y hi)

theorem mass_eq (U : Finset ι) (y : ι → ℤ) : mass U y = mass U y⁺ + mass U y⁻ := by
  rw [mass, mass, mass, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [abs_of_nonneg, posPart_nonneg, negPart_nonneg, posPart_add_negPart]

variable [Fintype ι] {M : Matrix κ ι ℤ} {j : κ}

theorem mulVec_eq (M : Matrix κ ι ℤ) (y : ι → ℤ) (j : κ) : (M *ᵥ y) j = (M *ᵥ y⁺) j - (M *ᵥ y⁻) j := by
  rw [← Pi.sub_apply, ← mulVec_sub, posPart_sub_negPart]

theorem mulVec_congr_on (h : ∀ i, M j i ≠ 0 → x i = y i) : (M *ᵥ x) j = (M *ᵥ y) j :=
  sum_congr rfl fun i _ => by by_cases hi : M j i = 0 <;> simp [hi, h]

theorem mulVec_mono_on (hM : Nonneg M) (h : ∀ i, M j i ≠ 0 → x i ≤ y i) : (M *ᵥ x) j ≤ (M *ᵥ y) j :=
  sum_le_sum fun i _ => by
    by_cases hi : M j i = 0
    exacts [by simp [hi], mul_le_mul_of_nonneg_left (h i hi) (hM j i)]

theorem mass_le_mulVec (hM : Nonneg M) (hy : ∀ i, 0 ≤ y i) (h : ∀ i ∈ U, M j i ≠ 0) : mass U y ≤ (M *ᵥ y) j :=
  calc mass U y ≤ ∑ i ∈ U, M j i * y i := sum_le_sum fun i hi =>
        (abs_of_nonneg (hy i)).trans_le (le_mul_of_one_le_left (hy i) ((hM j i).lt_of_ne' (h i hi)))
    _ ≤ ∑ i, M j i * y i := sum_le_sum_of_subset_of_nonneg (subset_univ U) fun i _ _ => mul_nonneg (hM j i) (hy i)

theorem mulVec_nonneg (hM : Nonneg M) (hy : ∀ i, 0 ≤ y i) (j : κ) : 0 ≤ (M *ᵥ y) j :=
  dotProduct_nonneg_of_nonneg (hM j) hy

theorem exists_mass_mulVec_le (closed : ∀ j ∈ U', ∀ i, M j i ≠ 0 → i ∈ U) :
    ∃ C : ℕ, ∀ y, mass U' (M *ᵥ y) ≤ C * mass U y := by
  refine ⟨∑ j ∈ U', ∑ i, (M j i).natAbs, fun y => ?_⟩
  simp only [Nat.cast_sum, Int.natCast_natAbs, sum_mul]
  refine sum_le_sum fun j hj => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hi : M j i = 0
  · simp [hi]
  · exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (abs_le_mass y (closed j hj i hi)) (abs_nonneg _))

/-- The powers of N / (N + 1) tend to 0. -/
theorem exists_mul_pow_lt (C N : ℕ) : ∃ n : ℕ, (C : ℤ) * N ^ (n + 1) < (N + 1) ^ (n + 1) := by
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (N / (N + 1) : ℚ)) (by positivity)
    ((div_lt_one (by positivity)).2 (lt_add_one _))).const_mul (C : ℚ)
  obtain ⟨n, hn⟩ := ((small.comp (Filter.tendsto_add_atTop_nat 1)).eventually_lt_const (u := 1) (by simp)).exists
  rw [Function.comp_apply, div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at hn
  exact ⟨n, mod_cast hn⟩

/-! ## One step -/

variable [Fintype κ]

/-- `K` and `K'` are corresponding pieces of RS and SR, and `U` and `U'` are the vertices that they reach. -/
structure TopPiece (R : Matrix ι κ ℤ) (S : Matrix κ ι ℤ) (K U : Finset ι) (K' U' : Finset κ) : Prop where
  nonneg : Nonneg (R * S)
  nonneg' : Nonneg (S * R)
  subset : K ⊆ U
  /-- R and S lead back and forth between `U` and `U'`. -/
  closed : ∀ i ∈ U, ∀ j, R i j ≠ 0 → j ∈ U'
  closed' : ∀ j ∈ U', ∀ i, S j i ≠ 0 → i ∈ U
  /-- A vertex of the piece has an edge to every vertex that it reaches. -/
  top : ∀ i ∈ K, ∀ u ∈ U, (R * S) i u ≠ 0
  top' : ∀ j ∈ K', ∀ u ∈ U', (S * R) j u ≠ 0
  /-- S does not lead up into the piece from below. -/
  enter : ∀ j ∈ U', ∀ i ∈ K, S j i ≠ 0 → j ∈ K'

/-- The sign of R at `K` is not negative: R takes no non-negative column on `K'` to one that is negative on all of
`K`. -/
def NotNegative (R : Matrix ι κ ℤ) (K : Finset ι) (K' : Finset κ) : Prop :=
  ∀ x : κ → ℤ, (∀ j, 0 ≤ x j) → (∀ j ∉ K', x j = 0) → ∃ i ∈ K, 0 ≤ (R *ᵥ x) i

namespace TopPiece
variable {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} (h : TopPiece R S K U K' U') {r s : ℕ}
include h

theorem mem_of_edge (hi : i ∈ U) {u : ι} (edge : (R * S) i u ≠ 0) : u ∈ U :=
  let ⟨j, r, s⟩ := exists_middle edge; h.closed' j (h.closed i hi j r) u s

theorem mem_of_edge' (hj : j ∈ U') {u : κ} (edge : (S * R) j u ≠ 0) : u ∈ U' :=
  let ⟨i, s, r⟩ := exists_middle edge; h.closed i (h.closed' j hj i s) u r

/-- If the negative part lies on `K`, its image lies on `K'`. -/
theorem negPart_below (below : ∀ i ∈ U, i ∉ K → 0 ≤ y i) (hj : j ∈ U') (out : j ∉ K') : (S *ᵥ y⁻) j = 0 :=
  (mulVec_congr_on (y := 0) fun i e => negPart_eq_zero.2
    (below i (h.closed' j hj i e) fun hi => out (h.enter j hj i hi e))).trans (by rw [mulVec_zero]; rfl)

/-- If the sign is not negative, the positive part is not much smaller than the negative part. Here `r` and `s` bound
the norms of R and S. -/
theorem negPart_le_posPart (hr : ∀ x, mass U (R *ᵥ x) ≤ r * mass U' x) (hs : ∀ y, mass U' (S *ᵥ y) ≤ s * mass U y)
    (sign : NotNegative R K K') (below : ∀ i ∈ U, i ∉ K → 0 ≤ y i) (image : ∀ j, 0 ≤ (S *ᵥ y) j) :
    mass U y⁻ ≤ r * (s * mass U y⁺) := by
  classical
  -- Cut S y down to K'. Its image under R has a non-negative entry on K, and the whole negative part counts against it.
  let cut (x : κ → ℤ) : κ → ℤ := fun j => if j ∈ K' then x j else 0
  obtain ⟨i, hi, pos⟩ := sign (cut (S *ᵥ y)) (fun j => by simp only [cut]; split_ifs; exacts [image j, le_rfl])
    fun j hj => ite_eq_right hj
  have parts (j) (edge : R i j ≠ 0) : cut (S *ᵥ y) j = (cut (S *ᵥ y⁺) - S *ᵥ y⁻) j := by
    simp only [cut, Pi.sub_apply]
    split_ifs with hj
    exacts [mulVec_eq S y j, by rw [h.negPart_below below (h.closed i (h.subset hi) j edge) hj, sub_self]]
  have smaller (x) : mass U' (cut x) ≤ mass U' x := sum_le_sum fun j _ => by simp only [cut]; split_ifs <;> simp
  rw [mulVec_congr_on parts, mulVec_sub, Pi.sub_apply, sub_nonneg, mulVec_mulVec] at pos
  calc mass U y⁻ ≤ ((R * S) *ᵥ y⁻) i := mass_le_mulVec h.nonneg (negPart_nonneg y) (h.top i hi)
    _ ≤ (R *ᵥ cut (S *ᵥ y⁺)) i := pos
    _ ≤ r * mass U' (cut (S *ᵥ y⁺)) := (le_mass _ (h.subset hi)).trans (hr _)
    _ ≤ r * (s * mass U y⁺) := mul_le_mul_of_nonneg_left ((smaller _).trans (hs _)) r.cast_nonneg

omit h in
theorem mulVec_le (hr : ∀ x, mass U (R *ᵥ x) ≤ r * mass U' x) (hs : ∀ y, mass U' (S *ᵥ y) ≤ s * mass U y) (y : ι → ℤ)
    (hi : i ∈ U) : ((R * S) *ᵥ y) i ≤ r * (s * mass U y) :=
  mulVec_mulVec y R S ▸ (le_mass _ hi).trans ((hr _).trans (mul_le_mul_of_nonneg_left (hs y) r.cast_nonneg))

/-- So in the next step the positive part cancels a fraction 1 / (N + 1) of the negative part. -/
theorem cancels (sign : NotNegative R K K') :
    ∃ N : ℕ, ∀ y : ι → ℤ, (∀ i ∈ U, i ∉ K → 0 ≤ y i) → (∀ j, 0 ≤ (S *ᵥ y) j) →
      ∀ i ∈ K, (N + 1) * -((R * S) *ᵥ y) i ≤ N * ((R * S) *ᵥ y⁻) i := by
  obtain ⟨r, hr⟩ := exists_mass_mulVec_le h.closed
  obtain ⟨s, hs⟩ := exists_mass_mulVec_le h.closed'
  refine ⟨r * (s * (r * s)), fun y below image i hi => ?_⟩
  have : ((R * S) *ᵥ y⁻) i ≤ r * (s * (r * (s * ((R * S) *ᵥ y⁺) i))) := by
    refine (mulVec_le hr hs _ (h.subset hi)).trans ?_
    gcongr
    refine (h.negPart_le_posPart hr hs sign below image).trans ?_
    gcongr
    exact mass_le_mulVec h.nonneg (posPart_nonneg y) (h.top i hi)
  rw [mulVec_eq _ y]
  push_cast
  linarith [mulVec_nonneg h.nonneg (posPart_nonneg y) i]

/-- If an entry on `K` is still negative after that step, the negative part was a fixed fraction of the whole. -/
theorem mostly_negative : ∃ C : ℕ, ∀ y : ι → ℤ, ∀ i ∈ K, ((R * S) *ᵥ y) i < 0 → mass U y ≤ C * mass U y⁻ := by
  obtain ⟨r, hr⟩ := exists_mass_mulVec_le h.closed
  obtain ⟨s, hs⟩ := exists_mass_mulVec_le h.closed'
  refine ⟨r * s + 1, fun y i hi neg => ?_⟩
  rw [mulVec_eq] at neg
  push_cast
  linarith [mass_eq U y, mass_le_mulVec h.nonneg (posPart_nonneg y) (h.top i hi), mulVec_le hr hs y⁻ (h.subset hi)]

/-! ## Many steps -/

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Losses of a fixed fraction at every step multiply. -/
theorem iterate_loss {z : ℕ → ι → ℤ} {N : ℕ} (step : ∀ n, ∀ i ∈ U, (N + 1) * z (n + 1) i ≤ N * ((R * S) *ᵥ z n) i)
    (n : ℕ) : ∀ i ∈ U, (N + 1) ^ n * z n i ≤ N ^ n * ((R * S) ^ n *ᵥ z 0) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    have := mulVec_mono_on (j := i) (x := (N + 1 : ℤ) ^ n • z n) (y := (N : ℤ) ^ n • ((R * S) ^ n *ᵥ z 0)) h.nonneg
      fun u e => ih u (h.mem_of_edge hi e)
    simp only [mulVec_smul, mulVec_mulVec, ← pow_succ', Pi.smul_apply, smul_eq_mul] at this
    rw [pow_succ (N + 1 : ℤ), pow_succ (N : ℤ)]
    linarith [mul_le_mul_of_nonneg_left this (N.cast_nonneg (α := ℤ)),
      mul_le_mul_of_nonneg_left (step n i hi) (show (0 : ℤ) ≤ (N + 1) ^ n by positivity)]

omit [DecidableEq κ] in
/-- The negative part of y_n is exponentially smaller than it would be if nothing cancelled it. -/
theorem decays (sign : NotNegative R K K') {y : ℕ → ι → ℤ} (next : ∀ n, y (n + 1) = (R * S) *ᵥ y n)
    (image : ∀ n j, 0 ≤ (S *ᵥ y n) j) (below : ∀ n, ∀ i ∈ U, i ∉ K → 0 ≤ y n i) :
    ∃ N : ℕ, ∀ n, (N + 1) ^ n * mass U (y n)⁻ ≤ N ^ n * mass U ((R * S) ^ n *ᵥ (y 0)⁻) := by
  obtain ⟨N, cancels⟩ := h.cancels sign
  have step (n i) (hi : i ∈ U) : (N + 1) * (y (n + 1))⁻ i ≤ N * ((R * S) *ᵥ (y n)⁻) i := by
    rcases le_or_gt 0 (y (n + 1) i) with pos | neg
    · rw [Pi.negPart_apply, negPart_eq_zero.2 pos, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mulVec_nonneg h.nonneg (negPart_nonneg (y n)) i)
    · rw [Pi.negPart_apply, negPart_eq_neg.2 neg.le, next]
      exact cancels _ (below n) (image n) i (by_contra fun out => (below _ i hi out).not_gt neg)
  refine ⟨N, fun n => ?_⟩
  rw [mass, mass, mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [abs_of_nonneg (negPart_nonneg (y n) i)]
  exact (h.iterate_loss (z := fun n => (y n)⁻) step n i hi).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

omit [DecidableEq ι] in
theorem abs_pow_mulVec_le {x x' : κ → ℤ} (le : ∀ j ∈ U', |x j| ≤ x' j) (n : ℕ) :
    ∀ j ∈ U', |((S * R) ^ n *ᵥ x) j| ≤ ((S * R) ^ n *ᵥ x') j := by
  induction n with
  | zero => simpa using le
  | succ n ih =>
    intro j hj
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec x']
    have (u) (e : (S * R) j u ≠ 0) := abs_le.1 (ih u (h.mem_of_edge' hj e))
    rw [abs_le, ← Pi.neg_apply, ← mulVec_neg]
    exact ⟨mulVec_mono_on h.nonneg' fun u e => (this u e).1, mulVec_mono_on h.nonneg' fun u e => (this u e).2⟩

/-- The vector S y_1 is positive on all of `K'`. So y_n grows as fast as the negative part of y_0 would if nothing
cancelled it. -/
theorem keeps_up {y : ℕ → ι → ℤ} (next : ∀ n, y (n + 1) = (R * S) *ᵥ y n) (image : ∀ n j, 0 ≤ (S *ᵥ y n) j)
    (below : ∀ i ∈ U, i ∉ K → 0 ≤ y 0 i) (hi : i ∈ U) (ne : y 1 i ≠ 0) :
    ∃ C : ℕ, ∀ n, mass U ((R * S) ^ (n + 1) *ᵥ (y 0)⁻) ≤ C * mass U (y (n + 1)) := by
  obtain ⟨r, hr⟩ := exists_mass_mulVec_le h.closed
  obtain ⟨s, hs⟩ := exists_mass_mulVec_le h.closed'
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (mass_nonneg U' (S *ᵥ (y 0)⁻))
  have positive (j) (top : j ∈ K') : 0 < (S *ᵥ y 1) j := by
    have pos := (abs_pos.2 ne).trans_le (abs_le_mass (y 1) hi)
    rw [next, ← mulVec_mulVec] at pos ⊢
    rw [mulVec_mulVec]
    exact (pos_of_mul_pos_right (pos.trans_le (hr _)) r.cast_nonneg).trans_le
      (mass_le_mulVec h.nonneg' (image 0) (h.top' j top))
  -- So a multiple of S y_1 is above the image of the negative part, and it stays above it under the powers of SR.
  have growth := h.abs_pow_mulVec_le (x := S *ᵥ (y 0)⁻) (x' := (D : ℤ) • (S *ᵥ y 1)) fun j hj => by
    by_cases top : j ∈ K'
    · exact (hD ▸ abs_le_mass _ hj).trans (le_mul_of_one_le_right D.cast_nonneg (positive j top))
    · rw [h.negPart_below below hj top]; exact mul_nonneg D.cast_nonneg (image 1 j)
  have later (n) : (S * R) ^ n *ᵥ (S *ᵥ y 1) = S *ᵥ y (n + 1) := by
    induction n with
    | zero => rw [pow_zero, one_mulVec]
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, next (n + 1)]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨r * (D * s), fun n => ?_⟩
  rw [pow_succ, ← Matrix.mul_assoc, pow_intertwine (IsShiftEquivalence.step R S).AR, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [Nat.cast_mul, mul_assoc]
  have dominated : mass U' ((S * R) ^ n *ᵥ (S *ᵥ (y 0)⁻)) ≤ D * mass U' (S *ᵥ y (n + 1)) := by
    rw [mass, mass, mul_sum]
    exact sum_le_sum fun j hj => (growth n j hj).trans_eq (by rw [mulVec_smul, later, abs_of_nonneg (image _ j)]; rfl)
  refine (hr _).trans (mul_le_mul_of_nonneg_left (dominated.trans ?_) r.cast_nonneg)
  exact mul_le_mul_of_nonneg_left (hs _) D.cast_nonneg

/-- **Some y_n is non-negative on the piece.** If not, the negative part is always a fixed fraction of y_n. It then both
decays and keeps up, which is absurd at a late time. -/
theorem exists_nonneg (sign : NotNegative R K K') {y : ℕ → ι → ℤ} (next : ∀ n, y (n + 1) = (R * S) *ᵥ y n)
    (image : ∀ n j, 0 ≤ (S *ᵥ y n) j) (below : ∀ n, ∀ i ∈ U, i ∉ K → 0 ≤ y n i) : ∃ n, ∀ i ∈ K, 0 ≤ y n i := by
  by_contra! never
  obtain ⟨N, slow⟩ := h.decays sign next image below
  obtain ⟨C, mostly⟩ := h.mostly_negative
  obtain ⟨i₁, hi₁, neg₁⟩ := never 1
  obtain ⟨D, keeps⟩ := h.keeps_up next image (below 0) (h.subset hi₁) neg₁.ne
  obtain ⟨n, late⟩ := exists_mul_pow_lt (D * C) N
  have fast : mass U ((R * S) ^ (n + 1) *ᵥ (y 0)⁻) ≤ D * (C * mass U (y (n + 1))⁻) := by
    obtain ⟨i, hi, neg⟩ := never (n + 1 + 1)
    rw [next] at neg
    exact (keeps n).trans (mul_le_mul_of_nonneg_left (mostly _ i hi neg) D.cast_nonneg)
  obtain ⟨i, hi, neg⟩ := never (n + 1)
  have pos : 0 < mass U (y (n + 1))⁻ := (negPart_pos_iff.2 neg).trans_le (le_mass (y (n + 1))⁻ (h.subset hi))
  push_cast at late
  linarith [slow (n + 1), mul_lt_mul_of_pos_right late pos,
    mul_le_mul_of_nonneg_left fast (show (0 : ℤ) ≤ N ^ (n + 1) by positivity)]

open Filter in
/-- The same for a column of (RS)^n R, which stays non-negative from then on. -/
theorem eventually_nonneg (sign : NotNegative R K K') (w : κ)
    (below : ∀ᶠ n : ℕ in atTop, ∀ i ∈ U, i ∉ K → 0 ≤ ((R * S) ^ n * R) i w) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ U, 0 ≤ ((R * S) ^ n * R) i w := by
  obtain ⟨m, below⟩ := eventually_atTop.1 below
  have next (n : ℕ) : (fun i => ((R * S) ^ (n + 1) * R) i w) = (R * S) *ᵥ fun i => ((R * S) ^ n * R) i w := by
    rw [pow_succ', Matrix.mul_assoc]; rfl
  obtain ⟨n, top⟩ := h.exists_nonneg sign (y := fun n i => ((R * S) ^ (m + n) * R) i w) (fun n => next (m + n))
    (fun n j => by
      change 0 ≤ (S * ((R * S) ^ (m + n) * R)) j w
      rw [pow_intertwine (IsShiftEquivalence.step R S).AR, ← Matrix.mul_assoc]
      exact h.nonneg'.mul (h.nonneg'.pow _) j w) fun n => below _ (Nat.le_add_right m n)
  refine eventually_atTop.2 ⟨m + n, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact fun i hi => (em (i ∈ K)).elim (top i) (below _ (Nat.le_add_right m n) i hi)
  | succ k _ ih =>
    intro i hi
    rw [congrFun (next k) i]
    exact le_trans (by rw [mulVec_zero]; rfl) (mulVec_mono_on (x := 0) h.nonneg fun u e => ih u (h.mem_of_edge hi e))

end TopPiece
end ShiftConjugacy.Signs
