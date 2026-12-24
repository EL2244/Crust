import OneHardCode.WorstCase.XorLemma
import OneHardCode.WorstCase.Distinguisher
import OneHardCode.Blocks.Reductions

/-!
# A distinguisher for all matrices predicts most parities

Let `s = S v` be any list of parities of the error. Give the distinguisher `ν` blocks of rows, each made of `t` random sums of the
same `m` parities. By a hybrid argument it is correlated with one sum of the rows in one block, given the earlier blocks. The XOR
lemma then predicts almost all of `s` from the few entries that these blocks use.

This is the paper's Lemma 20.5. Here the predictor guesses the bits of the last block, so it is smaller and succeeds less often.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Cryptography Matrix Fintype Function

variable {n t ν m : ℕ}

/-- A circuit that predicts a list of parities of the error. It sees their matrix, and the parities in the set `reads`. -/
structure Prediction (n : ℕ) where
  reads : Finset (Fin n)
  circuit : Mat n n × Str n → Str n

/-- The positions at which it predicts the list `s` wrongly. -/
def Prediction.marks (P : Prediction n) (S : Mat n n) (s : Str n) : Str n :=
  P.circuit (S, fun i => if i ∈ P.reads then s i else 0) + s

/-- A random circuit that reads `d` parities of an error from `χ`. For every matrix `S` of parities, it makes at most `d` mistakes
with probability at least `p`. -/
structure Predictor (χ : Law (Str n)) (d size : ℕ) (p : ℝ) where
  coins : Law (Prediction n)
  small : ∀ P ∈ coins.support, P.reads.card ≤ d ∧ Ands P.circuit size
  succeeds : ∀ S, p ≤ coins.ex fun P => χ.pr fun v => hammingNorm (P.marks S (S *ᵥ v)) ≤ d

/-! ## The hybrid argument -/

/-- A block of `t` rows is given by `m` positions in the list, each with its coefficient in every row. -/
abbrev Block (n t m : ℕ) : Type := Fin m → Fin n × Str t

/-- The `t` sums of entries of `s` that the block names. -/
def block {V : Type} [AddCommGroup V] [Module F2 V] (b : Block n t m) (s : Fin n → V) (j : Fin t) : V :=
  ∑ k, (b k).2 j • s (b k).1

variable (f : (Fin ν → Fin t → Str n) × (Fin ν → Str t) → ℝ) {χ : Law (Str n)}

/-- The first `l` blocks have their true values, and the others have the values `U`. -/
def hybrid (l : ℕ) (S : Mat n n) (s : Str n) (c : Fin ν → Block n t m) (U : Fin ν → Str t) : ℝ :=
  f (fun β => block (c β) S, fun β => if β.1 < l then block (c β) s else U β)

/-- By Fourier inversion, the next hybrid is the sum of the correlations of this one with all sums of rows in the block `β`. -/
theorem ex_hybrid_succ (β : Fin ν) (S : Mat n n) (s : Str n) (c : Fin ν → Block n t m) :
    ((unif _).ex fun U => hybrid f (β + 1) S s c U) =
      ∑ a : Str t, (unif _).ex fun U => hybrid f β S s c U * bitSign (a ⬝ᵥ U β) * bitSign (a ⬝ᵥ block (c β) s) := by
  rw [← Law.ex_sum, unif_pi, eq_comm, Law.ex_pi_update _ β]
  refine Law.ex_congr _ fun U => ?_
  simp only [Law.ex_sum, update_self, Law.ex_mul_const]
  refine (Cube.sum_coeffAt_mul_bitSign (fun u => hybrid f β S s c (update U β u)) (block (c β) s)).trans
    (congrArg f (congrArg _ (funext fun β' => ?_)))
  rcases eq_or_ne β' β with rfl | ne
  · simp
  · rw [update_of_ne ne]; exact if_congr (by have := Fin.val_injective.ne ne; omega) rfl rfl

/-- The correlation with the sum `a` of the rows in the block `β`, for random blocks. -/
def rowCorrelation [NeZero n] (m : ℕ) (β : Fin ν) (a : Str t) (S : Mat n n) (s : Str n) : ℝ :=
  (unif (Fin ν → Block n t m)).ex fun c => (unif _).ex fun U =>
    hybrid f β S s c U * bitSign (a ⬝ᵥ U β) * bitSign (a ⬝ᵥ block (c β) s)

/-- A distinguisher for all matrices is correlated with some nonempty sum of the rows in some block. -/
theorem exists_correlated [NeZero n] (m : ℕ) {g : ℝ} (g0 : 0 ≤ g) (h : ∀ G, ν * (2 ^ t * g) < preference f χ G) (S : Mat n n) :
    ∃ (β : Fin ν) (a : Str t), a ≠ 0 ∧ g < χ.ex fun v => rowCorrelation f m β a S (S *ᵥ v) := by
  by_contra! small
  let H (l : ℕ) := χ.ex fun v => (unif (Fin ν → Block n t m)).ex fun c => (unif _).ex fun U => hybrid f l S (S *ᵥ v) c U
  have step (l) (lt : l < ν) : H (l + 1) ≤ H l + 2 ^ t * g := calc
    H (l + 1) ≤ ∑ a : Str t, ((if a = 0 then H l else 0) + g) := by
      simp only [H, ex_hybrid_succ f ⟨l, lt⟩, Law.ex_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs with zero
      · simpa [zero] using g0
      · exact (small ⟨l, lt⟩ a zero).trans (by simp)
    _ = _ := by simp [Finset.sum_add_distrib]
  have steps (l) (le : l ≤ ν) : H l ≤ H 0 + l * (2 ^ t * g) := by
    induction l with
    | zero => simp
    | succ l ih => push_cast; linarith [ih (by omega), step l le]
  have total := steps ν le_rfl
  simp only [H, hybrid, Fin.is_lt, ite_true, Nat.not_lt_zero, ite_false, Law.ex_const] at total
  rw [Law.ex_comm] at total
  -- But the two ends differ by the mean preference for a random matrix.
  obtain ⟨c, least⟩ := (unif (Fin ν → Block n t m)).exists_le_ex fun c => preference f χ fun β => block (c β) S
  replace least := (h _).trans_le least
  have value (b : Block n t m) (v j) : block b S j ⬝ᵥ v = block b (S *ᵥ v) j := by
    simp only [block, sum_dotProduct, smul_dotProduct]; rfl
  simp only [preference, Law.ex_sub, value] at least
  linarith

/-! ## Applying the XOR lemma -/

/-- The positions that some block uses. -/
def used (c : Fin ν → Block n t m) : Finset (Fin n) := Finset.univ.image fun z : Fin ν × Fin m => (c z.1 z.2).1

/-- Puts the positions of `x` into the block, and adds multiples of `e` so that the sum `a` of its rows has the
coefficients of `x`. -/
def adjust (a e : Str t) (b : Block n t m) (x : Fin m → Fin n × F2) : Block n t m :=
  fun k => ((x k).1, (b k).2 + ((x k).2 - a ⬝ᵥ (b k).2) • e)

/-- The distinguisher's opinion on the sum of parities that `x` names. It needs only the parities in the blocks before `β`. -/
def opinion (β : Fin ν) (a e : Str t) (c : Fin ν → Block n t m) (U : Fin ν → Str t) (y : Mat n n × Str n)
    (x : Fin m → Fin n × F2) : ℝ :=
  f (fun β' => block (update c β (adjust a e (c β) x) β') y.1, fun β' => if β'.1 < β then block (c β') y.2 else U β') *
    bitSign (a ⬝ᵥ U β)

theorem rowCorrelation_eq [NeZero n] (β : Fin ν) {a e : Str t} (one : a ⬝ᵥ e = 1) (S : Mat n n) (s : Str n) :
    rowCorrelation f m β a S s = (unif _).ex fun U => (unif (Fin ν → Block n t m)).ex fun c =>
      correlation (opinion f β a e c U (S, fun i => if i ∈ used c then s i else 0)) s := by
  -- A uniform block, adjusted to a uniform `x`, is uniform.
  have exchange : Involutive fun p : (Fin ν → Block n t m) × (Fin m → Fin n × F2) =>
      (update p.1 β (adjust a e (p.1 β) p.2), fun k => ((p.1 β k).1, a ⬝ᵥ (p.1 β k).2)) := fun p => by
    unfold adjust
    simp [dotProduct_add, one, add_assoc, ← add_smul]
  rw [rowCorrelation, Law.ex_comm]
  refine Law.ex_congr _ fun U => ?_
  rw [← ex_unif_comp (law_fst_of_bijective exchange.bijective), ex_unif_pair]
  refine Law.ex_congr _ fun c => Law.ex_congr _ fun x => congrArg₂ (· * ·)
    (congrArg (f · * _) (congrArg _ (funext fun β' => ite_congr rfl (fun lt => ?_) fun _ => rfl))) (congrArg bitSign ?_)
  · have inside (k) : (c β' k).1 ∈ used c := Finset.mem_image.2 ⟨(β', k), by simp, rfl⟩
    unfold block
    simp only [update_of_ne (Fin.ne_of_lt lt), inside, ite_true]
  · have sum (b : Block n t m) : a ⬝ᵥ block b s = ∑ k, a ⬝ᵥ (b k).2 * s (b k).1 := by
      simp only [block, dotProduct, Finset.mul_sum, Finset.sum_mul, smul_eq_mul, mul_assoc]; exact Finset.sum_comm
    simp [sum, adjust, dotProduct_add, one]

/-- A correlation with one nonempty sum of rows gives a chance of predicting almost all of the list. -/
theorem exists_predictions [NeZero n] (m : ℕ) {r θ : ℝ} {d k size : ℕ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (θ0 : 0 ≤ θ)
    (sign : ∀ φ : Mat n n × Str n → ℝ, IsBias φ (k + k) → ∃ D : _ → F2, Ands D size ∧ ∀ y, -θ ^ 2 ≤ bitSign (D y) * φ y)
    (circuit : IsBias f k) (mistakes : 2 * (1 - r ^ 2) * n ≤ d) (β : Fin ν) (a : Str t) :
    ∃ coins : Law (Prediction n), (∀ P ∈ coins.support, P.reads.card ≤ ν * m ∧ Ands P.circuit (n * size)) ∧ (a ≠ 0 → ∀ S s,
      rowCorrelation f m β a S s ≤ r ^ m + m * θ + 4 ^ m * coins.pr fun P => hammingNorm (P.marks S s) ≤ d) := by
  choose! dual one using fun (a : Str t) (h : a ≠ 0) => show ∃ e, a ⬝ᵥ e = 1 from
    (ne_iff.1 h).elim fun j hj => ⟨Pi.single j 1, by simpa using F2.eq_one_of_ne_zero hj⟩
  have opinions (c : Fin ν → Block n t m) (U x) : IsBias (opinion f β a (dual a) c U · x) k :=
    (circuit.pre (fun y : Mat n n × Str n => (fun β' => block (update c β (adjust a (dual a) (c β) x) β') y.1,
      fun β' => if β'.1 < β then block (c β') y.2 else U β')) (by unfold block; affine)).mul_bitSign _
  choose π small predicts using fun c U => xor_lemma r0 r1 θ0 sign (opinion f β a (dual a) c U) (opinions c U)
  refine ⟨(unif _).bind fun U => (unif _).bind fun c => (π c U).map fun P => ⟨used c, P⟩, fun _ hP => ?_, fun ne S s => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map] at hP
    obtain ⟨U, -, c, -, P, hP, rfl⟩ := hP
    exact ⟨Finset.card_image_le.trans (by simp), (Ands.pi (small _ _ P hP)).mono (by simp)⟩
  have each (U c) : correlation (opinion f β a (dual a) c U (S, fun i => if i ∈ used c then s i else 0)) s ≤
      r ^ m + m * θ + 4 ^ m * (π c U).pr fun P => hammingNorm (Prediction.marks ⟨used c, P⟩ S s) ≤ d := by
    refine (predicts c U _ _).trans ?_
    gcongr ?_ + _ + _ * ?_
    · exact mul_le_of_le_one_right (by positivity)
        (Real.sqrt_le_one.2 (Law.ex_le_const _ fun x => (sq_le_one_iff_abs_le_one _).2 ((opinions c U x).abs_le _)))
    · refine Law.pr_mono _ fun P few => (Nat.cast_le (α := ℝ)).1 (le_trans ?_ mistakes)
      rw [pr_unif, card_fin, div_lt_iff₀ (by exact_mod_cast NeZero.pos n)] at few
      exact le_of_eq_of_le (by simp [hammingNorm, Prediction.marks, LinearBits.add_eq_zero]) few.le
  rw [rowCorrelation_eq f β (one a ne)]
  refine (Law.ex_mono _ fun U => Law.ex_mono _ (each U)).trans_eq ?_
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.pr_bind, Law.pr_map]

/-- **Lemma 20.5.** A distinguisher for all matrices gives a predictor. The size of the circuit grows by a fixed power, and the
probability of success is exponentially small only in `m` and `t`. -/
theorem exists_predictor [NeZero n] [NeZero ν] {r : ℝ} {d : ℕ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (large : 16 ≤ 2 ^ t) (hn : n ≤ 2 ^ t)
    (hν : ν ≤ 2 ^ t) (hm : m ≤ 2 ^ t) (decay : r ^ m ≤ 1 / (2 ^ t) ^ 5) (reads : ν * m ≤ d) (mistakes : 2 * (1 - r ^ 2) * n ≤ d)
    (circuit : IsBias f (2 ^ t)) (h : ∀ G, 1 / 2 ^ t < preference f χ G) :
    Nonempty (Predictor χ d ((2 ^ t) ^ 50) (1 / (4 ^ m * (2 ^ t) ^ 7))) := by
  have scale := Scale.of_large large
  have θ0 : (0 : ℝ) ≤ 1 / (2 ^ t) ^ 5 := by positivity
  have sign (φ : Mat n n × Str n → ℝ) (h : IsBias φ (2 ^ t + 2 ^ t)) :
      ∃ D : _ → F2, Ands D ((2 ^ t) ^ 49) ∧ ∀ y, -(1 / (2 ^ t) ^ 5) ^ 2 ≤ bitSign (D y) * φ y :=
    (h.exists_sign (M := (2 ^ t) ^ 10) (K := (2 ^ t) ^ 24) (by positivity)
      (by simp only [dim_prod, dim_matrix, dim_fun, dim_F2]; powers scale)).imp fun D h =>
        ⟨h.1.mono (by powers scale), fun y => le_of_eq_of_le (by push_cast; field_simp) (h.2 y)⟩
  choose coins small predicts using fun z : Fin ν × Str t => exists_predictions f m r0 r1 θ0 sign circuit mistakes z.1 z.2
  -- Guess the block and the sum of rows.
  refine ⟨(unif _).bind coins, fun P hP => ?_, fun S => ?_⟩
  · obtain ⟨z, -, hP⟩ := Law.mem_support_bind.1 hP
    exact ⟨(small z P hP).1.trans reads, (small z P hP).2.mono (by powers scale)⟩
  have T16 : (16 : ℝ) ≤ 2 ^ t := by exact_mod_cast large
  have νT : (ν : ℝ) ≤ 2 ^ t := by exact_mod_cast hν
  have mT : (m : ℝ) ≤ 2 ^ t := by exact_mod_cast hm
  obtain ⟨β, a, ne, correlated⟩ := exists_correlated f (g := 2 ^ t * (2 ^ t * (1 / (2 ^ t) ^ 5))) m (by positivity)
    (fun G => ((mul_le_mul_of_nonneg_right νT (by positivity)).trans_eq (by field_simp)).trans_lt (h G)) S
  let success (z) := (coins z).ex fun P => χ.pr fun v => hammingNorm (P.marks S (S *ᵥ v)) ≤ d
  have least : 1 / (2 ^ t) ^ 5 / 4 ^ m ≤ success (β, a) := by
    have bound := correlated.trans_le (χ.ex_mono fun v => predicts (β, a) ne S (S *ᵥ v))
    have swap : (χ.ex fun v => (coins (β, a)).pr fun P => hammingNorm (P.marks S (S *ᵥ v)) ≤ d) = success (β, a) :=
      Law.ex_comm _ _ _
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, swap] at bound
    rw [div_le_iff₀' (by positivity)]
    linarith [mul_le_mul_of_nonneg_right mT θ0, mul_le_mul_of_nonneg_right T16 θ0,
      mul_le_mul_of_nonneg_right T16 (by positivity : (0 : ℝ) ≤ 2 ^ t * (1 / (2 ^ t) ^ 5))]
  have guess : 1 / (2 ^ t * 2 ^ t) ≤ (unif (Fin ν × Str t)).mass (β, a) := by
    rw [mass_unif]
    exact one_div_le_one_div_of_le (by exact_mod_cast card_pos) (by simpa using νT)
  refine le_trans ?_ (Law.mass_mul_le_ex _ (φ := success) (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _) (β, a))
  exact le_of_eq_of_le (by field_simp) (mul_le_mul guess least (by positivity) (Law.mass_nonneg _ _))

end OneHardCode.WorstCase
