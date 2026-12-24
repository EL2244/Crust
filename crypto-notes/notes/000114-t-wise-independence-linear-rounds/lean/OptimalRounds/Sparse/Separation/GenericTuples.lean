import OptimalRounds.Sparse.Decomposes
import OptimalRounds.Sparse.Separation.EfronStein

/-!
# Restriction to generic tuples (Lemmas 13.8 and 13.9)

A slow bias can record two things: the values of a few words, and which states agree on all the others. In a generic
tuple every two states are far apart, so the second kind of slowness is gone. What is left lives in low degrees, where
little entropy can be missing. Everything else is shrunk by a few rounds.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset Function AESIndependence
open scoped RealInnerProductSpace

variable {Pos : Type} [Fintype Pos] {b t d : ℕ} {R : Perm (State Pos b)} {ν : ℝ}

/-- **Definition 13.7.** Every two states of the tuple differ in more than `d` words. -/
def Generic (d : ℕ) (x : Tuple Pos b t) : Prop := Pairwise fun j j' => d < hammingDist (x j) (x j')

variable [DecidableEq Pos]

theorem Generic.distinctOn {x : Tuple Pos b t} (hx : Generic d x) {K : Finset Pos} (few : #Kᶜ ≤ d) : DistinctOn K x :=
  fun j j' agree => not_not.1 fun ne => (hx ne).not_ge <| le_trans
    (card_le_card fun i hi => mem_compl.2 fun inK => (mem_filter.1 hi).2 (agree i inK)) few

/-- The part of a function that lies on the tuples that are not generic. -/
abbrev onNonGeneric (d : ℕ) : TupleSpace (State Pos b) t →ₗ[ℝ] TupleSpace (State Pos b) t :=
  restrict fun x => ¬Generic d x

/-- Whatever `d` of the words are, a tuple is almost surely generic. -/
theorem Ignores.sq_norm_onNonGeneric_le {A : Finset Pos} {u : TupleSpace (State Pos b) t} (hu : Ignores Aᶜ u)
    (few : #A ≤ d) :
    ‖onNonGeneric d u‖ ^ 2 ≤
      2 ^ Fintype.card Pos * ((t * (2 ^ b) ^ d) ^ 2 / (2 ^ b) ^ Fintype.card Pos * ‖u‖ ^ 2) := by
  refine le_trans (sq_norm_restrict_le {K : Finset Pos | K ⊆ Aᶜ ∧ #Kᶜ ≤ d + d} (fun K x => ¬DistinctOn K x) u
    (fun x close => ?_) fun K hK => ?_) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · simp only [Generic, Pairwise, not_forall, not_lt] at close
    obtain ⟨j, j', ne, close⟩ := close
    refine ⟨(A ∪ univ.filter fun i => x j i ≠ x j' i)ᶜ, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩,
      fun distinct => ne (distinct j j' fun i hi => ?_)⟩
    · exact compl_subset_compl.2 subset_union_left
    · rw [compl_compl]
      exact (card_union_le _ _).trans (add_le_add few close)
    · exact not_not.1 fun differ => mem_compl.1 hi (mem_union_right _ (mem_filter.2 ⟨mem_univ i, differ⟩))
  · obtain ⟨-, inside, large⟩ := mem_filter.1 hK
    refine (hu.mono inside).sq_norm_onCollisions_le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, mul_assoc, ← pow_mul _ d, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by have := card_compl_add_card K; omega)) (sq_nonneg _)
  · exact_mod_cast (card_le_univ _).trans_eq Fintype.card_finset

/-- **Lemma 13.8.** A function of degree at most `d` lies almost entirely on generic tuples. -/
theorem norm_onNonGeneric_low_le (hb : 3 ≤ b) (hν : 0 ≤ ν)
    (small : (t * (2 ^ b) ^ d : ℝ) ^ 2 ≤ ν ^ 2 * 2 ^ Fintype.card Pos) (f : TupleSpace (State Pos b) t) :
    ‖onNonGeneric d (components (#· ≤ d) f)‖ ≤ ν * ‖f‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have sets : (#{A : Finset Pos | #A ≤ d} : ℝ) ≤ 2 ^ Fintype.card Pos := by
    exact_mod_cast (card_le_univ _).trans_eq Fintype.card_finset
  have words : ((2 : ℝ) ^ Fintype.card Pos) ^ 3 ≤ (2 ^ b) ^ Fintype.card Pos := by
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by norm_num) (pow_le_pow_right₀ one_le_two hb) _
  calc ‖onNonGeneric d (components (#· ≤ d) f)‖ ^ 2
    _ ≤ (∑ A with #A ≤ d, ‖onNonGeneric d (component A f)‖) ^ 2 := by
      rw [components_eq_sum, map_sum]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ 2 ^ Fintype.card Pos * ∑ A, 2 ^ Fintype.card Pos *
          ((t * (2 ^ b) ^ d) ^ 2 / (2 ^ b) ^ Fintype.card Pos * ‖component A f‖ ^ 2) := by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul sets ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      exact (sum_le_sum fun A hA => (ignores_component f A).sq_norm_onNonGeneric_le (mem_filter.1 hA).2).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
    _ ≤ 2 ^ Fintype.card Pos * (2 ^ Fintype.card Pos *
          (ν ^ 2 * 2 ^ Fintype.card Pos / (2 ^ Fintype.card Pos) ^ 3 * ‖f‖ ^ 2)) := by
      rw [← mul_sum, ← mul_sum, sum_sq_norm_component]
      gcongr _ * (_ * (?_ / ?_ * _))
    _ = (ν * ‖f‖) ^ 2 := by field_simp

/-- **High degrees.** On generic tuples a slow function has low degree. So three rounds shrink the high degrees of any
function that is supported on generic tuples. -/
theorem norm_high_degrees_le {A ε : ℝ} (slow : ThreeRoundsLeaveSlow R⁻¹ t d A ε) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hb : 3 ≤ b)
    (hν : 0 ≤ ν) (half : ν ^ 2 ≤ 1 / 2) (small : (t * (2 ^ b) ^ d : ℝ) ^ 2 ≤ ν ^ 2 * 2 ^ Fintype.card Pos)
    {g : TupleSpace (State Pos b) t} (generic : onNonGeneric d g = 0) :
    ‖cipherOp t R 3 (g - components (#· ≤ d) g)‖ ≤ (3 * ν * A + ε) * ‖g‖ := by
  have each (v) (hv : Slow d v) : ⟪v, g - components (#· ≤ d) g⟫ ≤ 3 * ν * ‖g‖ * ‖v‖ := by
    obtain ⟨K, few, forgets⟩ := hv
    have rare : (t : ℝ) ^ 2 / (2 ^ b) ^ #K ≤ ν ^ 2 :=
      calc (t : ℝ) ^ 2 / (2 ^ b) ^ #K ≤ (t * (2 ^ b) ^ d) ^ 2 / 2 ^ Fintype.card Pos := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, mul_assoc, ← pow_mul _ d, ← pow_add,
              ← pow_mul]
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two ?_) (sq_nonneg _)
            exact le_trans (by have := card_compl_add_card K; omega) (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ ν ^ 2 := (div_le_iff₀ (by positivity)).2 small
    obtain ⟨u, ignores, agrees, short⟩ := forgets.exists_ignores (rare.trans half)
    have low : ⟪u, g - components (#· ≤ d) g⟫ = 0 := by
      rw [← ignores.components_eq_self (P := (#· ≤ d)) fun _ sub => (card_le_card sub).trans few]
      exact (isProjection_components _).inner_sub u g
    have supported : onNonGeneric d (u - v) = u - v :=
      restrict_eq_self fun x hx => sub_eq_zero.2 (agrees x ((not_not.1 hx).distinctOn few)).symm
    have apart : ⟪u - v, g⟫ = 0 := by rw [← supported, (isProjection_restrict _).isSymmetric, generic, inner_zero_right]
    calc ⟪v, g - components (#· ≤ d) g⟫
      _ = ⟪u - v, onNonGeneric d (components (#· ≤ d) g)⟫ := by
        rw [← (isProjection_restrict _).isSymmetric, supported]
        simp only [inner_sub_left, inner_sub_right] at low apart ⊢
        linarith
      _ ≤ 3 * ‖v‖ * (ν * ‖g‖) := (real_inner_le_norm _ _).trans (mul_le_mul (by linarith [norm_sub_le u v])
        (norm_onNonGeneric_low_le hb hν small g) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have rest : ‖g - components (#· ≤ d) g‖ ≤ ‖g‖ := (isProjection_components (#· ≤ d)).compl.norm_le g
  generalize g - components (#· ≤ d) g = high at each rest
  have bound := (slow (cipherOp t R 3 high)).inner_right_le (by positivity) each
  rw [inner_cipherOp, inv_inv, real_inner_self_eq_norm_sq] at bound
  obtain zero | pos := (norm_nonneg (cipherOp t R 3 high)).eq_or_lt
  · rw [← zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ pos
    linarith [mul_le_mul_of_nonneg_left rest (mul_nonneg hε pos.le)]

/-- One step of stage `h`: run `h` rounds, discard the tuples that are not generic, and run `h + 3` more. -/
def step (R : Perm (State Pos b)) (d h : ℕ) (f : TupleSpace (State Pos b) t) : TupleSpace (State Pos b) t :=
  cipherOp t R (h + 3) (restrict (Generic d) (cipherOp t R h f))

/-- **Lemma 13.9.** After a step, only the degrees up to `s` are left, and a small multiple of the rest. -/
theorem norm_step_le {A ε μ low : ℝ} {h s : ℕ} {f : TupleSpace (State Pos b) t} (nonneg : ∀ x, 0 ≤ f x)
    (mass : ∑ x, f x ≤ 1) (low_nonneg : 0 ≤ low)
    (low_degrees : 2 ^ (Fintype.card Pos + b * s * t) ≤ low ^ 2 * Fintype.card (Tuple Pos b t))
    (intermediate : ‖cipherOp t R h (components (fun A => #A ≤ d ∧ ¬#A ≤ s) (cipherOp t R h f))‖ ≤ μ * ‖f‖)
    (slow : ThreeRoundsLeaveSlow R⁻¹ t d A ε) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hb : 3 ≤ b) (hν : 0 ≤ ν) (half : ν ^ 2 ≤ 1 / 2)
    (small : (t * (2 ^ b) ^ d : ℝ) ^ 2 ≤ ν ^ 2 * 2 ^ Fintype.card Pos) :
    ‖step R d h f‖ ≤ low + (μ + ν + (3 * ν * A + ε)) * ‖f‖ := by
  classical
  have short := norm_cipherOp_le R h f
  replace nonneg (x) : 0 ≤ cipherOp t R h f x := by simpa using cipherOp_mono R h (f := 0) nonneg x
  rw [← sum_cipherOp R h] at mass
  rw [step]
  generalize cipherOp t R h f = f' at *
  have dropped : restrict (Generic d) f' = f' - onNonGeneric d f' := by
    ext x; by_cases hx : Generic d x <;> simp [restrict_apply, hx]
  have between (x) : 0 ≤ restrict (Generic d) f' x ∧ restrict (Generic d) f' x ≤ f' x := by
    by_cases hx : Generic d x <;> simp [restrict_apply, hx, nonneg]
  have g_short := ((isProjection_restrict (Generic d)).norm_le f').trans short
  generalize restrict (Generic d) f' = g at *
  have first : ‖cipherOp t R (h + 3) (components (fun A => #A ≤ d ∧ #A ≤ s) g)‖ ≤ low :=
    (norm_cipherOp_le _ _ _).trans <| le_of_pow_le_pow_left₀ two_ne_zero low_nonneg <| le_of_mul_le_mul_right
      ((sq_norm_low_degrees (fun x => (between x).1) ((sum_le_sum fun x _ => (between x).2).trans mass)
        fun _ => And.right).trans low_degrees) card_tuple_pos
  -- The discarded part has almost nothing of intermediate degree.
  have leak : ‖components (fun A => #A ≤ d ∧ ¬#A ≤ s) (onNonGeneric d f')‖ ≤ ν * ‖f‖ := by
    have square := (isProjection_components fun A => #A ≤ d ∧ ¬#A ≤ s).inner_self (onNonGeneric d f')
    have near := norm_onNonGeneric_low_le hb hν small (components (fun A => #A ≤ d ∧ ¬#A ≤ s) (onNonGeneric d f'))
    rw [components_components fun _ => And.left] at near
    generalize components (fun A => #A ≤ d ∧ ¬#A ≤ s) (onNonGeneric d f') = v at square near
    obtain zero | pos := (norm_nonneg v).eq_or_lt
    · rw [← zero]
      positivity
    rw [(isProjection_restrict _).isSymmetric] at square
    have := (real_inner_le_norm _ _).trans (mul_le_mul short near (norm_nonneg _) (norm_nonneg f))
    exact le_of_mul_le_mul_right (by linarith) pos
  have second : ‖cipherOp t R (h + 3) (components (fun A => #A ≤ d ∧ ¬#A ≤ s) g)‖ ≤ μ * ‖f‖ + ν * ‖f‖ := by
    refine (norm_cipherOp_anti R (Nat.le_add_right h 3) _).trans ?_
    rw [dropped, map_sub, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add intermediate ((norm_cipherOp_le _ _ _).trans leak))
  have third : ‖cipherOp t R (h + 3) (g - components (#· ≤ d) g)‖ ≤ (3 * ν * A + ε) * ‖f‖ :=
    (norm_cipherOp_anti R (Nat.le_add_left 3 h) _).trans <| (norm_high_degrees_le slow hA hε hb hν half small
      (by rw [dropped, map_sub, (isProjection_restrict _).idem, sub_self])).trans
      (mul_le_mul_of_nonneg_left g_short (by positivity))
  have total := norm_add₃_le.trans (add_le_add (add_le_add first second) third)
  rw [← map_add, ← map_add, ← components_split g (#· ≤ d) (#· ≤ s), add_sub_cancel] at total
  linarith

end OptimalRounds.Sparse
