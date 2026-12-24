import QuantumLubyRackoff.FourRounds.Readings
import Shared.Probability.Birthday

/-! # The interference averages out (Lemma 12.4)

The map Ψ sends an ideal database to the sum of its triples over all generic hidden words. Different databases can share a
triple, so for a fixed f₁ the map can increase norms. But then one of the two has a short row v that is empty in the other,
and the average of their cross term over f₁(v) is an amplitude of the shift-invariant component. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {θ θ' : Finset (Chain G) → Prop} {S : Finset (Chain G)} {I : Table G} {D : Triple G} {ψ : Ket (Table G)} {r : G}

/-! ## The map Ψ -/

open Classical in
/-- The sum of the triples of `I`, each with the amplitude N^(−|I|/2), over the readings that satisfy `θ`. -/
def triplesOf (θ : Finset (Chain G) → Prop) (I : Table G) : Ket (Triple G) :=
  fun D => if ∃ S, Reading S I D ∧ θ S then amplitude G ^ size I else 0

/-- The terms of Ψ whose chains satisfy `θ`, for the first round function `f`. -/
def toTriplesIf (θ : Finset (Chain G) → Prop) (f : G → G) : Matrix (Triple G) (Table G) ℂ :=
  of fun D I => triplesOf θ (relabel f I) D

/-- The map Ψ. -/
abbrev toTriples (f : G → G) : Matrix (Triple G) (Table G) ℂ := toTriplesIf (fun _ => True) f

theorem exists_of_triplesOf_ne_zero (h : triplesOf θ I D ≠ 0) : ∃ S, Reading S I D ∧ θ S :=
  not_not.1 fun none => h (ite_eq_right none)

theorem Reading.triplesOf_eq (h : Reading S I D) [Decidable (θ S)] :
    triplesOf θ I D = if θ S then amplitude G ^ size I else 0 := by
  split_ifs with holds
  exacts [ite_eq_left ⟨S, h, holds⟩, ite_eq_right fun ⟨_, h', holds'⟩ => holds (h'.unique h ▸ holds')]

theorem toTriplesIf_mulVec (f : G → G) : (toTriplesIf θ f *ᵥ ψ) D = ∑ I, triplesOf θ (relabel f I) D * ψ I := rfl

theorem exists_reading {f : G → G} (h : (toTriplesIf θ f *ᵥ ψ) D ≠ 0) :
    ∃ I, ψ I ≠ 0 ∧ ∃ S, Reading S (relabel f I) D ∧ θ S := by
  obtain ⟨I, -, hI⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨I, right_ne_zero_of_mul hI, exists_of_triplesOf_ne_zero (left_ne_zero_of_mul hI)⟩

theorem toTriples_mulVec_empty (f : G → G) : toTriples f *ᵥ ket Database.empty = ket Database.empty := by
  have empty : Reading ∅ (relabel f Database.empty) Database.empty := by
    constructor <;> constructor <;> simp [pairs, relabel, Database.empty]
  rw [mulVec_ket]
  ext D
  rcases eq_or_ne D Database.empty with rfl | ne
  · simp [toTriplesIf, empty.triplesOf_eq]
  · refine (ite_eq_right fun ⟨S, h, _⟩ => ne ?_).trans (ket_of_ne ne).symm
    obtain rfl : S = ∅ := by simpa using h.card_eq
    exact h.triple_unique empty

/-- The terms that a stronger condition discards. -/
theorem toTriplesIf_sub (stronger : ∀ S, θ' S → θ S) (f : G → G) (ψ : Ket (Table G)) :
    toTriplesIf θ f *ᵥ ψ - toTriplesIf θ' f *ᵥ ψ = toTriplesIf (fun S => θ S ∧ ¬θ' S) f *ᵥ ψ := by
  classical
  ext D
  simp only [Pi.sub_apply, toTriplesIf_mulVec, ← sum_sub_distrib, ← sub_mul]
  refine sum_congr rfl fun I _ => congrArg (· * _) ?_
  by_cases h : ∃ S, Reading S (relabel f I) D
  · obtain ⟨S, h⟩ := h
    by_cases holds : θ' S <;> simp [h.triplesOf_eq, holds, stronger S]
  · simp [triplesOf, not_exists.1 h]

/-- The squared norm is at most the probability that uniform hidden words give a reading that satisfies `θ`. -/
theorem normSq_triplesOf_le (θ : Finset (Chain G) → Prop) (I : Table G) : normSq (triplesOf θ I) ≤
    (unif (G × G → G)).pr fun β => ∃ D S, Reading S I D ∧ θ S ∧ ∀ i ∈ S, β (i.a, i.r) = i.b := by
  classical
  let Gives (D : Triple G) (β : G × G → G) : Prop := ∃ S, Reading S I D ∧ θ S ∧ ∀ i ∈ S, β (i.a, i.r) = i.b
  calc normSq (triplesOf θ I) ≤ ∑ D, (unif (G × G → G)).pr (Gives D) := sum_le_sum fun D _ => by
        by_cases zero : triplesOf θ I D = 0
        · simpa [zero] using Law.pr_nonneg _ _
        obtain ⟨S, h, holds⟩ := exists_of_triplesOf_ne_zero zero
        have chance := pr_fun_forall_eq (x := fun i : S => (i.1.a, i.1.r)) h.ideal.injOn.injective fun i => i.1.b
        rw [h.triplesOf_eq, ite_eq_left holds, norm_pow, ← pow_mul, mul_comm, pow_mul, norm_amplitude_sq, ← h.card_eq, inv_pow,
          ← one_div, ← Fintype.card_coe S, ← chance]
        exact Law.pr_mono _ fun β agree => ⟨S, h, holds, fun i hi => agree ⟨i, hi⟩⟩
    _ ≤ (unif (G × G → G)).pr fun β => ∃ D, Gives D β := by
        rw [← Law.ex_card_filter, Law.pr_eq]
        refine Law.ex_mono _ fun β => ?_
        split_ifs with some
        · refine Nat.cast_le_one.2 (card_le_one.2 fun D hD D' hD' => ?_)
          obtain ⟨S, h, -, agree⟩ := (mem_filter.1 hD).2
          obtain ⟨S', h', -, agree'⟩ := (mem_filter.1 hD').2
          obtain rfl : S = S' := h.eq_of_hidden h' fun i hi j hj ha hr => by rw [← agree i hi, ← agree' j hj, ha, hr]
          exact h.triple_unique h'
        · simp [not_exists.1 some]

/-! ## Orthogonality in expectation -/

variable [Module (ZMod 2) G]

/-- Averaging over f₁(v) kills the cross term of a database in which row `v` is empty with one in which it is short. -/
theorem ShiftFree.cross_term (free : ShiftFree r ψ) {v : G} {I I' : Table G} (ne : v ≠ r) (empty : ∀ a, I (a, v) = none)
    (short : Short v I') (g : G → Table G → ℂ) : ∑ f : G → G, g (f r) (relabel f I) * ψ (relabel f I') = 0 := by
  have shifted (w : G) : ∑ f : G → G, g (f r) (relabel f I) * ψ (shift v w (relabel f I')) =
      ∑ f : G → G, g (f r) (relabel f I) * ψ (relabel f I') := by
    refine Fintype.sum_equiv (Equiv.addLeft (Pi.single v w)) _ _ fun f => ?_
    have same : relabel (Pi.single v w + f) I = relabel f I :=
      funext fun (ℓ, v') => by by_cases row : v' = v <;> simp [relabel, row, empty]
    simp [shift, relabel_relabel, same, ne.symm]
  have total := sum_congr rfl fun w (_ : w ∈ univ) => shifted w
  rw [sum_comm, sum_eq_zero fun f _ => by rw [← mul_sum, free v ne _ (by simpa [Short] using short), mul_zero]] at total
  simpa using total

/-- **Lemma 12.4.** On a vector without a shift-invariant component, the images of different databases are orthogonal on
average over f₁. The terms of Ψ may be selected by a condition that depends on f₁(r). -/
theorem ShiftFree.orthogonal_in_expectation (free : ShiftFree r ψ) (θ : G → Finset (Chain G) → Prop) :
    (random.ex fun f => normSq (toTriplesIf (θ (f r)) f *ᵥ ψ)) =
      ∑ I, (random.ex fun f => normSq (triplesOf (θ (f r)) (relabel f I))) * ‖ψ I‖ ^ 2 := by
  let φ (I : Table G) : Ket ((G → G) × Triple G) := fun p => triplesOf (θ (p.1 r)) I p.2 * ψ (relabel p.1 I)
  have oneSided {v I I'} (D) (ne : v ≠ r) (empty : ∀ a, I (a, v) = none) (short : Short v I') :
      ∑ f, star (φ I (f, D)) * φ I' (f, D) = 0 := by
    simpa only [mul_assoc] using
      free.cross_term ne empty short fun u J => star (triplesOf (θ u) I D * ψ J) * triplesOf (θ u) I' D
  have orthogonal (I I' : Table G) (ne : I ≠ I') : braket (φ I) (φ I') = 0 := by
    rw [braket_def, Fintype.sum_prod_type, sum_comm]
    refine sum_eq_zero fun D _ => not_not.1 fun nonzero => nonzero ?_
    obtain ⟨f, -, both⟩ := exists_ne_zero_of_sum_ne_zero nonzero
    obtain ⟨S, h, -⟩ := exists_of_triplesOf_ne_zero (left_ne_zero_of_mul (star_ne_zero.1 (left_ne_zero_of_mul both)))
    obtain ⟨S', h', -⟩ := exists_of_triplesOf_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul both))
    -- Each database has a short row that is empty in the other, and one of these two rows is not row `r`.
    obtain ⟨v, empty, short⟩ := h.exists_short_row h' ne
    obtain ⟨v', empty', short'⟩ := h'.exists_short_row h ne.symm
    rcases ne_or_eq v r with other | rfl
    · exact oneSided D other empty short
    · have other : v' ≠ v := by rintro rfl; simp [Short, rowSize, empty] at short'
      simpa only [star_sum, star_mul, star_star, star_zero] using congrArg star (oneSided D other empty' short')
  have image (f D) : (∑ I, φ I) (f, D) = (toTriplesIf (θ (f r)) f *ᵥ ψ) D := by
    rw [Finset.sum_apply, toTriplesIf_mulVec]
    exact Fintype.sum_bijective _ (relabel_involutive f).bijective _ _ fun I => by rw [relabel_involutive f I]
  have pythagoras := normSq_sum_of_orthogonal univ φ fun I _ I' _ => orthogonal I I'
  simp only [normSq_eq_sum_fst, image] at pythagoras
  simp only [← Law.ex_mul_const, ← Law.ex_sum]
  rw [ex_unif, ex_unif, pythagoras, sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun f _ => Fintype.sum_bijective _ (relabel_involutive f).bijective _ _ fun I => ?_)
  simp only [relabel_involutive f I, normSq, φ, norm_mul, mul_pow, sum_mul]

/-- So the terms that a random condition selects have a small norm if, for each database, the condition is unlikely. -/
theorem ShiftFree.mean_normSq_le (free : ShiftFree r ψ) {K : Type} (μ : Law K) (θ : K → G → Finset (Chain G) → Prop) {p : ℝ}
    (rare : ∀ I, ψ I ≠ 0 → (random.ex fun f => μ.ex fun k => normSq (triplesOf (θ k (f r)) (relabel f I))) ≤ p) :
    (random.ex fun f => μ.ex fun k => normSq (toTriplesIf (θ k (f r)) f *ᵥ ψ)) ≤ p * normSq ψ := by
  rw [Law.ex_comm, μ.ex_congr fun k => free.orthogonal_in_expectation (θ k), Law.ex_sum, normSq, mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [Law.ex_mul_const, Law.ex_comm]
  by_cases zero : ψ I = 0
  · simp [zero]
  · exact mul_le_mul_of_nonneg_right (rare I zero) (sq_nonneg _)

theorem ShiftFree.mean_normSq_le_self (free : ShiftFree r ψ) (θ : G → Finset (Chain G) → Prop) :
    (random.ex fun f => normSq (toTriplesIf (θ (f r)) f *ᵥ ψ)) ≤ normSq ψ :=
  (free.mean_normSq_le (.pure ()) (fun _ => θ) fun _ _ =>
    Law.ex_le_const _ fun _ => (normSq_triplesOf_le _ _).trans (Law.pr_le_one _ _)).trans_eq (one_mul _)

/-- In particular, Ψ does not increase the norm on average. -/
theorem ShiftFree.rms_toTriples_le (free : ShiftFree r ψ) : (rms random fun f => toTriples f *ᵥ ψ) ≤ ‖ψ‖₂ :=
  (Real.sqrt_le_sqrt (free.mean_normSq_le_self fun _ _ => True)).trans_eq (norm₂_eq_sqrt ψ).symm

end QuantumLubyRackoff.Four
