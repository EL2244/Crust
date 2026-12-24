import QuantumLubyRackoff.FourRounds.Entry

/-! # One query, when there is no entry at x

C₂ puts b in uniform superposition, and then C₃ does the same for c. The result is the image of a new partial entry, except
for the terms with a repeated a, with hidden words that are no longer generic, or with a repeated c. By Lemma 12.4, the norm
of each kind of term is a classical probability. This is the first case of Lemma 12.5. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
open Database (size)
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {ℓ r : G} {t : ℕ} {ψ : Ket (Table G)}

/-- Terms that occur only in a bad event weigh no more than its probability. -/
theorem ex_normSq_triplesOf_le {K : Type} (μ : Law K) {θ : K → Finset (Chain G) → Prop} {I : K → Table G} (bad : K → Prop)
    (h : ∀ k S D, Reading S (I k) D → θ k S → bad k) : (μ.ex fun k => normSq (triplesOf (θ k) (I k))) ≤ μ.pr bad := by
  rw [← zero_add (μ.pr bad)]
  refine μ.ex_le_add_pr le_rfl (fun _ => (normSq_triplesOf_le _ _).trans (Law.pr_le_one _ _)) fun k good => ?_
  exact (normSq_triplesOf_le _ _).trans_eq (Law.pr_eq_zero _ fun _ ⟨D, S, reading, holds, _⟩ => good (h k S D reading holds))

variable [Module (ZMod 2) G]

/-- The word a is a repeat with probability at most t/N over f₁. -/
theorem repeated_a (no : HasNoEntry (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => toTriples f *ᵥ ψ - toTriplesIf (FitsA (ℓ + f r)) f *ᵥ ψ) ≤ √(t / Fintype.card G) * ‖ψ‖₂ := by
  simp only [toTriplesIf_sub (θ := fun _ => True) fun _ _ => trivial]
  refine rms_le_sqrt_mul (free.mean_normSq_le (.pure ()) (fun _ u S => True ∧ ¬FitsA (ℓ + u) S) fun I ne => ?_)
  simp only [Law.ex_pure]
  refine (ex_normSq_triplesOf_le _
    (fun f => ∃ x ∈ univ.filter fun x => (I x).isSome, x.2 ≠ r ∧ f r + f x.2 = ℓ + x.1) ?_).trans
    ((Law.pr_exists_mem_le_card_mul _ _ fun x _ => pr_le_of_xor_eq r x.2 _ fun _ h => h).trans ?_)
  · rintro f S D reading ⟨-, repeated⟩
    obtain ⟨j, hj, same⟩ : ∃ j ∈ S, j.a = ℓ + f r := by simpa [FitsA] using repeated
    have entry : I (j.a + f j.r, j.r) = some (j.c, j.d) := reading.ideal.value j hj
    refine ⟨(j.a + f j.r, j.r), by simp [entry], ?_, by simp only [same]; cancel_xor⟩
    rintro (rfl : j.r = r)
    exact ne (no I (j.c, j.d) (by simpa [same] using entry))
  · rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (small I ne)) (Nat.cast_nonneg _)

/-- The hidden words stop being generic with probability O(t³/N). This term limits the theorem to N^(1/5) queries. -/
theorem not_generic (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => place (side false, ℓ + f r) r fun b =>
      toTriplesIf (FitsA (ℓ + f r)) f *ᵥ ψ - toTriplesIf (FitsB (ℓ + f r) r b) f *ᵥ ψ) ≤
      √(2 * t * (t + 1) ^ 2 / Fintype.card G) * ‖ψ‖₂ := by
  have discarded (a b : G) := toTriplesIf_sub (θ := FitsA a) (θ' := FitsB a r b) fun _ => And.left
  simp only [discarded]
  refine rms_le_sqrt_mul ((Law.ex_mono _ fun _ => normSq_place_le _ _ _).trans
    (free.mean_normSq_le (unif G) (fun b u S => FitsA (ℓ + u) S ∧ ¬FitsB (ℓ + u) r b S) fun I ne =>
      Law.ex_le_const _ fun f => ?_))
  refine le_trans
    (le_of_le_of_eq (Law.ex_mono _ fun b => (normSq_triplesOf_le _ _).trans (Law.pr_mono _ ?_)) (Law.ex_comm _ _ _))
    (pr_not_extends r ((size_relabel f I).trans_le (small I ne)))
  rintro β ⟨D, S, reading, ⟨fits, fails⟩, agree⟩
  have same : S.image (fun i => (i.r, β (i.a, i.r))) = pairs S := image_congr fun i hi => congrArg _ (agree i hi)
  simp only [reading.domain_eq, image_image, comp_def, same]
  exact ⟨reading.generic, fun h => fails ⟨fits, h⟩⟩

/-- The uniform word c is a repeat with probability at most t/N. -/
theorem repeated_c (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => place (side false, ℓ + f r) r fun b => place (middle, b) (ℓ + f r) fun c =>
      toTriplesIf (FitsB (ℓ + f r) r b) f *ᵥ ψ - toTriplesIf (FitsC (ℓ + f r) r b c) f *ᵥ ψ) ≤
      √(t / Fintype.card G) * ‖ψ‖₂ := by
  have discarded (a b c : G) := toTriplesIf_sub (θ := FitsB a r b) (θ' := FitsC a r b c) fun _ => And.left
  simp only [discarded]
  have mean := free.mean_normSq_le ((unif G).prod (unif G))
    (fun p u S => FitsB (ℓ + u) r p.1 S ∧ ¬FitsC (ℓ + u) r p.1 p.2 S) (p := t / Fintype.card G)
  simp only [Law.ex_prod] at mean
  refine rms_le_sqrt_mul
    ((Law.ex_mono _ fun _ => (normSq_place_le _ _ _).trans (Law.ex_mono _ fun _ => normSq_place_le _ _ _)).trans
    (mean fun I ne => Law.ex_le_const _ fun f => Law.ex_le_const _ fun b => ?_))
  refine (ex_normSq_triplesOf_le _ (· ∈ used I) ?_).trans ?_
  · rintro c S D reading ⟨fits, fails⟩
    rw [← used_relabel f, reading.mem_used]
    simpa [FitsC, fits] using fails
  · rw [pr_unif_mem]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_used_le I).trans (small I ne))) (Nat.cast_nonneg _)

/-- These three kinds of terms are the whole error. -/
theorem HasNoEntry.mismatch_eq (no : HasNoEntry (ℓ, r) ψ) (f : G → G) :
    let a := ℓ + f r
    mismatch f ℓ r ψ =
      (cell₃ false a r).compress *ᵥ ((cell₂ false a).compress *ᵥ (toTriples f *ᵥ ψ - toTriplesIf (FitsA a) f *ᵥ ψ) +
        place (side false, a) r fun b => toTriplesIf (FitsA a) f *ᵥ ψ - toTriplesIf (FitsB a r b) f *ᵥ ψ) +
      place (side false, a) r fun b => place (middle, b) a fun c =>
        toTriplesIf (FitsB a r b) f *ᵥ ψ - toTriplesIf (FitsC a r b c) f *ᵥ ψ := by
  intro a
  have zero (J y) : ψ (update J (ℓ, r) (some y)) = 0 := no _ y (update_self ..)
  have new : HasPartialEntry (ℓ, r) (onCell (ℓ, r) decompressLeft *ᵥ ψ) :=
    ⟨fun I h => by simp [onCell_mulVec, h, decompressLeft_none, zero],
      fun I c d h => by rw [onCell_mulVec, h, decompressLeft_complete, zero]⟩
  have uniform (c : G) : (amplitude G)⁻¹ • remove (ℓ, r) (c, none) *ᵥ onCell (ℓ, r) decompressLeft *ᵥ ψ = ψ := by
    ext J
    rw [Pi.smul_apply, remove_mulVec, onCell_mulVec_update, decompressLeft_partial]
    rcases entry : J (ℓ, r) with _ | y
    · have same : update J (ℓ, r) none = J := update_eq_self_iff.2 entry.symm
      simp [zero, same, amplitude_ne_zero]
    · simp [no J y entry]
  have first := compress_of_blank (side false, a) r (φ := toTriplesIf (FitsA a) f *ᵥ ψ) fun D v filled => by
    by_contra ne
    obtain ⟨I, -, S, reading, fits⟩ := exists_reading ne
    obtain ⟨j, hj, same⟩ := reading.two.source a v filled
    exact fits j hj same
  have second (b : G) := compress_of_blank (middle, b) a (φ := toTriplesIf (FitsB a r b) f *ᵥ ψ) fun D v filled => by
    by_contra ne
    obtain ⟨I, -, S, reading, fits⟩ := exists_reading ne
    obtain ⟨j, hj, same⟩ := reading.three.source b v filled
    exact fits.2.1 _ (mem_image_of_mem _ hj) same
  rw [mismatch, new.toTriples_eq, mulVec_sub, first]
  simp only [uniform, ← place_sub]
  rw [sub_add_sub_cancel, mulVec_sub, cell₃_place]
  simp only [second]
  exact (sub_add_sub_cancel _ _ _).symm

theorem no_entry (no : HasNoEntry (ℓ, r) ψ) (small : SizeLE t ψ) (free : ShiftFree r ψ) :
    (rms random fun f => mismatch f ℓ r ψ) ≤
      (2 * √(t / Fintype.card G) + √(2 * t * (t + 1) ^ 2 / Fintype.card G)) * ‖ψ‖₂ := by
  simp only [no.mismatch_eq]
  exact (rms_compress_add_le (rms_compress_add_le (repeated_a no small free) (not_generic small free))
    (repeated_c small free)).trans_eq (by ring)

end QuantumLubyRackoff.Four
