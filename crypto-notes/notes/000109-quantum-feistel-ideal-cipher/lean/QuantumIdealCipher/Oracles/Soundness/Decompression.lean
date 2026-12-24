import QuantumIdealCipher.Oracles.Soundness.Lengths

/-! # Decompressing the embedded state

Decompressing `embed f` at `z` gives nearly the state in which every mean is also conditioned on the answer at `z`
(`mass_error_le`). For functions this is exact. For permutations there are two errors in the block of a set with `m`
entries. The amplitude of the uniform superposition is not quite zero, and `m` of the `M` answers are not available.
Each costs a fraction `O(m / M)` of the squared length. -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset Shared.Quantum Classical
variable {σ : Shape} {V : Type} [Fintype V] {s m : ℕ} {z : Point σ V} {J : Finset (Entry σ V)} (f : Oracle σ V → ℂ)

local notation "M" => (Fintype.card (σ.Block V) : ℝ)

/-- The block of `J` in the embedding of `f`, with every mean also conditioned on the answer at `z`. -/
def conditioned (z : Point σ V) (J : Finset (Entry σ V)) : Option (σ.Block V) → ℂ
  | none => 0
  | some a => if IsDatabase (insert (z.entry a) J) then delta (fun J' => meanGiven f (insert (z.entry a) J')) J else 0

/-! ## The answers that are not available -/

/-- The answers that are not available, each with the entry that excludes it. -/
def exclusions (z : Point σ V) (J : Finset (Entry σ V)) : Finset (σ.Block V × Entry σ V) :=
  (univ ×ˢ J).filter fun p => p.2.Excludes z p.1

theorem mem_exclusions {p : σ.Block V × Entry σ V} : p ∈ exclusions z J ↔ p.2 ∈ J ∧ p.2.Excludes z p.1 := by
  simp [exclusions]

/-- An entry excludes at most one answer. -/
theorem card_exclusions_le (hJ : Unmatched z J) : (exclusions z J).card ≤ J.card := by
  refine card_le_card_of_injOn Prod.snd (fun p hp => (mem_exclusions.1 hp).1) fun p hp q hq same => Prod.ext ?_ same
  rw [mem_coe, mem_exclusions] at hp hq
  rw [← hp.2.answer_eq (hJ _ hp.1), ← hq.2.answer_eq (hJ _ hq.1), same]

theorem card_unavailable_le (hJ : Unmatched z J) : (univ.filter fun a => ¬ Available z J a).card ≤ J.card := by
  refine (card_le_card_of_surjOn Prod.fst fun a ha => ?_).trans (card_exclusions_le hJ)
  obtain ⟨e, he⟩ := not_available.1 (mem_filter.1 ha).2
  exact ⟨(a, e), mem_exclusions.2 he, rfl⟩

/-- An answer can be excluded by at most `M` entries. -/
theorem card_excluding_le (a : σ.Block V) : ((univ.filter (Entry.Excludes · z a)).card : ℝ) ≤ M := by
  refine Nat.cast_le.2 (card_le_card_of_injOn (·.answer !z.back) (fun _ _ => mem_univ _) fun e he e' he' same => ?_)
  rw [← e.point_entry !z.back, ← e'.point_entry !z.back, (mem_filter.1 he).2, (mem_filter.1 he').2]
  exact congrArg _ same

/-- The sum of the squared amplitudes of the sets that arise from `J` by moving one entry to `z`. -/
def moved (z : Point σ V) (J : Finset (Entry σ V)) : ℝ :=
  ∑ p ∈ exclusions z J, ‖embed f (insert (z.entry p.1) (J.erase p.2))‖ ^ 2

theorem moved_nonneg : 0 ≤ moved f z J := sum_nonneg fun _ _ => sq_nonneg _

/-! ## The error in one block -/

/-- The amplitude of the uniform superposition is small, by `sum_embed_insert` and Cauchy–Schwarz. -/
theorem norm_average_le (database : IsDatabase J) (hJ : Unmatched z J) (small : J.card ≤ m) :
    ‖average fun c => embed f (extended z J c)‖ ^ 2 ≤ m * moved f z J / M ^ 2 := by
  have few : ((exclusions z J).card : ℝ) ≤ m := Nat.cast_le.2 ((card_exclusions_le hJ).trans small)
  have short : (average fun c => embed f (extended z J c)) =
      (∑ p ∈ exclusions z J, embed f (insert (z.entry p.1) (J.erase p.2))) / Fintype.card (σ.Block V) := by
    rw [average, Fintype.expect_eq_sum_div_card, exclusions, sum_filter, sum_product]
    exact congrArg (· / _) (sum_embed_insert f database hJ)
  rw [short, norm_div, div_pow, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (exclusions z J).card * moved f z J := sq_sum_le_card_mul_sum_sq
    _ ≤ m * moved f z J := mul_le_mul_of_nonneg_right few (moved_nonneg f)

/-- At an available answer, the error is just that amplitude. At any other, the amplitude of `J` adds to it. -/
theorem norm_error_le (database : IsDatabase J) (hJ : Unmatched z J) (a : σ.Block V) :
    ‖reflect (fun c => embed f (extended z J c)) (some a) - conditioned f z J (some a)‖ ^ 2 ≤
      2 * ‖average fun c => embed f (extended z J c)‖ ^ 2 + if ¬ Available z J a then 2 * ‖embed f J‖ ^ 2 else 0 := by
  set mean := average fun c => embed f (extended z J c)
  show ‖embed f (insert (z.entry a) J) - mean + embed f J - ite _ _ _‖ ^ 2 ≤ _
  by_cases available : Available z J a
  · have possible := (database.insert_iff hJ).2 available
    have error : embed f (insert (z.entry a) J) - mean + embed f J -
        delta (fun J' => meanGiven f (insert (z.entry a) J')) J = -mean := by
      rw [embed, embed, ite_eq_left possible, ite_eq_left database, delta_insert (hJ.notMem a)]
      simp only [delta, mul_sub, sum_sub_distrib]
      ring
    rw [ite_eq_left possible, ite_eq_right (not_not.2 available), error, norm_neg]
    linarith only [sq_nonneg ‖mean‖]
  · have impossible := mt (database.insert_iff hJ).1 available
    have zero : embed f (insert (z.entry a) J) = 0 := ite_eq_right impossible
    rw [ite_eq_right impossible, ite_eq_left available, zero, zero_sub, sub_zero]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_neg]
    linarith only [sq_nonneg (‖mean‖ - ‖embed f J‖)]

theorem blockMass_error_le [Nonempty V] (hJ : Unmatched z J) (small : J.card ≤ m) :
    blockMass (fun c => reflect (fun c => embed f (extended z J c)) c - conditioned f z J c) ≤
      3 * m / M * (‖embed f J‖ ^ 2 + moved f z J / M) := by
  have pos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have nonneg : 0 ≤ moved f z J := moved_nonneg f
  by_cases database : IsDatabase J
  swap
  · have impossible (a) : ¬ IsDatabase (insert (z.entry a) J) := fun h => database (h.mono (subset_insert _ _))
    refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
    simp [blockMass, reflect, average, conditioned, extended, embed, database, impossible]
  have few : ((univ.filter fun a => ¬ Available z J a).card : ℝ) ≤ m :=
    Nat.cast_le.2 ((card_unavailable_le hJ).trans small)
  have mean_le := norm_average_le f database hJ small
  have total := sum_le_sum fun a (_ : a ∈ univ) => norm_error_le f database hJ a
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at total
  set mean := average fun c => embed f (extended z J c) with mean_eq
  calc _ ≤ ‖mean‖ ^ 2 + (M * (2 * ‖mean‖ ^ 2) + m * (3 * ‖embed f J‖ ^ 2)) / M := by
        refine add_le_add ?_ (div_le_div_of_nonneg_right (total.trans ?_) pos.le)
        · simp [reflect, conditioned, mean_eq]
        · gcongr
          norm_num
    _ = 3 * ‖mean‖ ^ 2 + 3 * m / M * ‖embed f J‖ ^ 2 := by
        field_simp
        ring
    _ ≤ 3 * (m * moved f z J / M ^ 2) + 3 * m / M * ‖embed f J‖ ^ 2 := by linarith only [mean_le]
    _ = _ := by ring

/-! ## Adding up the blocks -/

/-- Removing a fixed entry multiplies the weight by `M`. -/
theorem sum_erase_le (e : Entry σ V) (G : Finset (Entry σ V) → ℝ) (nonneg : ∀ J, 0 ≤ G J) :
    ∑ J ∈ bases s z, (if e ∈ J then weight J * G (J.erase e) else 0) ≤ (∑ J ∈ bases s z, weight J * G J) / M := by
  have injective := (erase_injOn' e).mono (s₁ := ↑((bases s z).filter (e ∈ ·))) (by simp [Set.subset_def])
  have into : ((bases s z).filter (e ∈ ·)).image (·.erase e) ⊆ bases s z := by
    refine image_subset_iff.2 fun J hJ => ?_
    obtain ⟨hJ, small⟩ := mem_bases.1 (mem_filter.1 hJ).1
    exact mem_bases.2 ⟨hJ.mono (erase_subset e J), card_erase_le.trans_lt small⟩
  rw [sum_div]
  calc _ = ∑ J ∈ ((bases s z).filter (e ∈ ·)).image (·.erase e), weight J * G J / M := by
        rw [← sum_filter, sum_image injective]
        refine sum_congr rfl fun J hJ => ?_
        rw [mul_div_right_comm, ← weight_insert (notMem_erase e J), insert_erase (mem_filter.1 hJ).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg into fun J _ _ =>
        div_nonneg (mul_nonneg (weight_nonneg J) (nonneg J)) (Nat.cast_nonneg _)

/-- Each set arises from at most `M` others by moving an entry to `z`. -/
theorem sum_exclusions_le [Nonempty V] (G : Finset (Entry σ V) → σ.Block V → ℝ) (nonneg : ∀ J a, 0 ≤ G J a) :
    ∑ J ∈ bases s z, weight J * ∑ p ∈ exclusions z J, G (J.erase p.2) p.1 ≤ ∑ J ∈ bases s z, weight J * ∑ a, G J a := by
  have pos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have regroup (J : Finset (Entry σ V)) : weight J * ∑ p ∈ exclusions z J, G (J.erase p.2) p.1 =
      ∑ a, ∑ e ∈ univ.filter (Entry.Excludes · z a), if e ∈ J then weight J * G (J.erase e) a else 0 := by
    rw [mul_sum, exclusions, sum_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_filter, ← sum_filter]
    refine sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
    simp [and_comm]
  simp only [regroup]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := bases s z)]
  refine sum_le_sum fun a _ => ?_
  set total := ∑ J ∈ bases s z, weight J * G J a
  have total_nonneg : 0 ≤ total := sum_nonneg fun J _ => mul_nonneg (weight_nonneg J) (nonneg J a)
  rw [sum_comm]
  calc _ ≤ ∑ _e ∈ univ.filter (Entry.Excludes · z a), total / M :=
        sum_le_sum fun e _ => sum_erase_le e (G · a) (nonneg · a)
    _ = (univ.filter (Entry.Excludes · z a)).card * (total / M) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ M * (total / M) := mul_le_mul_of_nonneg_right (card_excluding_le a) (div_nonneg total_nonneg pos.le)
    _ = total := mul_div_cancel₀ _ pos.ne'

/-- **Decompression nearly turns the embedded state into the conditioned one.** -/
theorem mass_error_le [Nonempty V] (fits : m < s) :
    mass (Near m z) (compress s z (embed f) - blockwise s z (conditioned f z) 0) ≤
      3 * m / M * mass (Near m z) (embed f) := by
  have pos : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  have factor : 0 ≤ 3 * m / M := div_nonneg (by positivity) pos.le
  have outside : mass (fun I => I.card ≤ m ∧ ¬ InBlock s z I)
      (compress s z (embed f) - blockwise s z (conditioned f z) 0) = 0 := by
    refine sum_eq_zero fun I _ => ?_
    split_ifs with outside
    · have zero : embed f I = 0 := ite_eq_right fun database => outside.2 (database.inBlock (outside.1.trans_lt fits))
      simp [compress_outside outside.2, blockwise_outside outside.2, zero]
    · rfl
  rw [mass_near fits, mass_near fits, outside, add_zero]
  calc _ ≤ 3 * m / M * ∑ J ∈ bases (m + 1) z, weight J * (‖embed f J‖ ^ 2 + moved f z J / M) := by
        rw [mul_sum]
        refine sum_le_sum fun J hJ => ?_
        obtain ⟨hJ, small⟩ := mem_bases.1 hJ
        have room := small.trans_le fits
        simp only [Pi.sub_apply, compress_extended hJ room, blockwise_extended hJ room]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (blockMass_error_le f hJ (Nat.le_of_lt_succ small)) (weight_nonneg J)
    _ ≤ 3 * m / M * ∑ J ∈ bases (m + 1) z, weight J * blockMass fun c => embed f (extended z J c) := by
        refine mul_le_mul_of_nonneg_left ?_ factor
        simp only [blockMass, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ pos.le)
        exact sum_exclusions_le (fun J a => ‖embed f (insert (z.entry a) J)‖ ^ 2) fun _ _ => sq_nonneg _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_nonneg _)) factor

end QuantumIdealCipher.Compressed
