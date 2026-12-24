import CollisionMemory.Moments.Run

/-!
# The second moment of the differences (Lemma 10.6, Step 4)

The squared differences of order `k` add up to at most the geometric mean of two energies, times `k` logarithms. One energy is
always at most about `(4.5 t)^k`, and the other has mean at most `(2t)^k`.
-/

noncomputable section
namespace CollisionMemory.Moments
open Finset Function Shared.Quantum
variable {ι X Y L : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype L]

/-- The weights of a difference at the input `f`. A position with the block `B` of labels changes to the value `new B`. -/
def changed (f : X → Y) (new : Finset ι → Y) (J : ι → X) (j : X) : Weight Y :=
  if block J j = ∅ then always (f j) else always (new (block J j)) - always (f j)

/-- The registers of the positions in `J`, whose values change from `f` to `f'`. -/
def registers (P : ℕ) (J : ι → X) (f f' : X → Y) (j : X) : Law (Weight Y) :=
  if block J j = ∅ then Law.pure (always (f j)) else register P (delayed (f j) (f' j))

/-- For each input, we may bound the damped energy by its worst case. -/
theorem sum_changed_sq_le (A : Computation X Y) (t : ℕ) {r η c : ℝ} {P : ℕ} (r_nonneg : 0 ≤ r) (r_lt : r < 1)
    (η_nonneg : 0 ≤ η) (damping : 1 - r = η * (1 + r)) (one_le : 1 ≤ c) (loss_le : loss r P ≤ c) (f : X → Y)
    (new : Finset ι → Y) :
    (∑ J : ι → X, normSq (run A t (product (changed f new J)))) ^ 2 ≤
      (c ^ Fintype.card ι) ^ 2 * ((1 + 9 * η) ^ t * (9 / 2 * t) ^ Fintype.card ι) *
        ∑ J : ι → X, energy (run A t) (registers P J f fun j => new (block J j)) := by
  have worst := sum_energy_le (ι := ι) A (γ := 1 + 9 * η) (z := 9 / 2) (by linarith) (by norm_num) (fun j => Law.pure (f j))
    (fun j B => register P (damped r (delayed (f j) (new B))))
    (fun j B => by
      rw [ex_register_damped r_nonneg r_lt.le P _ fun c u => by simp [mul_pow]]
      simp [delayed_nil])
    (fun j B => grows_damped r_nonneg r_lt.le η_nonneg damping P (f j) (new B)) t
  replace worst := (sum_le_sum fun J _ => le_mul_of_one_le_left (energy_nonneg _ _) (one_le_choices (block J))).trans worst
  have nonneg (J : ι → X) := mul_nonneg (sq_nonneg (c ^ Fintype.card ι))
    (energy_nonneg (run A t) (registers P J f fun j => new (block J j)))
  rw [mul_right_comm, mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left worst (sum_nonneg fun J _ => nonneg J))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun J _ => nonneg J) (fun J _ => energy_nonneg _ _) fun J _ => ?_
  have count : c ^ Fintype.card ι = ∏ j, c ^ (block J j).card := by
    rw [prod_pow_eq_pow_sum]
    exact congrArg _ (card_eq_sum_card_fiberwise (f := J) fun _ _ => mem_univ _)
  rw [count]
  refine normSq_sq_le _ (fun j => pow_nonneg (zero_le_one.trans one_le) _) fun j => ?_
  by_cases h : block J j = ∅
  · simp only [changed, registers, ite_eq_left h]
    exact (between_self _).mono (one_le_pow₀ one_le)
  · simp only [changed, registers, ite_eq_right h]
    exact (between_register r_nonneg r_lt P (delayed (f j) (new (block J j)))).mono
      (loss_le.trans (le_self_pow₀ one_le (mt card_eq_zero.1 h)))

variable [Nonempty Y]

omit [Fintype Y] in
theorem ex_comp_injective [Finite Y] {α β : Type} [Finite α] [Finite β] {e : α → β} (injective : e.Injective)
    (φ : (α → Y) → ℝ) : ((unif (β → Y)).ex fun z => φ fun a => z (e a)) = (unif (α → Y)).ex φ := by
  rw [unif_fun, unif_fun]
  exact congrArg (·.ex φ) (Law.pi_map_comp (fun _ : β => unif Y) injective)

/-- Each position takes the value of one of its labels. For a fixed choice of these labels the new values are uniform. -/
theorem ex_chosen_le (J : ι → X) {φ : (X → Y) → ℝ} (nonneg : ∀ f, 0 ≤ φ f)
    (reads : ∀ f f', (∀ j, block J j ≠ ∅ → f j = f' j) → φ f = φ f') {new : (ι → Y) → Finset ι → Y}
    (chosen : ∀ y B, B ≠ ∅ → ∃ i ∈ B, new y B = y i) :
    ((unif (ι → Y)).ex fun y => φ fun j => new y (block J j)) ≤ choices (block J) * (unif (X → Y)).ex φ := by
  -- A position with no labels gets a label of its own.
  let options (j : X) : Finset (ι ⊕ X) := if block J j = ∅ then {Sum.inr j} else (block J j).image Sum.inl
  have count : choices (block J) = (Fintype.piFinset options).card := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine prod_congr rfl fun j _ => congrArg _ ?_
    by_cases h : block J j = ∅
    · simp [options, h]
    · simp only [options, ite_eq_right h, card_image_of_injective _ Sum.inl_injective]
      exact max_eq_right (card_pos.2 (nonempty_iff_ne_empty.2 h))
  have position {j : X} {a : ι ⊕ X} (h : a ∈ options j) : Sum.elim J id a = j := by
    simp only [options] at h
    split_ifs at h
    · rw [mem_singleton.1 h]; rfl
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 hi).2
  have covered (z : ι ⊕ X → Y) :
      (φ fun j => new (fun i => z (Sum.inl i)) (block J j)) ≤ ∑ s ∈ Fintype.piFinset options, φ fun j => z (s j) := by
    have pick (j : X) : ∃ a ∈ options j, block J j ≠ ∅ → new (fun i => z (Sum.inl i)) (block J j) = z a := by
      by_cases h : block J j = ∅
      · exact ⟨Sum.inr j, by simp [options, h], fun ne => absurd h ne⟩
      · obtain ⟨i, hi, eq⟩ := chosen (fun i => z (Sum.inl i)) _ h
        exact ⟨Sum.inl i, by simpa [options, h] using hi, fun _ => eq⟩
    choose s mem agrees using pick
    exact (reads _ _ agrees).trans_le
      (single_le_sum (f := fun s : X → ι ⊕ X => φ fun j => z (s j)) (fun _ _ => nonneg _) (Fintype.mem_piFinset.2 mem))
  rw [← ex_comp_injective (e := (Sum.inl : ι → ι ⊕ X)) Sum.inl_injective]
  refine (Law.ex_mono _ covered).trans_eq ?_
  rw [Law.ex_sum, count, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun s hs =>
    ex_comp_injective (LeftInverse.injective (g := Sum.elim J id) fun j => position (Fintype.mem_piFinset.1 hs j)) φ

/-- The register of a position whose old and new values are uniform. -/
def randomRegister (Y : Type) [Fintype Y] [Nonempty Y] (P : ℕ) : Law (Weight Y) :=
  (unif Y).bind fun new => (unif Y).bind fun old => register P (delayed old new)

theorem ex_energy_registers (Ψ : HistorySum X Y L) (P : ℕ) (J : ι → X) :
    ((unif (X → Y)).ex fun f' => (unif (X → Y)).ex fun f => energy Ψ (registers P J f f')) =
      energy Ψ fun j => if block J j = ∅ then (unif Y).map always else randomRegister Y P := by
  obtain ⟨F, hF⟩ : ∃ F : X → Y → Y → Law (Weight Y), ∀ j new,
    F j new = fun old => if block J j = ∅ then Law.pure (always old) else register P (delayed old new) := ⟨_, fun _ _ => rfl⟩
  have old (f' : X → Y) :
      ((unif (X → Y)).ex fun f => energy Ψ (registers P J f f')) = energy Ψ fun j => (unif Y).bind (F j (f' j)) := by
    rw [← ex_energy Ψ fun j => F j (f' j)]
    unfold registers
    simp only [hF]
  simp only [old]
  rw [ex_energy Ψ fun j new => (unif Y).bind (F j new)]
  refine congrArg (energy Ψ) (funext fun j => ?_)
  by_cases h : block J j = ∅
  · simp only [hF, ite_eq_left h, Law.bind_const, Law.map]
  · simp only [hF, ite_eq_right h, randomRegister]

theorem ex_energy_le (Ψ : HistorySum X Y L) (P : ℕ) (J : ι → X) {new : (ι → Y) → Finset ι → Y}
    (chosen : ∀ y B, B ≠ ∅ → ∃ i ∈ B, new y B = y i) :
    ((unif (ι → Y)).ex fun y => (unif (X → Y)).ex fun f => energy Ψ (registers P J f fun j => new y (block J j))) ≤
      choices (block J) * energy Ψ fun j => if block J j = ∅ then (unif Y).map always else randomRegister Y P := by
  have reads (f f' f'' : X → Y) (same : ∀ j, block J j ≠ ∅ → f' j = f'' j) : registers P J f f' = registers P J f f'' := by
    funext j
    unfold registers
    split_ifs with h
    exacts [rfl, by rw [same j h]]
  have bound := ex_chosen_le J (φ := fun f' => (unif (X → Y)).ex fun f => energy Ψ (registers P J f f'))
    (fun f' => Law.ex_nonneg _ _ fun f => energy_nonneg Ψ (registers P J f f'))
    (fun f' f'' same => by simp only [reads _ f' f'' same]) chosen
  rwa [ex_energy_registers] at bound

/-- The plain energy has mean at most `(2t)^k`. -/
theorem ex_sum_energy_le (A : Computation X Y) (t P : ℕ) {new : (ι → Y) → Finset ι → Y}
    (chosen : ∀ y B, B ≠ ∅ → ∃ i ∈ B, new y B = y i) :
    ((unif (ι → Y)).ex fun y => (unif (X → Y)).ex fun f =>
      ∑ J : ι → X, energy (run A t) (registers P J f fun j => new y (block J j))) ≤ (2 * t) ^ Fintype.card ι := by
  have empty : ((randomRegister Y P).ex fun u => ‖u []‖ ^ 2) = 0 := by simp [randomRegister, register, delayed_nil]
  have grows : Grows 1 2 (randomRegister Y P) ((unif Y).map always) := grows_register P
  have mean := sum_energy_le (ι := ι) A (γ := 1) (z := 2) le_rfl le_rfl (fun _ => unif Y) (fun _ _ => randomRegister Y P)
    (fun _ _ => empty) (fun _ _ => grows) t
  rw [one_pow, one_mul] at mean
  simp only [Law.ex_sum]
  exact le_trans (sum_le_sum fun J _ => ex_energy_le (run A t) P J chosen) mean

/-- **The second moment,** for a uniform input and uniform new values. -/
theorem ex_sum_changed_sq_le (A : Computation X Y) {t d S : ℕ} (t_le : t ≤ d) (S_pos : 1 ≤ S) (S_le : S ≤ d)
    {new : (ι → Y) → Finset ι → Y} (chosen : ∀ y B, B ≠ ∅ → ∃ i ∈ B, new y B = y i) :
    ((unif (ι → Y)).ex fun y => (unif (X → Y)).ex fun f =>
      (∑ J : ι → X, normSq (run A t (product (changed f (new y) J)))) ^ 2) ≤
        Real.exp (S / 40) * ((d * (4 / 3 * Real.logb 2 (d / S) + 15)) ^ 2) ^ Fintype.card ι := by
  have S_real : (0 : ℝ) < S := Nat.cast_pos.2 S_pos
  have d_real : (0 : ℝ) < d := Nat.cast_pos.2 (S_pos.trans S_le)
  have ratio : (1 : ℝ) ≤ d / S := (one_le_div S_real).2 (Nat.cast_le.2 S_le)
  have lg := Real.logb_nonneg one_lt_two ratio
  obtain ⟨r, P, r_nonneg, r_lt, damping, loss_le⟩ := exists_damping ratio
  have growth : (1 + 9 * (1 / (360 * (d / S : ℝ)))) ^ d ≤ Real.exp (S / 40) :=
    (Real.one_add_pow_le_exp_mul (neg_one_lt_zero.le.trans (by positivity)) d).trans_eq (congrArg _ (by field_simp; norm_num))
  have η_nonneg : 0 ≤ 1 / (360 * (d / S : ℝ)) := by positivity
  generalize 1 / (360 * (d / S : ℝ)) = η at damping growth η_nonneg
  obtain ⟨c, hc⟩ : ∃ c, c = (4 / 3 * Real.logb 2 (d / S) + 15) / 3 := ⟨_, rfl⟩
  rw [← hc] at loss_le
  refine (Law.ex_mono _ fun y => Law.ex_mono _ fun f =>
    sum_changed_sq_le A t r_nonneg r_lt η_nonneg damping (by linarith) loss_le f (new y)).trans ?_
  simp only [Law.ex_const_mul]
  refine (mul_le_mul_of_nonneg_left (ex_sum_energy_le A t P chosen) (by positivity)).trans ?_
  have t_real : (t : ℝ) ≤ d := Nat.cast_le.2 t_le
  have growth := (pow_le_pow_right₀ (by linarith) t_le).trans growth
  calc _ ≤ (c ^ Fintype.card ι) ^ 2 * (Real.exp (S / 40) * (9 / 2 * d) ^ Fintype.card ι) * (2 * d) ^ Fintype.card ι := by
        gcongr
    _ = _ := by
      rw [show (d * (4 / 3 * Real.logb 2 (d / S) + 15)) ^ 2 = c * c * (9 / 2 * d) * (2 * d) by rw [hc]; ring,
        mul_pow (c * c * _), mul_pow (c * c), mul_pow c]
      generalize (9 / 2 * (d : ℝ)) ^ Fintype.card ι = a, (2 * (d : ℝ)) ^ Fintype.card ι = b, c ^ Fintype.card ι = e
      ring

end CollisionMemory.Moments
