import PermutedCodes.HeavyNoise.Test
import PermutedCodes.Interpolation.CommonZeros
import PermutedCodes.Interpolation.Curve

/-!
# The test on one block of rows (Proposition 9.3)

A uniform block is rejected, because all the flats together take a small share of the dimension. A block of disguised
codewords is accepted if its errors are *admissible*: the last column has none, and few columns have more than the test
allows. Independent rows have admissible errors about as often as they spare the last column.
-/

noncomputable section

namespace PermutedCodes.HeavyNoise

open Finset Equiv

variable {K : Type} [Field K] {N T k : ℕ}

/-! ## Uniform input -/

/-- The quantity `ν` of the paper. It tends to 0 if `T` is logarithmic in `N`. -/
def falseAlarm (q T N : ℕ) : ℝ := (T * Real.log q + 1) * q.factorial ^ 2 / N

theorem falseAlarm_nonneg (q T N : ℕ) : 0 ≤ falseAlarm q T N := by
  have := Real.log_natCast_nonneg q
  unfold falseAlarm
  positivity

/-- There are at most `2 ^ T` guesses of the error positions. -/
theorem card_guessedExponents_mul_le (hk : 0 < k) :
    #(guessedExponents k T) * (2 ^ T * k ^ T) ≤ (T + rho k * T).choose T := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * (#(guessedExponents k T) * (2 ^ T * k ^ T))
      = #(guessedExponents k T) * (2 * 2 * k) ^ T := by rw [mul_pow, mul_pow]; ring
    _ ≤ ∑ E : Finset (Fin T) with #E = maxErrors k T, #(flatExponents (rho k * T) T E) * (4 * k) ^ T := by
      rw [← sum_mul]; exact Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _E : Finset (Fin T), (T + rho k * T).choose T :=
      (sum_le_sum fun E hE => card_flatExponents_mul_le hk (mem_filter.1 hE).2).trans (sum_le_sum_of_subset (subset_univ _))
    _ = _ := by simp

section
variable [Fintype K] [DecidableEq K]

omit [Field K] in
theorem card_relabeledColumns_le (Y : Fin T → Fin N → K) (last : Fin N) :
    #(relabeledColumns Y last) ≤ N * (Fintype.card K).factorial :=
  (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans_eq Fintype.card_perm).trans
    (Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin N)))

/-- Whatever the input, few points are predicted. -/
theorem density_predicted_le (hk : 0 < k) (tall : N ^ 2 ≤ 2 ^ T) (Y : Fin T → Fin N → K) (last : Fin N) :
    density (predicted k Y last) ≤ (T * Real.log (Fintype.card K) + 1) * ((Fintype.card K).factorial / (N * k ^ T)) := by
  have conditions : #(guessedExponents k T ×ˢ relabeledColumns Y last) * (N * k ^ T) ≤
      (Fintype.card K).factorial * (T + rho k * T).choose T :=
    calc _ ≤ #(guessedExponents k T) * (N * (Fintype.card K).factorial) * (N * k ^ T) := by
          rw [card_product]; gcongr; exact card_relabeledColumns_le Y last
      _ = (Fintype.card K).factorial * (#(guessedExponents k T) * (N ^ 2 * k ^ T)) := by ring
      _ ≤ (Fintype.card K).factorial * (#(guessedExponents k T) * (2 ^ T * k ^ T)) := by gcongr
      _ ≤ _ := Nat.mul_le_mul_left _ (card_guessedExponents_mul_le hk)
  refine (few_common_zeros (Nat.lt_mul_div_succ _ Fintype.card_pos) inf_le_left (finrank_le_inf_solutions _ _)).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card K)
  have := last.pos
  rw [mul_div_assoc, finrank_polys]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (mod_cast Nat.choose_pos (Nat.le_add_right ..)) (by positivity)]
  exact_mod_cast conditions

/-- **Proposition 9.3(a).** -/
theorem pr_accepts_unif_le (hk : 0 < k) (pos : 0 < N) (tall : N ^ 2 ≤ 2 ^ T) :
    (unif (Fin T → Fin N → K)).pr (Accepts k) ≤ falseAlarm (Fintype.card K) T N / k ^ T := by
  let last : Fin N := ⟨N - 1, by omega⟩
  have blind (y y' : Fin N → Fin T → K) (h : ∀ i ≠ last, y i = y' i) :
      predicted k (fun t i => y i t) last = predicted k (fun t i => y' i t) last := by
    unfold predicted relabeledColumns
    congr 4
    exact biUnion_congr rfl fun i hi => by simp only [h i (ne_of_mem_erase hi)]
  have heldBack := pr_heldBack_one_le last _ blind (fun y => density_predicted_le hk tall _ last) univ
    (fun (π : Perm K) y t => π (y t)) fun π _ => π.bijective.comp_left
  rw [← pr_unif_equiv (Equiv.piComm fun (_ : Fin N) (_ : Fin T) => K)]
  refine (Law.pr_mono _ ?_).trans (heldBack.trans_eq ?_)
  · rintro y ⟨i, hi, π, h⟩
    obtain rfl : i = last := Fin.ext (Nat.eq_sub_of_add_eq hi)
    exact ⟨π, mem_univ π, h⟩
  · rw [card_univ, Fintype.card_perm, falseAlarm]
    ring

end

/-! ## Disguised codewords -/

/-- `C` lies in an evaluation code whose divisor is effective and has degree at most `N / (2 ρ)`. -/
def HasLowDegree (k : ℕ) (C : LinearCode K (Fin N)) : Prop :=
  ∃ X : Curve K N, 0 ≤ X.G ∧ 2 * rho k * deg X.G ≤ N ∧ (C : Set (Fin N → K)) ⊆ X.code

/-- The columns with more errors than the test allows, if row `t` has errors at the positions `U t`. -/
def spoiled (k : ℕ) (U : Fin T → Finset (Fin N)) : Finset (Fin N) := {i | maxErrors k T < #{t | i ∈ U t}}

/-- The last column has no errors, and at most a tenth of the columns have too many. -/
def Admissible (k : ℕ) (last : Fin N) (U : Fin T → Finset (Fin N)) : Prop := (∀ t, last ∉ U t) ∧ 10 * #(spoiled k U) ≤ N

/-- Four fifths of the columns give more zeros on the curve than the degree allows. -/
theorem enough_zeros {q ρ S : ℕ} {D : ℤ} (hρ : 0 < ρ) (hq : 64 * ρ ^ 2 ≤ q) (hT : 0 < T) (hN : 0 < N) (hD : 2 * ρ * D ≤ N)
    (hS : 4 * N ≤ 5 * S) : (ρ * T : ℕ) * D < ((T : ℤ) - (ρ * T / q + 1 : ℕ) + 1) * S := by
  replace hq : 64 * ρ ≤ q := by linarith [Nat.le_mul_of_pos_left ρ hρ]
  have small : 64 * (ρ * T / q) ≤ T :=
    (Nat.mul_div_le_mul_div_assoc ..).trans (Nat.div_le_of_le_mul (mul_assoc 64 ρ T ▸ Nat.mul_le_mul_right T hq))
  generalize ρ * T / q = j at small
  have := Nat.mul_le_mul_right S small
  have := Nat.mul_le_mul_left T hS
  have := Nat.mul_pos hT hN
  have := mul_le_mul_of_nonneg_left hD (Int.natCast_nonneg T)
  zify at *
  linarith

/-- **Proposition 9.3(b).** -/
theorem accepts_of_admissible [Fintype K] [DecidableEq K] {C : LinearCode K (Fin N)} (hk : 2 ≤ k) (hC : HasLowDegree k C)
    (hq : 64 * rho k ^ 2 ≤ Fintype.card K) (hT : 0 < T) (hN : 10 ≤ N) {last : Fin N} (isLast : last.1 + 1 = N)
    {U : Fin T → Finset (Fin N)} (hU : Admissible k last U) (σ : Perm (Fin N)) (π : Fin N → Perm K)
    {c Y : Fin T → Fin N → K} (hc : ∀ t, c t ∈ C) (hY : ∀ t, ∀ i ∉ U t, Y t i = π i (c t (σ i))) : Accepts k Y := by
  obtain ⟨X, effective, low, sub⟩ := hC
  refine ⟨last, isLast, (π last).symm, fun Ψ ⟨hΨ, solves⟩ => ?_⟩
  -- The true point of an unspoiled column lies on one of the guessed flats.
  have zeros : ∀ i ∈ (spoiled k U)ᶜ.erase last, Ψ.VanishesToOrder (fun t => c t (σ i)) T := fun i hi => by
    obtain ⟨ne, few⟩ : i ≠ last ∧ #{t | i ∈ U t} ≤ maxErrors k T := by simpa [spoiled] using hi
    obtain ⟨E, covers, card⟩ := exists_superset_card_eq few (by simpa using maxErrors_le k T)
    refine vanishes_on_flat (E := E) (a := fun t => (π i).symm (Y t i)) hΨ (fun β hβ => ?_) fun t ht => ?_
    · exact mem_solutions.1 solves (β, _) <| mem_product.2 ⟨mem_biUnion.2 ⟨E, by simpa using card, hβ⟩,
        mem_biUnion.2 ⟨i, by simpa using ne, mem_image.2 ⟨(π i).symm, mem_univ _, rfl⟩⟩⟩
    · simp [hY t i fun h => ht (covers (by simpa using h))]
  have many : 4 * N ≤ 5 * #(((spoiled k U)ᶜ.erase last).image σ) := by
    have := pred_card_le_card_erase (s := (spoiled k U)ᶜ) (a := last)
    have := hU.2
    rw [card_compl, Fintype.card_fin] at *
    rw [card_image_of_injective _ σ.injective]
    omega
  -- So `Ψ` vanishes on the whole curve, and the last column is a relabeled point of it.
  simp only [hY _ last (hU.1 _), symm_apply_apply]
  exact X.vanishes_along_of_effective effective (fun t => sub (hc t)) hΨ _ (forall_mem_image.2 zeros)
    (enough_zeros (rho_pos (by omega)) hq hT (by omega) low many) _

/-! ## Random errors -/

variable {Ω : Type} {ν : Law Ω} {U : Ω → Finset (Fin N)}

/-- If each position is in error with probability at most `1 - 1 / k`, few columns are spoiled. -/
theorem pr_many_spoiled_le (hk : 0 < k) (rate : ∀ i, ν.pr (i ∈ U ·) ≤ 1 - 1 / k) :
    (ν.iid (Fin T)).pr (fun ω => N < 10 * #(spoiled k fun t => U (ω t))) ≤ 10 * k ^ 2 / T := by
  have pos : (0 : ℝ) < k := mod_cast hk
  have column (i : Fin N) : (ν.iid (Fin T)).pr (fun ω => maxErrors k T < #{t | i ∈ U (ω t)}) ≤ k ^ 2 / T := by
    refine (Law.pr_mono _ fun ω h => ?_).trans <| (pr_many_independent_le (fun _ : Fin T => ν) (fun _ ω => i ∈ U ω)
      (fun _ => rate i) (δ := 1 / (2 * k)) (by positivity)).trans_eq (by rw [Fintype.card_fin]; field_simp; ring)
    rw [← not_le, le_maxErrors_iff hk, not_le, ← Nat.cast_lt (α := ℝ)] at h
    push_cast at h
    rw [Fintype.card_fin, show (1 - 1 / k + 1 / (2 * k) : ℝ) * T = (2 * k * T - T) / (2 * k) by field_simp; ring,
      div_lt_iff₀ (by positivity)]
    linarith
  refine (Law.pr_mono _ fun ω h => ?_).trans <|
    (pr_many_le _ _ (by positivity) column (δ := 1 / 10) (by norm_num)).trans_eq (by ring)
  rw [spoiled, ← Nat.cast_lt (α := ℝ)] at h
  push_cast [Fintype.card_fin] at h ⊢
  linarith

/-- **Proposition 9.3(c).** Condition on the last column being spared. The rows stay independent. -/
theorem le_pr_admissible (hk : 0 < k) {last : Fin N} (pos : 0 < ν.pr (last ∉ U ·))
    (others : ∀ i, ν.pr (last ∉ U ·) / k ≤ ν.pr fun ω => last ∉ U ω ∧ i ∉ U ω) :
    ν.pr (last ∉ U ·) ^ T * (1 - 10 * k ^ 2 / T) ≤ (ν.iid (Fin T)).pr fun ω => Admissible k last fun t => U (ω t) := by
  have rate (i : Fin N) : (ν.cond (last ∉ U ·)).pr (i ∈ U ·) ≤ 1 - 1 / k := by
    rw [le_sub_comm, ← Law.pr_not, Law.pr_cond pos, le_div_iff₀ pos]
    exact le_of_eq_of_le (by ring) (others i)
  unfold Admissible
  rw [← Law.pr_mul_pr_cond, Law.pr_iid_forall ν (last ∉ U ·), Fintype.card_fin,
    Law.pi_cond (E := fun _ ω => last ∉ U ω) fun _ => pos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sub_le_comm, ← Law.pr_not]
  simpa only [not_le] using pr_many_spoiled_le hk rate

end PermutedCodes.HeavyNoise
