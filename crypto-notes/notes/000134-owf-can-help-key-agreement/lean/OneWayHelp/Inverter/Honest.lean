import OneWayHelp.Inverter.Alice
import OneWayHelp.Inverter.Bob

/-!
# The inverter answers honest queries

Lemma 11.3 of the paper, with the conclusion that it draws from it: for a query that is fixed in advance, the hat is
rarely more than four times the number of real preimages.

A pattern mixes added keys of both parties and of many parameters, and each such class needs its own exponent. As in
Section 12.5, one class carries a noticeable share of the pattern's cost. We use its exponent. What is gained on that
class pays for the crude bound on all the others.
-/

noncomputable section
namespace OneWayHelp

/-- The records that use the added key of one side. -/
def SessionData.newKey {κ : Param} (D : SessionData κ) : Side → Action κ → Outcome κ → Set (Record κ)
  | .alice => D.newA
  | .bob => D.newB

/-- The exponent at which a class gains. -/
def Side.exponent (κ : Param) : Side → ℝ
  | .alice => 2 + Alice.excess κ
  | .bob => 2

/-- The cost in bits of one session of a pattern. Compare the paper's (12.1). -/
def Side.cost (κ : Param) : Side → ℝ
  | .alice => κ.real ^ 6
  | .bob => κ.real ^ 2

theorem Side.two_le_exponent (κ : Param) : ∀ k : Side, 2 ≤ k.exponent κ
  | .alice => le_add_of_nonneg_right (Alice.excess_pos κ).le
  | .bob => le_rfl

theorem Side.cost_nonneg (κ : Param) (k : Side) : 0 ≤ k.cost κ := by cases k <;> exact pow_nonneg κ.real_pos.le _

/-- Every session costs at most its cost, with `12 κ` bits to spare. A session of the chosen class also gains `κ / 64`
times its cost. -/
theorem hasFactor_newKey (chosen : Side × Param) (k : Side) (κ : Param) :
    HasFactor (chosen.1.exponent chosen.2) (fun D : SessionData κ => D.newKey k) SessionData.records
      (2 ^ (-12 * κ.real + k.cost κ - chosen.2.real / 64 * if (k, κ) = chosen then k.cost κ else 0)) := by
  have pos := κ.real_pos
  split_ifs with h
  · subst h
    cases k
    · exact Alice.gain.mono <| two_rpow_le <| by
        simp only [Side.cost]; linarith [κ.real_pow_lt 1 6, κ.real_pow_lt 1 7]
    · exact Bob.gain.mono <| two_rpow_le <| by simp only [Side.cost]; linarith [κ.real_pow_lt 1 2, κ.real_pow_lt 1 3]
  · cases k
    · exact (Alice.loss (Side.two_le_exponent ..)).mono <| two_rpow_le <| by
        simp only [Side.cost]; linarith [κ.real_pow_lt 1 6]
    · exact (Bob.loss (Side.two_le_exponent ..)).mono <| two_rpow_le <| by
        simp only [Side.cost]; linarith [κ.real_pow_lt 1 2]

/-- The parameters are powers of two, so their reciprocals have a small sum. -/
theorem Param.sum_one_div_real_le (B : Finset Param) {m : ℝ} (pos : 0 < m) (le : ∀ κ ∈ B, m ≤ κ.real) :
    ∑ κ ∈ B, 1 / κ.real ≤ 2 / m := by
  induction B using Finset.induction_on_min generalizing m with
  | empty => rw [Finset.sum_empty]; positivity
  | insert κ B least ih =>
    have κ0 := κ.real_pos
    have double (κ' : Param) (h : κ' ∈ B) : 2 * κ.real ≤ κ'.real := by
      obtain ⟨i, -, hi⟩ := κ.2
      obtain ⟨j, -, hj⟩ := κ'.2
      have lt : κ.val < κ'.val := least κ' h
      have : 2 * κ.val ≤ κ'.val := by
        rw [hi, hj] at lt ⊢
        exact pow_succ' 2 i ▸ Nat.pow_le_pow_right two_pos ((Nat.pow_lt_pow_iff_right one_lt_two).1 lt)
      unfold real
      exact_mod_cast this
    rw [Finset.sum_insert fun h => lt_irrefl κ (least κ h)]
    calc _ ≤ 1 / κ.real + 2 / (2 * κ.real) := add_le_add le_rfl (ih (by positivity) double)
      _ = 2 / κ.real := by ring
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_two pos (le κ (Finset.mem_insert_self ..))

variable {ι T : Type} {κ : ι → Param}

/-- Some class gains as much as all the sessions cost. -/
theorem exists_heavy_class (S : Finset ι) (side : ι → Side) (κ : ι → Param) : ∃ chosen : Side × Param,
    ∑ σ ∈ S, (side σ).cost (κ σ) ≤
      chosen.2.real / 64 * ∑ σ ∈ S, if (side σ, κ σ) = chosen then (side σ).cost (κ σ) else 0 := by
  by_contra! light
  simp only [← Finset.sum_filter] at light
  have each (c : Side × Param) : ∑ σ ∈ S with (side σ, κ σ) = c, (side σ).cost (κ σ) <
      64 * (∑ σ ∈ S, (side σ).cost (κ σ)) * (1 / c.2.real) := by
    rw [mul_one_div, lt_div_iff₀ c.2.real_pos]
    linarith [light c]
  have pos : 0 < ∑ σ ∈ S, (side σ).cost (κ σ) := lt_of_le_of_lt (mul_nonneg
    (div_nonneg (Param.real_pos _).le (by norm_num)) (Finset.sum_nonneg fun _ _ => Side.cost_nonneg ..))
    (light (.alice, .ceil 0))
  have all := Finset.sum_le_sum (s := Finset.univ ×ˢ S.image κ) fun c _ => (each c).le
  rw [Finset.sum_fiberwise_of_maps_to fun σ hσ =>
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem κ hσ⟩,
    ← Finset.mul_sum, Finset.sum_product, Side.sum] at all
  nlinarith [Param.sum_one_div_real_le (S.image κ) (by norm_num) fun κ _ => κ.real_large]

variable [Fintype ι] [DecidableEq ι] [Fintype T] (Q : Tickets (fun σ => Record (κ σ)) T)

/-- **One pattern.** Even after dividing by the price, each of its sessions contributes a factor `2^(-5κ)`. -/
theorem norm_pattern {Γ : Pattern ι} (distinct : (Γ.map Prod.fst).Nodup) :
    NormLE (unif (Sessions κ)) 2 (fun D => D.rules.weight Γ * earns Q (fun σ => (D σ).newKey) Γ D.state)
      ((Γ.map fun p => (2 : ℝ) ^ (-5 * (κ p.1).real)).prod * √((unif (Sessions κ)).ex fun D => Q.count D.state)) := by
  let S := (Γ.map Prod.fst).toFinset
  let side (σ : ι) : Side := if (σ, .alice) ∈ Γ then .alice else .bob
  have sides : ∀ p ∈ Γ, side p.1 = p.2 := by
    rintro ⟨σ, _ | _⟩ h
    · exact ite_eq_left h
    · exact ite_eq_right fun h' : (σ, Side.alice) ∈ Γ => by simpa using List.inj_on_of_nodup_map distinct h h' rfl
  obtain ⟨chosen, heavy⟩ := exists_heavy_class S side κ
  have product (a : ℝ) : (Γ.map fun p => (2 : ℝ) ^ (a * (κ p.1).real)).prod = 2 ^ (a * ∑ σ ∈ S, (κ σ).real) := by
    rw [Finset.mul_sum, Real.rpow_sum_of_pos two_pos, List.prod_toFinset _ distinct, List.map_map]
    rfl
  have weight (D : Sessions κ) : D.rules.weight Γ = 2 ^ (1 * ∑ σ ∈ S, (κ σ).real) := by
    rw [← product]
    simp [Rules.weight, Sessions.rules, Param.real]
  have N0 : 0 ≤ (unif (Sessions κ)).ex fun D => Q.count D.state := Law.ex_nonneg _ _ fun _ => Q.count_nonneg _
  have small : NormLE (unif (Sessions κ)) 2 (fun D => earns Q (fun σ => (D σ).newKey) Γ D.state)
      (2 ^ (-6 * ∑ σ ∈ S, (κ σ).real) * √((unif (Sessions κ)).ex fun D => Q.count D.state)) := by
    refine .two (fun _ => earns_nonneg ..) (by positivity) <|
      (ex_earns_sq_le Q (fun _ => SessionData.newKey) (fun _ => SessionData.records) (Side.two_le_exponent ..)
        (fun σ => hasFactor_newKey chosen (side σ) (κ σ)) distinct sides).trans ?_
    rw [mul_pow, Real.sq_sqrt N0, sq, ← Real.rpow_add two_pos, ← Real.rpow_sum_of_pos two_pos]
    refine mul_le_mul_of_nonneg_right (two_rpow_le ?_) N0
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  simp only [weight]
  refine (small.const_mul (by positivity)).trans (le_of_eq ?_)
  rw [product, ← mul_assoc, ← Real.rpow_add two_pos]
  congr 2; ring

/-- **The inverter answers honest queries.** An honest query asks for a preimage of a string that has one, so the oracle
is weighted by the number of preimages. Under this weighting the hat is rarely more than three quarters blank. -/
theorem hat_rarely_large {ε : ℝ} (few : ∑ σ, (1 / 2 ^ (4 * (κ σ).val) : ℝ) ≤ ε) (small : ε ≤ 1 / 4) :
    (unif (Sessions κ)).ex (fun D => if 4 * Q.count D.state < hat Q D then Q.count D.state else 0) ≤
      ε * (unif (Sessions κ)).ex fun D => Q.count D.state := by
  have N0 : 0 ≤ (unif (Sessions κ)).ex fun D => Q.count D.state := Law.ex_nonneg _ _ fun _ => Q.count_nonneg _
  have ε0 : 0 ≤ ε := (Finset.sum_nonneg fun _ _ => by positivity).trans few
  have sessions : ∑ p : ι × Side, (2 : ℝ) ^ (-5 * (κ p.1).real) ≤ ε := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun σ _ => ?_).trans few
    rw [Side.sum, ← mul_two, ← Real.rpow_add_one two_ne_zero, one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    refine two_rpow_le ?_
    push_cast
    rw [← Param.real]
    linarith [(κ σ).real_large]
  -- All that actions can add to the value, beyond the square root of the real count.
  let extra (D : Sessions κ) : ℝ :=
    ∑ Γ ∈ (patterns ι).erase [], D.rules.weight Γ * earns Q (fun σ => (D σ).newKey) Γ D.state
  have norm : NormLE (unif (Sessions κ)) 2 extra (2 * ε * √((unif (Sessions κ)).ex fun D => Q.count D.state)) := by
    refine (NormLE.sum one_le_two fun Γ h => norm_pattern Q (mem_patterns.1 (Finset.mem_of_mem_erase h))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_patterns_le (fun _ => by positivity) sessions (by linarith))
      (Real.sqrt_nonneg _)
  have value (D : Sessions κ) : D.rules.value Q D.state ≤ √(Q.count D.state) + extra D := by
    refine (Rules.value_le_sum_patterns Q (fun σ => (D σ).newKey) D.rules (fun _ _ _ => subset_rfl) _).trans_eq ?_
    rw [← Finset.add_sum_erase _ _ nil_mem_patterns]
    exact congrArg (· + extra D) (one_mul _)
  calc _ ≤ (unif (Sessions κ)).ex fun D => extra D ^ 2 := Law.ex_mono _ fun D => by
        split_ifs with large
        · have := large.trans_le (pow_le_pow_left₀ (Rules.value_nonneg ..) (value D) 2)
          nlinarith [Real.sq_sqrt (Q.count_nonneg D.state), sq_nonneg (√(Q.count D.state) - extra D)]
        · exact sq_nonneg _
    _ ≤ _ := (norm.sq le_rfl).ex_le
    _ ≤ _ := by
      rw [mul_pow, Real.sq_sqrt N0]
      exact mul_le_mul_of_nonneg_right (by nlinarith) N0

end OneWayHelp
