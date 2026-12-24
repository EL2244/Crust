import ConstantDepthEncryption.NoErrors.Marks
import ConstantDepthEncryption.Scheme.Sharing

/-!
# The sharings of one guess, in all executions (Construction 8.1)

Bob encrypts `m` times, so at every guess he needs `m` sharings of 0 and `m` sharings of 1. For Alice never to err, two things
must hold for all values of his coins: a sharing of 1 contains a 1, and few of the sharings of 0 do. He gets the first by
mending a sharing of 1 that comes out all zeros. He gets the second by first marking a capped number of executions, and letting
only those misfire. Neither measure changes the distribution by much, and all of it is sampled in depth 7.

To mend a sharing of 1 we set all its bits, where the paper sets the first.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset Real

/-- Shares of `σ`, given that their bias is not zero. -/
def tentativeShares (δ : ℕ) (α : ℝ) (ι : Type) [Finite ι] (m : ℕ) (σ : Bool) : Law (ι → Bool) :=
  (rounded m ((bias δ α σ).cond (· ≠ 0))).bind fun θ => (rounded m (coin (θ / δ ^ 2))).iid ι

open Classical in
/-- Shares of 0 are erased unless the execution is marked. Shares of 1 that are all zeros become all ones. -/
def mendShares {ι : Type} (marked : Bool) : (σ : Bool) → (shares : ι → Bool) → ι → Bool
  | false, shares, x => marked && shares x
  | true, shares, x => shares x ∨ ∀ y, ¬shares y

/-- For each of `m` executions, a sharing of 0 and a sharing of 1. -/
def dealer (δ : ℕ) (α : ℝ) (ι : Type) [Finite ι] (m : ℕ) : Law (Fin m → Bool → ι → Bool) := do
  let marked ← marks m (mean := m * log (1 / (bias δ α false).mass 0)) (cap := ⌈128 * m * α⌉₊)
  let shares ← (Law.pi (tentativeShares δ α ι m)).iid (Fin m)
  return fun ρ σ => mendShares (marked ρ) σ (shares ρ σ)

/-- The numbers suit `m` executions and a statistical error of about `exp (-β)`. -/
structure DealerFits (δ : ℕ) (α : ℝ) (Q m : ℕ) (β : ℝ) : Prop where
  β_large : 1 ≤ β
  δ_pos : 0 < δ
  δ_le : δ + 2 ≤ m
  Q_le : Q ≤ m
  α_small : α ≤ 1 / 256
  /-- The cap is seldom reached. -/
  many_executions : β ≤ m * α
  /-- A sharing of 1 is seldom all zeros. -/
  many_points : β * δ ^ 2 ≤ Q * α

variable {δ m : ℕ} {α β : ℝ} {ι : Type} [Finite ι] {X : Fin m → Bool → ι → Bool}

theorem DealerFits.α_mem {Q : ℕ} (fits : DealerFits δ α Q m β) : α ∈ Set.Ioc 0 (1 / 2) :=
  ⟨not_le.1 fun nonpos => by linarith [fits.β_large, fits.many_executions, mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg nonpos],
    by linarith [fits.α_small]⟩

private theorem DealerFits.three_le {Q : ℕ} (fits : DealerFits δ α Q m β) : 3 ≤ m :=
  (Nat.add_le_add_right fits.δ_pos 2).trans fits.δ_le

private theorem DealerFits.cap_lt {Q : ℕ} (fits : DealerFits δ α Q m β) : ⌈128 * m * α⌉₊ < m := by
  have three : (3 : ℝ) ≤ m := by exact_mod_cast fits.three_le
  have rounding := Nat.ceil_lt_add_one (a := 128 * m * α) (by linarith [fits.β_large, fits.many_executions])
  exact_mod_cast rounding.trans_le (by linarith [mul_le_mul_of_nonneg_left fits.α_small m.cast_nonneg] : _ ≤ (m : ℝ))

private theorem DealerFits.few_biases {Q : ℕ} (fits : DealerFits δ α Q m β) (σ : Bool) :
    #((bias δ α σ).cond (· ≠ 0)).support ≤ m :=
  (card_le_card (Law.support_cond_subset _ _)).trans ((card_support_bias fits.α_mem σ).trans fits.δ_le)

private theorem DealerFits.two_sides {Q : ℕ} (fits : DealerFits δ α Q m β) (p : ℝ) : #(coin p).support ≤ m :=
  (card_le_univ _).trans (by have := fits.three_le; simp; omega)

/-! ## What holds for all values of the coins (Lemma 8.2 (ii)) -/

private theorem exists_of_mem_dealer (fits : DealerFits δ α (Nat.card ι) m β) (mem : X ∈ (dealer δ α ι m).support) :
    ∃ (marked : Fin m → Bool) (shares : Fin m → Bool → ι → Bool),
      #{ρ | marked ρ} ≤ ⌈128 * m * α⌉₊ ∧ X = fun ρ σ => mendShares (marked ρ) σ (shares ρ σ) := by
  have : NeZero m := ⟨by have := fits.three_le; omega⟩
  obtain ⟨marked, drawn, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨shares, -, eq⟩ := Law.mem_support_map.1 mem
  exact ⟨marked, shares, card_marks_le drawn, eq.symm⟩

/-- A sharing of 1 always contains a 1. -/
theorem dealer_one (fits : DealerFits δ α (Nat.card ι) m β) (mem : X ∈ (dealer δ α ι m).support) (ρ : Fin m) :
    ∃ x, X ρ true x := by
  obtain ⟨x₀⟩ : Nonempty ι := not_isEmpty_iff.1 fun _ =>
    fits.many_points.not_gt (by simpa using mul_pos (one_pos.trans_le fits.β_large) (pow_pos (Nat.cast_pos.2 fits.δ_pos) 2))
  obtain ⟨marked, shares, -, rfl⟩ := exists_of_mem_dealer fits mem
  simp only [mendShares, decide_eq_true_eq]
  by_cases some : ∃ x, shares ρ true x
  exacts [some.imp fun _ => .inl, ⟨x₀, .inr (not_exists.1 some)⟩]

/-- The sharings of 0 never misfire in more executions than the cap allows. -/
theorem dealer_misfires (fits : DealerFits δ α (Nat.card ι) m β) (mem : X ∈ (dealer δ α ι m).support) :
    ∃ marked : Finset (Fin m), #marked ≤ ⌈128 * m * α⌉₊ ∧ ∀ ρ ∉ marked, ∀ x, X ρ false x = false := by
  obtain ⟨marked, shares, capped, rfl⟩ := exists_of_mem_dealer fits mem
  refine ⟨univ.filter (marked ·), capped, fun ρ unmarked x => ?_⟩
  simp [mendShares, show marked ρ = false by simpa using unmarked]

/-! ## The distribution (Lemma 8.3) -/

/-- The exact law of the shares of `σ`, given whether the bias for 0 is nonzero. -/
private def givenMark (δ : ℕ) (α : ℝ) (ι : Type) [Finite ι] (marked : Bool) : (σ : Bool) → Law (ι → Bool)
  | false => (((bias δ α false).cond (· ≠ 0)).bind fun θ => (coin (θ / δ ^ 2)).iid ι).map (mendShares marked false)
  | true => orSharing δ α ι true

/-- An execution of the basic scheme may begin by tossing a coin for its mark. -/
private theorem bind_givenMark :
    ((coin (1 - (bias δ α false).mass 0)).bind fun marked => Law.pi (givenMark δ α ι marked)) = Law.pi (orSharing δ α ι) := by
  have zero : (coin (1 - (bias δ α false).mass 0)).bind (givenMark δ α ι · false) = orSharing δ α ι false := by
    refine Law.ext' fun φ => ?_
    let given (θ : ℝ) : ℝ := ((coin (θ / δ ^ 2)).iid ι).ex φ
    rw [Law.mass_def, ← Law.pr_not]
    calc _ = (bias δ α false).pr (· ≠ 0) * ((bias δ α false).cond (· ≠ 0)).ex given +
            (1 - (bias δ α false).pr (· ≠ 0)) * φ fun _ => false := by
          rw [Law.ex_bind, ex_coin (Law.pr_nonneg _ _) (Law.pr_le_one _ _)]
          exact congrArg (_ + _ * ·) (Law.ex_const (Law.bind _ _) (φ fun _ => false))
      _ = (bias δ α false).ex fun θ => (if θ ≠ 0 then given θ else 0) + if θ ≠ 0 then 0 else φ fun _ => false := by
          rw [Law.ex_add, Law.pr_mul_ex_cond, Law.ex_ite, mul_zero, zero_add]
      _ = (bias δ α false).ex given := Law.ex_congr _ fun θ => by by_cases h : θ = 0 <;> simp [h, given, Law.iid]
  refine Law.ext_mass fun shares => ?_
  simp only [Law.mass_bind, Law.mass_pi, Fintype.prod_bool, ← zero]
  exact Law.ex_const_mul _ ((orSharing δ α ι true).mass _) _

/-- Given the mark, one sharing is off by at most `m + 1` roundings and the chance that it had to be mended. -/
private theorem shares_close (fits : DealerFits δ α (Nat.card ι) m β) (marked σ : Bool) :
    Close ((m + 1) * (m / 2 ^ m) + exp (-β)) ((tentativeShares δ α ι m σ).map (mendShares marked σ))
      (givenMark δ α ι marked σ) := by
  have := Fintype.ofFinite ι
  have roundings : Close ((m + 1) * (m / 2 ^ m)) (tentativeShares δ α ι m σ)
      (((bias δ α σ).cond (· ≠ 0)).bind fun θ => (coin (θ / δ ^ 2)).iid ι) := by
    refine ((rounded_close (fits.few_biases σ)).bind_bind fun θ => (rounded_close (fits.two_sides _)).iid ι).mono ?_
    rw [add_one_mul, add_comm, ← Nat.card_eq_fintype_card]
    gcongr
    exact fits.Q_le
  refine (roundings.map _).trans ?_
  cases σ
  · exact .of_eq rfl (exp_pos _).le
  rw [Law.cond_eq_self fun θ mem (zero : θ = 0) => Law.mem_support.1 mem (by rw [zero, mass_bias_true fits.α_mem])]
  refine (close_map_map (orSharing δ α ι true) (mendShares marked true) id).mono ?_
  have := fits.δ_pos
  calc _ ≤ (orSharing δ α ι true).mass fun _ => false := Law.pr_mono _ fun shares mended => by
        by_contra nonzero
        have : ¬∀ y, ¬shares y := fun zeros => nonzero (funext (by simpa using zeros))
        exact mended (funext fun x => by simp only [mendShares, this]; simp)
    _ ≤ exp (-(Nat.card ι * (α / δ ^ 2))) := mass_orSharing_true_le fits.δ_pos fits.α_mem
    _ ≤ exp (-β) := by
        rw [exp_le_exp, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        exact fits.many_points

private theorem exp_half_le (k : ℕ) : exp (k / 2) ≤ 2 ^ k := by
  have half : exp (1 / 2) ≤ 2 := (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])
  rw [← mul_one_div, exp_nat_mul]
  gcongr

/-- The mean length of the list is at most `14 m α`, which is far below the cap. -/
private theorem DealerFits.marks_close {Q : ℕ} (fits : DealerFits δ α Q m β) :
    Close ((m + 1) * (m / 2 ^ m) + exp (-β)) (marks m (m * log (1 / (bias δ α false).mass 0)) ⌈128 * m * α⌉₊)
      ((coin (1 - (bias δ α false).mass 0)).iid (Fin m)) := by
  have likely := le_mass_bias_false (δ := δ) fits.α_mem
  have le_one := (bias δ α false).mass_le_one 0
  generalize (bias δ α false).mass 0 = q at likely le_one
  have half : 1 / 2 ≤ q := by linarith [fits.α_small]
  have pos : 0 < q := by linarith
  have three := fits.three_le
  have rate : log (1 / q) ≤ 14 * α := (log_le_sub_one_of_pos (by positivity)).trans <| by
    rw [sub_le_iff_le_add, div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left half fits.α_mem.1.le]
  have close := ConstantDepthEncryption.marks_close
    (mul_nonneg m.cast_nonneg (log_nonneg ((one_le_div pos).2 le_one))) fits.cap_lt
  rw [show -(m * log (1 / q)) / m = log q by rw [one_div, log_inv]; field_simp, exp_log pos] at close
  refine close.mono (add_le_add (by gcongr; linarith) ?_)
  calc _ ≤ exp (m * (14 * α)) / exp (⌈128 * m * α⌉₊ / 2) := by gcongr; exact exp_half_le _
    _ ≤ exp (-β) := by
        rw [← exp_sub, exp_le_exp]
        linarith [Nat.le_ceil (128 * m * α), fits.many_executions, fits.β_large]

/-- The executions are nearly independent. -/
theorem dealer_close (fits : DealerFits δ α (Nat.card ι) m β) :
    Close (m ^ 5 * exp (-β)) (dealer δ α ι m) ((Law.pi (orSharing δ α ι)).iid (Fin m)) := by
  have close := fits.marks_close.bind_bind fun marked => Close.pi fun ρ => Close.pi (shares_close fits (marked ρ))
  rw [← Law.pi_bind _ fun _ marked => Law.pi (givenMark δ α ι marked)] at close
  simp only [bind_givenMark, Law.pi_map] at close
  refine close.mono ?_
  have rounding : (m / 2 ^ m : ℝ) ≤ m * exp (-β) := by
    rw [exp_neg, ← div_eq_mul_inv]
    gcongr
    refine (exp_le_exp.2 ?_).trans (exp_half_le m)
    linarith [fits.many_executions, mul_le_mul_of_nonneg_left fits.α_mem.2 m.cast_nonneg]
  have polynomial : (2 * m + 1) * ((m + 1) * m + 1) ≤ m ^ 5 := by
    have three := fits.three_le
    calc _ ≤ (3 * m) * (3 * (m * m)) := Nat.mul_le_mul (by omega) (by nlinarith only [three])
      _ ≤ (m * m) * (m * (m * m)) := by gcongr
      _ = m ^ 5 := by ring
  calc _ = (2 * m + 1) * ((m + 1) * (m / 2 ^ m) + exp (-β)) := by simp; ring
    _ ≤ (2 * m + 1) * ((m + 1) * (m * exp (-β)) + exp (-β)) := by gcongr
    _ = (2 * m + 1) * ((m + 1) * m + 1) * exp (-β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial) (exp_pos _).le

/-! ## The circuit (Lemma 8.2 (iii)) -/

/-- The marks take depth 6 and the tentative shares depth 5. Erasing takes one more layer, and mending a sharing of 1 two. -/
theorem dealer_shallow (fits : DealerFits δ α (Nat.card ι) m β) : ShallowLaw (m ^ 3) 7 (dealer δ α ι m) := by
  classical
  have two : 2 ≤ m := by have := fits.three_le; omega
  have tentative (σ : Bool) : ShallowLaw (m ^ 3) 5 (tentativeShares δ α ι m σ) :=
    rounded_bind_shallow two (fits.few_biases σ) le_rfl fun _ _ =>
      ShallowRandom.pi fun _ => rounded_shallow two (fits.two_sides _) id
  obtain @⟨Ω, _, _, _, _, marked, depth_six, law_marked⟩ :=
    marks_shallow (mean := m * log (1 / (bias δ α false).mass 0)) two fits.cap_lt
  obtain @⟨Ω', _, _, _, _, shares, depth_five, law_shares⟩ := ShallowRandom.pi fun _ : Fin m => ShallowRandom.pi tentative
  refine ⟨fun (z : Unit × Ω × Ω') ρ σ => mendShares (marked ((), z.2.1) ρ) σ (shares ((), z.2.2) ρ σ), ?_, fun _ => ?_⟩
  · refine .pi fun ρ => .pi fun σ => .pi fun x => shallowMap_bool.2 ?_
    have mark := shallowMap_bool.1 ((depth_six.apply ρ).comp_wiring fun z : Unit × Ω × Ω' => ((), z.2.1))
    have share (y : ι) :=
      shallowMap_bool.1 ((((depth_five.apply ρ).apply σ).apply y).comp_wiring fun z : Unit × Ω × Ω' => ((), z.2.2))
    cases σ
    · exact (mark.and (share x).deeper).congr (by simp [mendShares])
    · have zeros := Shallow.all (fits.Q_le.trans (Nat.le_self_pow (by omega) m)) fun y => (share y).not
      exact ((share x).deeper.or zeros).congr (by simp [mendShares])
  · rw [dealer, law_marked (), Law.iid, law_shares (), law_prod]
    rfl

end ConstantDepthEncryption
