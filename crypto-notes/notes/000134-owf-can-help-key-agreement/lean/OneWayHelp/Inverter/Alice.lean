import OneWayHelp.Inverter.Glimpses
import OneWayHelp.Inverter.Hypercontractivity
import Shared.Probability.Triangular

/-!
# An added key for Alice

Section 4.4 of the paper. The added key is like the `2^(u - κ)` real ones, except that its codeword was chosen. With the
exponent 2, the best of the `2^u` codewords is worth all of them together, and the added key does about as well as the
real ones. With the exponent `2 + δ` it is worth less, by a factor of about `2^(δu/2)`. Since the query does not know
which blocks are safe, we can take `δ` to be about `1 / L`, and gain about `u / L = κ⁷` bits. The passwords give back
`δ n κ ≤ κ⁶` of them, and the glimpses fewer still.
-/

noncomputable section
namespace OneWayHelp.Alice
open SessionData

variable {κ : Param}

/-- The possible records that have the address `addr`, and the list `ℓ δ` if their masks are `δ`. -/
def withList (addr : AddressA κ) (ℓ : Masks κ → Listing κ) : Set (Record κ) :=
  {c | (∃ D : SessionData κ, c ∈ D.records) ∧ ∃ a y, c.1 = some (a, y) ∧ a.1 = addr ∧ y.2 = ℓ a.2.2}

/-- The chance that a new key with the blocks `X`, a random address and random passwords shows the record `c`. -/
def chance (c : Record κ) (X : Pair κ → Bool → Block κ) : ℝ :=
  (unif (AddressA κ)).ex fun addr => (unif (Index κ → Password κ)).pr fun p =>
    c ∈ withList addr fun _ j => (p j, X (pairing κ j).1 (pairing κ j).2)

/-- The blocks of a list, pair by pair. -/
def blocks (safe : Pair κ → Bool) (w z : Word κ) : Pair κ → Bool → Block κ := fun i => mixPair (safe i, w i) (z i)

/-- On average over the passwords, a record depends on the blocks alone, and not on which of them are safe. -/
theorem chance_blocks (c : Record κ) (safe : Pair κ → Bool) (w z : Word κ) :
    chance c (blocks safe w z) =
      (unif _).ex fun addr => (unif _).pr fun α => c ∈ withList addr (listOf safe α w z) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∀ a y, c.1 = some (a, y) → a.2.2 = δ :=
    ⟨(c.1.map fun p => p.1.2.2).getD 0, fun _ _ h => by simp [h]⟩
  refine Law.ex_congr _ fun addr => ?_
  rw [← pr_unif_comp (law_add_right fun j => if (pairing κ j).2 = safe (pairing κ j).1 then 0 else δ j)]
  refine Law.pr_congr _ fun α => and_congr .rfl <| exists₂_congr fun a y => and_congr_right fun h =>
    and_congr .rfl (Eq.congr_right (funext fun j => ?_))
  by_cases e : (pairing κ j).2 = safe (pairing κ j).1 <;> simp [listOf, blocks, mixPair, e, hδ a y h]

/-- The chance that a new key with a random codeword shows the record `c`. -/
def meanChance (c : Record κ) : ℝ :=
  (unif _).ex fun safe => (unif _).ex fun w => (unif _).ex fun z => chance c (blocks safe w z)

theorem chance_nonneg (c : Record κ) (X) : 0 ≤ chance c X := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..

theorem meanChance_nonneg (c : Record κ) : 0 ≤ meanChance c :=
  Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => chance_nonneg ..

/-- Such a key is like one of the real keys, up to the glimpses. -/
theorem meanChance_le (c : Record κ) : meanChance c ≤
    2 ^ (κ.real ^ 6 / 4 - (κ.real ^ 10 - κ.real)) * (unif (SessionData κ)).pr fun D => c ∈ D.records := by
  refine Law.ex_le_const _ fun safe => ?_
  simp only [chance_blocks]
  by_cases possible : (∃ D : SessionData κ, c ∈ D.records) ∧ ∃ a x, c.1 = some (a, x)
  · obtain ⟨⟨D, shown⟩, a, x, ha⟩ := possible
    have mem (addr ℓ) : c ∈ withList addr ℓ ↔ addr = a.1 ∧ ℓ a.2.2 = x.2 :=
      ⟨fun ⟨_, a', x', h, e₁, e₂⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans h)); exact ⟨e₁.symm, e₂.symm⟩,
        fun h => ⟨⟨D, shown⟩, a, x, ha, h.1.symm, h.2.symm⟩⟩
    simp only [mem, ← ex_ind, ind_and, Law.ex_const_mul, Law.ex_mul_const]
    simp only [ex_ind]
    rw [pr_listOf, pr_unif_eq, size_addressA, Real.rpow_sub two_pos (_ / 4), one_div_mul_eq_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mass_list_le shown ha) (by positivity)
  · have never (addr ℓ) : c ∉ withList addr ℓ := fun ⟨h, a, x, ha, _⟩ => possible ⟨h, a, x, ha⟩
    simp only [never, Law.pr_false, Law.ex_const]
    exact mul_nonneg (by positivity) (Law.pr_nonneg ..)

/-- The new key depends on the outcome only through its noise and its address. -/
theorem ex_outcome (D : SessionData κ) (act : Action κ) (φ : Set (Record κ) → ℝ) :
    ((unif (Outcome κ)).ex fun o => φ (D.newA act o)) = (unif _).ex fun z => (unif _).ex fun addr =>
      φ (withList addr (listOf D.frame.safe D.frame.passwords (D.frame.code act.1) z)) := by
  rw [Law.ex_comm, ex_unif_pair, ex_unif_pair]
  exact Law.ex_congr _ fun addr => Law.ex_congr _ fun z => Law.ex_const _ (φ (D.addedA addr (act.1, z)))

/-- It depends on the session only through the safe indices, one codeword and the passwords. -/
theorem ex_session (k : Label κ) (φ : (Pair κ → Bool) → Word κ → (Index κ → Password κ) → ℝ) :
    ((unif (SessionData κ)).ex fun D => φ D.frame.safe (D.frame.code k) D.frame.passwords) =
      (unif _).ex fun safe => (unif _).ex fun w => (unif _).ex fun α => φ safe w α := by
  rw [SessionData.ex_unif, Frame.ex_unif]
  simp only [Law.ex_const]
  exact Law.ex_congr _ fun safe => (Law.ex_comm ..).trans
    (ex_unif_comp (law_apply (K := fun _ => Word κ) k) fun w => (unif _).ex fun α => φ safe w α)

/-- The crude bound, for every exponent. -/
theorem loss {q : ℝ} (hq : 2 ≤ q) : HasFactor q (newA (κ := κ)) records (2 ^ (κ.real ^ 6 / 2)) := by
  refine .of_cover hq (fun (D : SessionData κ) (k : Label κ) o => D.newA (k, 0) o)
    (fun _ (act : Action κ) _ => ⟨act.1, subset_rfl⟩) fun c => ?_
  have one (k : Label κ) :
      ((unif (SessionData κ)).ex fun D => (unif (Outcome κ)).pr fun o => c ∈ D.newA (k, 0) o) = meanChance c := by
    simp only [← ex_ind, ex_outcome _ _ fun V => ind (c ∈ V), meanChance, chance_blocks]
    rw [ex_session k fun safe w α => (unif _).ex fun z => (unif _).ex fun addr =>
      ind (c ∈ withList addr (listOf safe α w z))]
    exact Law.ex_congr _ fun _ => Law.ex_congr _ fun _ =>
      (Law.ex_comm ..).trans (Law.ex_congr _ fun _ => Law.ex_comm ..)
  rw [Law.ex_sum, Finset.sum_congr rfl fun k _ => one k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, size_str_pow]
  refine (mul_le_mul_of_nonneg_left (meanChance_le c) (by positivity)).trans ?_
  rw [← mul_assoc, ← Real.rpow_add two_pos]
  exact mul_le_mul_of_nonneg_right (two_rpow_le (by linarith [κ.real_pow_lt 1 6, κ.real_pos])) (Law.pr_nonneg ..)

/-- The exponent exceeds 2 by `1 / 2L`. -/
def excess (κ : Param) : ℝ := 1 / (2 * κ.real ^ 3)

theorem excess_pos (κ : Param) : 0 < excess κ := by have := κ.real_pos; unfold excess; positivity

theorem pow_mul_excess (κ : Param) (i : ℕ) : κ.real ^ (i + 3) * excess κ = κ.real ^ i / 2 := by
  have := κ.real_pos; unfold excess; rw [pow_add]; field_simp

/-- What it costs to raise the exponent: a factor for the passwords, and a factor for each pair of blocks. -/
def raising (κ : Param) : ℝ := (Fintype.card (Masks κ) : ℝ) ^ excess κ * ((3 : ℝ) ^ excess κ) ^ (κ.val ^ 8 / 2)

/-- **One codeword.** What a fixed action earns varies so little with the session that its norm with the larger exponent
is hardly more than the square root of the expected count. -/
theorem norm_action {T : Type} [Fintype T] {v : T → ℝ} (hv : ∀ t, 0 ≤ v t) (c : T → Record κ) (act : Action κ) :
    NormLE (unif (SessionData κ)) (2 + excess κ)
      (fun D => (unif (Outcome κ)).ex fun o => √(∑ t, v t * ind (c t ∈ D.newA act o)))
      (raising κ * √(∑ t, v t * meanChance (c t))) := by
  have δ0 := (excess_pos κ).le
  let count (V : Set (Record κ)) : ℝ := ∑ t, v t * ind (c t ∈ V)
  let ψ (X : Pair κ → Bool → Block κ) : ℝ := √(∑ t, v t * chance (c t) X)
  have ψ_sq (X) : ψ X ^ 2 = _ := Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_nonneg (hv t) (chance_nonneg ..))
  -- First the passwords. They may depend on the safe indices, so we pay for them in full.
  have passwords (safe w) :=
    (NormLE.ex (unif (Word κ)) fun z => NormLE.two (μ := unif (Masks κ)) (c := ψ (blocks safe w z))
      (f := fun α => (unif (AddressA κ)).ex fun addr => √(count (withList addr (listOf safe α w z))))
      (fun _ => Law.ex_nonneg _ _ fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _) <| by
        have sq (V) : √(count V) ^ 2 = ∑ t, v t * ind (c t ∈ V) :=
          Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_nonneg (hv t) (ind_nonneg _))
        refine (Law.ex_mono _ fun _ => Law.ex_sq_le ..).trans_eq ?_
        rw [Law.ex_comm, ψ_sq]
        simp only [sq, Law.ex_sum, Law.ex_const_mul, ex_ind, chance_blocks]).raise δ0
  -- Then the blocks, by hypercontractivity.
  have short : (Fintype.card (Block κ) : ℝ) ^ excess κ ≤ 13 / 9 := by
    rw [size_str_pow, ← Real.rpow_mul zero_le_two, pow_mul_excess κ 0, pow_zero, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have split (φ : (Pair κ → Bool × Block κ) → ℝ) : ((unif (Bool × Block κ)).iid (Pair κ)).ex φ =
      (unif (Pair κ → Bool)).ex fun safe => (unif (Word κ)).ex fun w => φ fun i => (safe i, w i) := by
    rw [← unif_fun, ← ex_unif_comp (law_pi_pair_unif (X := fun _ p => p) fun _ => law_id), ex_unif_pair]
  have flat := ((flattens_pair δ0 short).iid (by linarith) (by positivity)
    (κ.val ^ 8 / 2) ψ √(∑ t, v t * meanChance (c t))
    (fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _) <| le_of_eq <| by
      rw [split, Real.sq_sqrt (Finset.sum_nonneg fun t _ => mul_nonneg (hv t) (meanChance_nonneg _))]
      simp only [ψ_sq, Law.ex_sum, Law.ex_const_mul, ← unif_fun]
      rfl).const_mul (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card (Masks κ))) (excess κ))
  rw [raising, mul_assoc]
  refine ⟨flat.one_le, fun _ => Law.ex_nonneg _ _ fun _ => Real.sqrt_nonneg _, flat.bound_nonneg, le_trans ?_ flat.le⟩
  simp only [ex_outcome _ act fun V => √(∑ t, v t * ind (c t ∈ V))]
  rw [split, ← unif_fun]
  exact (ex_session act.1 fun safe w α => ((unif _).ex fun z => (unif _).ex fun addr =>
    √(count (withList addr (listOf safe α w z)))) ^ (2 + excess κ)).trans_le
      (Law.ex_mono _ fun safe => Law.ex_mono _ fun w => (passwords safe w).le)

/-- The balance: the choice of the action, the larger exponent, the glimpses and the random address. -/
theorem balance (κ : Param) : ((Fintype.card (Action κ) : ℝ) ^ (2 + excess κ)⁻¹ * raising κ) ^ 2 *
    2 ^ (κ.real ^ 6 / 4 - (κ.real ^ 10 - κ.real)) ≤ 2 ^ (-(κ.real ^ 7 / 8)) := by
  have δ0 := excess_pos κ
  have δ1 : excess κ ≤ 1 := by nlinarith [pow_mul_excess κ 0, κ.real_pow_lt 0 3]
  have choice : (Fintype.card (Action κ) : ℝ) ^ (2 + excess κ)⁻¹ ≤
      2 ^ ((κ.real ^ 10 + κ.real ^ 5) * (1 / 2 - excess κ / 6)) := by
    rw [size_action, ← Real.rpow_mul zero_le_two]
    refine two_rpow_le (mul_le_mul_of_nonneg_left ?_ (by have := κ.real_pos; positivity))
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have raise : raising κ ≤ 2 ^ (κ.real ^ 9 * excess κ) * 2 ^ (2 * excess κ * (κ.real ^ 8 / 2)) := by
    rw [raising, size_masks, ← Real.rpow_mul zero_le_two, ← size_pair, Real.rpow_mul zero_le_two (2 * _),
      Real.rpow_natCast, Real.rpow_mul zero_le_two 2, Real.rpow_two]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) (by norm_num) δ0.le) _) (by positivity)
  have r0 : 0 ≤ raising κ := by unfold raising; positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (mul_le_mul choice raise r0 (by positivity)) 2)
    (by positivity)).trans ?_
  rw [sq (_ * _)]
  simp only [← Real.rpow_add (two_pos (α := ℝ))]
  refine two_rpow_le ?_
  linarith [pow_mul_excess κ 7, pow_mul_excess κ 6, pow_mul_excess κ 5, pow_mul_excess κ 2, κ.real_pow_lt 1 7,
    κ.real_pow_lt 5 7, κ.real_pow_lt 6 7, sq_nonneg κ.real, κ.real_pos]

/-- **With the exponent `2 + 1 / 2L`, an added key for Alice does far worse than the real ones.** -/
theorem gain : HasFactor (2 + excess κ) (newA (κ := κ)) records (2 ^ (-(κ.real ^ 7 / 8))) := by
  let K : ℝ := (Fintype.card (Action κ) : ℝ) ^ (2 + excess κ)⁻¹ * raising κ
  have K0 : 0 ≤ K := by simp only [K, raising]; positivity
  refine NoBetterThan.hasFactor (m := fun c => K ^ 2 * meanChance c) (fun Ω T _ ν H v c hv _ norm => ?_)
    (fun c => mul_nonneg (sq_nonneg K) (meanChance_nonneg c)) fun c => ?_
  · refine (NormLE.iSup (f := fun (act : Action κ) (x : SessionData κ × Ω) => (unif _).ex fun o =>
      H x.2 (x.1.newA act o))
      fun act => .prod (fun D => .ex _ fun o => norm (D.newA act o)) (norm_action hv c act)).trans (le_of_eq ?_)
    simp only [mul_left_comm (v _), ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq K0, mul_assoc]
  · refine (mul_le_mul_of_nonneg_left (meanChance_le c) (sq_nonneg K)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (balance κ) (Law.pr_nonneg ..)

end OneWayHelp.Alice
