import WeightedVote.Vote.OneVoter
import WeightedVote.Vote.Rounding
import WeightedVote.Vote.Addition
import Shared.Cryptography.Noise.Circuits

/-!
# Turning the voters into coins

This is the proof of Theorem 3.3, as Figure 1 shows it. An imaginary level of coins is added at the bottom
(`first_hybrid`). The voters turn into coins one at a time, each hidden by the level below it (`hybrid_step`). In the end
everyone tosses coins, and so does the result (`last_hybrid`).
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography

variable {N q R T L s : ℕ} {η ε : ℝ}

namespace Coins

/-! ## The election with an extra level -/

/-- The votes of the levels `0, …, R`, numbered as in the paper. Level 0 is the imaginary one. -/
abbrev Ballots (R T : ℕ) : Type := Fin (R + 1) → Str T

/-- The total with the imaginary level included. -/
def grandTotal (v : Ballots R T) : ℤ := ∑ r, 2 ^ r.val * tally (v r)

theorem grandTotal_eq (v : Ballots R T) : grandTotal v = tally (v 0) + total fun r => v r.succ := by
  simp [grandTotal, total, Fin.sum_univ_succ]

/-- The bit that says whether a total is positive. -/
def result (z : ℤ) : F2 := if 0 < z then 1 else 0

/-- The voters in `U` vote according to their parities of `x`. All others, and the imaginary level, toss coins. -/
def ballots (U : Finset (Fin R × Fin T)) (σ : Fin R → Fin T → Str N) (coins : Ballots R T) (x : Str N) : Ballots R T :=
  Fin.cons (coins 0) fun r t => if (r, t) ∈ U then x ⬝ᵥ σ r t else coins r.succ t

/-- The randomness of a hybrid, apart from the inputs: one key, and fresh coins for each of `q` inputs. -/
abbrev Chance (N q R T : ℕ) : Type := (Fin R → Fin T → Str N) × (Fin q → Ballots R T)

instance : Finite (Chance N q R T) := inferInstance

/-- `q` random inputs with their outputs, when only the voters in `U` have not yet become coins. -/
def hybrid (N q : ℕ) (U : Finset (Fin R × Fin T)) : Law (Fin q → Str N × F2) :=
  (unif (Chance N q R T)).bind fun ω => law fun (x : Fin q → Str N) i =>
    (x i, result (grandTotal (ballots U ω.1 (ω.2 i) (x i))))

/-! ## The first hybrid -/

/-- **Coins for free.** The imaginary level changes an output only if the election is close. -/
theorem first_hybrid (hR : 0 < R) (hT : 0 < T) :
    Close (q * ((2 * T + 1) / 2 ^ R)) ((law (vote N R T)).bind (examples q))
      (hybrid N q (.univ : Finset (Fin R × Fin T))) := by
  let ρ := (unif (Chance N q R T)).prod (unif (Fin q → Str N))
  have real : (law (vote N R T)).bind (examples q) = ρ.map fun p i => (p.2 i, vote N R T p.1.1 (p.2 i)) := by
    rw [← law_fst (Ξ := Fin q → Ballots R T) (vote N R T)]
    rfl
  have rounded (σ coins) (x : Str N) (clear : ¬|total fun r t => x ⬝ᵥ σ r t| ≤ T) :
      vote N R T σ x = result (grandTotal (ballots .univ σ coins x)) := by
    have light := abs_tally_le (coins 0)
    simp only [vote, winner, result, grandTotal_eq, ballots, Fin.cons_zero, Fin.cons_succ, Finset.mem_univ, ite_true]
    rw [abs_le] at light clear
    exact if_congr (by omega) rfl rfl
  rw [real]
  refine (close_map_map ρ _ fun p i => (p.2 i, result (grandTotal (ballots .univ p.1.1 (p.1.2 i) (p.2 i))))).mono ?_
  calc _ ≤ ρ.pr fun p => ∃ i, |total fun r t => p.2 i ⬝ᵥ p.1.1 r t| ≤ T :=
        ρ.pr_mono fun p differ => by_contra fun clear => differ (funext fun i => by
          rw [rounded _ (p.1.2 i) _ (not_exists.1 clear i)])
    _ ≤ Fintype.card (Fin q) * ((2 * T + 1) / 2 ^ R) := ρ.pr_exists_le_card_mul_const fun i => by
        rw [Law.pr_prod']
        exact Law.ex_le_const _ fun x => (pr_unif_fst _).trans_le (pr_close_election_le hR hT (x i))
    _ = _ := by rw [Fintype.card_fin]

/-! ## One step -/

section Step
variable (a : Fin R × Fin T)

/-- The votes `v`, with `b` as the vote of the voter `a`, and `below` as the votes of the level below it. This is the
outlined part of Figure 1. -/
def overrule (v : Ballots R T) (below : Str T) (b : F2) : Ballots R T :=
  fun r t => if r = a.1.castSucc then below t else if (r, t) = (a.1.succ, a.2) then b else v r t

/-- The weights of the votes outside that part. -/
def otherWeight (p : Fin (R + 1) × Fin T) : ℤ := if p.1 = a.1.castSucc ∨ p = (a.1.succ, a.2) then 0 else 2 ^ p.1.val

/-- The result of the election, if that part contributes `z` times the weight of its coins. -/
def complete (v : Ballots R T) (z : ℤ) : F2 := result (2 ^ a.1.val * z + ∑ p, otherWeight a p * sign (v p.1 p.2))

/-- Since the weights double, every voter stands to the level below it as a voter of weight 2 to coins of weight 1. -/
theorem result_overrule (v : Ballots R T) (below : Str T) (b : F2) :
    result (grandTotal (overrule a v below b)) = complete a v (tally below + 2 * sign b) := by
  have term (r t) : 2 ^ r.val * sign (overrule a v below b r t) =
      (if r = a.1.castSucc then 2 ^ a.1.val * sign (below t) else 0)
      + (if r = a.1.succ then if t = a.2 then 2 ^ a.1.val * (2 * sign b) else 0 else 0)
      + otherWeight a (r, t) * sign (v r t) := by
    have : a.1.succ ≠ a.1.castSucc := Fin.castSucc_lt_succ.ne'
    by_cases low : r = a.1.castSucc
    · simp [overrule, otherWeight, low, this.symm]
    · by_cases own : r = a.1.succ <;> by_cases seat : t = a.2 <;> simp [overrule, otherWeight, pow_succ, mul_assoc, *]
  simp [complete, grandTotal, tally, Finset.mul_sum, term, Finset.sum_add_distrib, Fintype.sum_prod_type, mul_add]

/-- With the other secrets and coins wired in, the election is completed by `O(R T (N + R))` gates. -/
theorem hasCirc_complete (deep : T ≤ 2 ^ R) (U σ coins) (z : F2 → ℤ) (small : ∀ y, |z y| ≤ T) :
    HasCirc (fun p : Str N × F2 => complete a (ballots U σ coins p.1) (z p.2)) (168 * R * T * (N + R)) := by
  have hR : 0 < R := a.1.pos
  have hT : 0 < T := a.2.pos
  have bits (o : Option (Fin (R + 1) × Fin T)) :
      HasCirc (fun p : Str N × F2 => o.elim p.2 fun i => ballots U σ coins p.1 i.1 i.2) (2 * N) := by
    rcases o with _ | ⟨r, t⟩
    · exact IsProj.id.snd.hasCirc
    induction r using Fin.cases with
    | zero => exact (IsProj.const (coins 0 t)).hasCirc
    | succ r =>
      by_cases h : (r, t) ∈ U <;> simp only [Option.elim, ballots, Fin.cons_succ, h, ite_true, ite_false]
      · exact (ringCirc_F2.dotProduct (s := 0) (t := 0) IsProj.id.fst.hasCirc (IsProj.const _).hasCirc).mono (by simp)
      · exact (IsProj.const _).hasCirc
  have card : Fintype.card (Option (Fin (R + 1) × Fin T)) = (R + 1) * T + 1 := by simp
  have room : 2 * (2 ^ R * T) ≤ 2 ^ (2 * R + 1) := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ deep)).trans_eq (by ring)
  have weights {r : ℕ} (hr : r ≤ R) {y : ℤ} (hy : |y| ≤ T) : |2 ^ r * y| ≤ 2 ^ (2 * R + 1) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (2 : ℤ) ^ R * T := by gcongr; norm_num
      _ ≤ _ := by exact_mod_cast (by omega : 2 ^ R * T ≤ 2 ^ (2 * R + 1))
  refine ((hasCirc_sum_pos bits (fun o y => o.elim (2 ^ a.1.val * z y) fun p => otherWeight a p * sign y)
    (k := 2 * R + 1) ?few ?small).congr fun p => ?value).mono ?size
  case few =>
    have : (R + 1) * T ≤ 2 ^ R * T := Nat.mul_le_mul_right T R.lt_two_pow_self
    have : 2 * 1 ≤ (R + 1) * T := Nat.mul_le_mul (by omega) hT
    omega
  case small =>
    rintro (_ | p) y
    · exact weights a.1.2.le (small y)
    · simp only [Option.elim, otherWeight]
      split_ifs
      · simp
      · exact weights p.1.is_le ((abs_sign y).trans_le (by omega))
  case value => simp only [complete, result, Fintype.sum_option, Option.elim]
  case size =>
    have : T ≤ R * T := Nat.le_mul_of_pos_left T hR
    calc _ ≤ 4 * (R * T) * (42 * (N + R)) := Nat.mul_le_mul (by rw [card, add_one_mul]; omega) (by omega)
      _ = _ := by ring

/-- Drawing afresh the secret of the voter `a`, its coins, and the coins of the level below it. -/
def redraw (ω : Chance N q R T) (new : Str N × Str q × (Fin q → Str T)) : Chance N q R T :=
  (fun r t => if (r, t) = a then new.1 else ω.1 r t, fun i => overrule a (ω.2 i) (new.2.2 i) (new.2.1 i))

theorem isPart_redraw : IsPart (fun ω : Chance N q R T => (ω.1 a.1 a.2, (ω.2 · a.1.succ a.2), (ω.2 · a.1.castSucc)))
    (redraw a) where
  get_set ω new := by simp [redraw, overrule, Fin.castSucc_lt_succ.ne', Prod.ext_iff, funext_iff]
  set_get ω := by ext <;> simp only [redraw, overrule] <;> grind
  set_set ω new newer := by ext <;> simp only [redraw, overrule] <;> grind

/-- Suppose that the level below `a` consists of coins. Then a hybrid is an election in which `a` votes among coins, and the
rest of it does not depend on whether `a` is a parity or a coin. -/
theorem hybrid_eq {U : Finset (Fin R × Fin T)} (lowest : ∀ j ∈ U, a.1 ≤ j.1) :
    hybrid N q U = (unif (Chance N q R T)).bind fun ω => (unif (Str N)).bind fun σ => (unif (Str q)).bind fun coin =>
      amongCoins T (fun i x => complete a (ballots (U.erase a) ω.1 (ω.2 i) x))
        fun i x => if a ∈ U then x ⬝ᵥ σ else coin i := by
  have same (ω : Chance N q R T) (new i x) : ballots U (redraw a ω new).1 ((redraw a ω new).2 i) x =
      overrule a (ballots (U.erase a) ω.1 (ω.2 i) x) (new.2.2 i) (if a ∈ U then x ⬝ᵥ new.1 else new.2.1 i) := by
    funext r t
    induction r using Fin.cases with
    | zero => simp [ballots, redraw, overrule, (Fin.succ_ne_zero a.1).symm]
    | succ r =>
      have above (h : (r, t) ∈ U) : r.succ ≠ a.1.castSucc := by
        have := Fin.le_def.1 (lowest _ h)
        simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at this ⊢
        omega
      obtain ⟨r', t'⟩ := a
      simp only [ballots, redraw, overrule, Fin.cons_succ, Finset.mem_erase, ne_eq, Prod.mk.injEq, Fin.succ_inj] at above ⊢
      split_ifs <;> simp_all
  rw [hybrid, ← (isPart_redraw a).law_set, law_bind]
  simp only [same, result_overrule]
  refine Law.ext' fun φ => ?_
  simp only [(isPart_redraw a).law_set, amongCoins, Law.ex_bind, ex_law, ex_unif_pair (Ξ := Chance N q R T),
    ex_unif_pair (Ξ := Str _), Law.ex_comm (unif (Fin q → Str T))]

/-- **One step.** The lightest of the remaining voters becomes a coin. -/
theorem hybrid_step (large : LargeLevels η L T) (deep : T ≤ 2 ^ R)
    (hard : (lpn N q η).DecisionHard (s + q * (168 * R * T * (N + R))) ε) {U : Finset (Fin R × Fin T)} (new : a ∉ U)
    (lowest : ∀ j ∈ U, a.1 ≤ j.1) : hybrid N q (insert a U) ≈[s, ε + q / 2 ^ (L + 1)] hybrid N q U := by
  rw [hybrid_eq a lowest, hybrid_eq a (U := insert a U) ((Finset.forall_mem_insert ..).2 ⟨le_rfl, lowest⟩)]
  simp only [Finset.erase_insert new, Finset.erase_eq_of_notMem new, Finset.mem_insert_self, new, ite_true, ite_false,
    Law.bind_const]
  exact Indist.bind _ fun ω => voter_looks_like_coin large hard fun i => hasCirc_complete a deep U ω.1 (ω.2 i)

end Step

/-! ## The last hybrid -/

/-- If everyone tosses a coin, the total is symmetric about 0, and odd because `T` is. So the result is a fair coin. -/
theorem law_result_coins (odd : Odd T) : (law fun v : Ballots R T => result (grandTotal v)) = unif F2 := by
  have no_tie (v : Ballots R T) : grandTotal v ≠ 0 := by
    have bottom : 2 ∣ ∑ t, (sign (v 0 t) - 1) := Finset.dvd_sum fun t _ => by have := sign_eq_or (v 0 t); omega
    have others : 2 ∣ total fun r => v r.succ := Finset.dvd_sum fun r _ => (dvd_pow_self 2 r.val.succ_ne_zero).mul_right _
    have : ∑ t, (sign (v 0 t) - 1) = tally (v 0) - T := by simp [tally]
    obtain ⟨k, hk⟩ := odd
    rw [grandTotal_eq]
    omega
  have reverse (v : Ballots R T) : result (grandTotal (v + 1)) = result (grandTotal v) + 1 := by
    have negated : grandTotal (v + 1) = -grandTotal v := by simp [grandTotal, tally_add_one]
    have := no_tie v
    rw [negated, result, result]
    split_ifs <;> first | rfl | omega
  refine law_eq_unif_of_symm fun y y' => ?_
  rcases eq_or_ne y y' with rfl | ne
  · exact ⟨.refl _, fun _ => .rfl⟩
  · exact ⟨.addRight 1, fun v => by simp [reverse, ← F2.add_one_eq_of_ne ne]⟩

/-- **Only coins.** The outputs are uniform bits, independent of each other and of the inputs. -/
theorem last_hybrid (odd : Odd T) : hybrid N q (∅ : Finset (Fin R × Fin T)) = unif _ := by
  have coins (σ) (v : Ballots R T) (x : Str N) : ballots ∅ σ v x = v := by
    simp only [ballots, Finset.notMem_empty, ite_false]
    exact Fin.cons_self_tail v
  have outputs : (law fun (ω : Chance N q R T) i => result (grandTotal (ω.2 i))) = unif (Str q) :=
    (law_snd _).trans (law_pi_unif fun _ : Fin q => law_result_coins (R := R) odd)
  calc hybrid N q ∅ = (unif (Str q)).bind fun y => law fun (x : Fin q → Str N) i => (x i, y i) := by
        simp only [hybrid, coins, ← outputs, law_bind]
    _ = unif _ := by
        rw [unif_fun _ (Str N × F2), ← unif_prod_unif, Law.iid, Law.pi_prod, ← unif_pi, ← unif_pi]
        exact Law.bind_comm ..

end Coins

/-! ## Theorem 3.3 -/

open Coins in
/-- Theorem 3.3, with `R ≥ L + lg T` written without a logarithm. -/
theorem pseudorandom_vote (large : LargeLevels η L T) (deep : 2 ^ L * T ≤ 2 ^ R)
    (hard : (lpn N q η).DecisionHard (s + q * (168 * R * T * (N + R))) ε) :
    Pseudorandom ((law (vote N R T)).bind (examples q)) s (R * T * (ε + q / 2 ^ L)) := by
  have hT := large.le_size
  have le : T ≤ 2 ^ R := (Nat.le_mul_of_pos_left T L.two_pow_pos).trans deep
  have hR : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have climb := Indist.chain_insert (H := hybrid N q) (fun a : Fin R × Fin T => R - a.1)
    (fun a U new order => hybrid_step a large le hard new fun j hj => by have := order j hj; omega) .univ
  rw [last_hybrid large.odd] at climb
  refine ((first_hybrid hR (by omega)).indist.trans climb).mono le_rfl ?_
  have rounding : (2 * T + 1 : ℝ) / 2 ^ R ≤ R * T / 2 ^ (L + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast calc (2 * T + 1) * 2 ^ (L + 1) ≤ 3 * T * 2 ^ (L + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1 * 6 * (2 ^ L * T) := by ring
      _ ≤ R * T * 2 ^ R := Nat.mul_le_mul (Nat.mul_le_mul hR (by omega)) deep
  calc _ ≤ q * (R * T / 2 ^ (L + 1)) + ∑ _ : Fin R × Fin T, (ε + q / 2 ^ (L + 1)) := by gcongr
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp
      ring

/-- **Theorem 3.3.** -/
theorem concrete_security : ConcreteSecurity := by
  intro N q R T L s η ε large deep hard
  refine pseudorandom_vote large ?_ (hard.mono (le_of_eq (by ring)) le_rfl)
  have le := (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 large.odd.pos)).1 (le_sub_iff_add_le'.2 deep)
  rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, le_div_iff₀' (by positivity)] at le
  exact_mod_cast le

/-- The numbers of the example satisfy condition (3.1) with `L = 148`. -/
theorem numerical_example : NumericalExample := by
  intro N q s ε hard
  have large : LargeLevels (1 / 4) 148 4833 := ⟨by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩
  refine (pseudorandom_vote (s := s) large (by norm_num) (hard.mono (by nlinarith) le_rfl)).mono le_rfl ?_
  push_cast
  linarith [Indist.nonneg hard, q.cast_nonneg (α := ℝ)]

end WeightedVote
