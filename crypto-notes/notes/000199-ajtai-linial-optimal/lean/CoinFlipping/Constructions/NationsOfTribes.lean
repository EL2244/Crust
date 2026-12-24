import CoinFlipping.Constructions.Nation
import CoinFlipping.Statements
import CoinFlipping.Teams.Basic

/-!
# Where the square root comes from: nations of tribes (Section 2.2)

The rule is a conjunction of disjunctions of conjunctions, so its bias and its influences can be computed one level at a
time. One attack costs about `2 ^ h` players and another about `2 ^ t`, while the total influence is about `h t`.
-/

noncomputable section

namespace CoinFlipping

open Finset Function Real
open Nation (noChance noChance_nonneg)

namespace NationsOfTribes

/-! ## Swinging a conjunction -/

section

variable {α : Type} [Finite α] [Nonempty α] (E : α → Prop) (φ : α → α)

/-- The probability that applying `φ` to a uniform point changes whether `E` holds. -/
def swing : ℝ := (unif α).pr fun a => ¬(E (φ a) ↔ E a)

theorem swing_not : swing (¬E ·) φ = swing E φ := by simp only [swing, not_iff_not]

/-- A change to one term swings a conjunction if it swings that term and all the others hold. -/
theorem swing_forall {k : ℕ} (i : Fin k) : swing (fun x : Fin k → α => ∀ j, E (x j)) (fun x => update x i (φ (x i))) =
    swing E φ * (unif α).pr E ^ (k - 1) := by
  let F := update (fun _ => E) i fun a => ¬(E (φ a) ↔ E a)
  have each (x : Fin k → α) : ¬((∀ j, E (update x i (φ (x i)) j)) ↔ ∀ j, E (x j)) ↔ ∀ j, F j (x j) := by
    rw [forall_update_iff x fun _ => E, forall_update_iff _ fun j (G : α → Prop) => G (x j),
      ← and_forall_ne (p := fun j => E (x j)) i]
    grind
  rw [swing, Law.pr_congr _ each, unif_fun, Law.pr_pi_forall, Fintype.prod_eq_mul_prod_compl i,
    prod_eq_pow_card (b := (unif α).pr E) fun j hj => congrArg _ (update_of_ne (by simpa using hj) ..)]
  simp [F, swing, card_compl]

end

/-! ## The rule -/

/-- The coin is `true` if each of `N` nations has, among its `m` tribes of `t` players, one that is unanimous. -/
def rule (N m t : ℕ) (x : Fin N × Fin m × Fin t → Bool) : Bool := ∀ a, ∃ j, ∀ k, x (a, j, k)

variable {N h m t : ℕ}

/-- The votes, grouped by nation and tribe. -/
def grouped : (Fin N → Fin m → Fin t → Bool) ≃ (Fin N × Fin m × Fin t → Bool) :=
  ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => .curry _ _ _)).symm

theorem grouped_apply (z : Fin N → Fin m → Fin t → Bool) (a j k) : grouped z (a, j, k) = z a j k := rfl

theorem rule_grouped (z : Fin N → Fin m → Fin t → Bool) : rule N m t (grouped z) ↔ ∀ a, ¬∀ j, ¬∀ k, z a j k :=
  decide_eq_true_iff.trans (by simp [grouped_apply])

theorem pr_tribe_says_no : ((unif (Fin t → Bool)).pr fun v => ¬∀ k, v k) = 1 - 1 / 2 ^ t :=
  Nation.pr_not_unanimous fun _ => true

theorem pr_nation_says_yes : ((unif (Fin m → Fin t → Bool)).pr fun u => ¬∀ j, ¬∀ k, u j k) = 1 - noChance m t := by
  rw [Law.pr_not, pr_unif_forall fun v : Fin t → Bool => ¬∀ k, v k, pr_tribe_says_no, Fintype.card_fin, noChance]

theorem pr_rule : (unif _).pr (rule N m t · = true) = (1 - noChance m t) ^ N := by
  rw [← pr_unif_equiv grouped, Law.pr_congr _ rule_grouped,
    pr_unif_forall fun u : Fin m → Fin t → Bool => ¬∀ j, ¬∀ k, u j k, pr_nation_says_yes, Fintype.card_fin]

/-- A player is pivotal if its fellows vote yes, the other tribes of its nation do not, and the other nations do. -/
theorem influence_rule (w : Fin N × Fin m × Fin t) : influence (unif _) (rule N m t) {w} =
    (1 / 2) ^ (t - 1) * (1 - 1 / 2 ^ t) ^ (m - 1) * (1 - noChance m t) ^ (N - 1) := by
  obtain ⟨a, j, k⟩ := w
  let inTribe (v : Fin t → Bool) := update v k (!v k)
  let inNation (u : Fin m → Fin t → Bool) := update u j (inTribe (u j))
  have flip (z) : Cube.flipAt (a, j, k) (grouped z) = grouped (update z a (inNation (z a))) := by
    ext ⟨a', j', k'⟩
    change update (grouped z) (a, j, k) (!z a j k) _ = _
    simp only [update_apply, ite_apply, grouped_apply, inNation, inTribe]
    grind
  have player : swing (· = true) not = 1 := Law.pr_eq_one _ (by simp)
  have := swing_forall (fun u : Fin m → Fin t → Bool => ¬∀ j, ¬∀ k, u j k) inNation a
  rw [pr_nation_says_yes, swing_not, swing_forall (fun v : Fin t → Bool => ¬∀ k, v k) inTribe j, pr_tribe_says_no,
    swing_not, swing_forall (· = true) not k, player, pr_unif_eq, one_mul, Fintype.card_bool, Nat.cast_ofNat] at this
  rw [← this, influence_singleton, ← pr_unif_equiv grouped]
  exact Law.pr_congr _ fun z => by rw [flip, Ne, Bool.eq_iff_iff, rule_grouped, rule_grouped]

/-! ## The two attacks -/

/-- A tribe from every nation forces `true`. -/
theorem canForce_true (hm : 1 ≤ m) : ∃ Q, #Q = N * t ∧ ∀ x, CanForce Q (rule N m t) true x :=
  ⟨univ ×ˢ {⟨0, hm⟩} ×ˢ univ, by simp, fun x => ⟨fun w => if w.2.1 = ⟨0, hm⟩ then true else x w,
    fun w hw => ite_eq_right (by grind), decide_eq_true fun _ => ⟨⟨0, hm⟩, by simp⟩⟩⟩

/-- A player from every tribe of one nation forces `false`. -/
theorem canForce_false (hN : 1 ≤ N) (ht : 1 ≤ t) : ∃ Q, #Q = m ∧ ∀ x, CanForce Q (rule N m t) false x :=
  ⟨{⟨0, hN⟩} ×ˢ univ ×ˢ {⟨0, ht⟩}, by simp, fun x => ⟨fun w => if w.1 = ⟨0, hN⟩ ∧ w.2.2 = ⟨0, ht⟩ then false else x w,
    fun w hw => ite_eq_right (by grind), decide_eq_false fun yes => (yes ⟨0, hN⟩).elim fun _ h => by simpa using h ⟨0, ht⟩⟩⟩

/-! ## The sizes, when the coin is roughly fair -/

private theorem inv_two_pow_le_half (ht : 1 ≤ t) : (1 / 2 ^ t : ℝ) ≤ 1 / 2 :=
  one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))

/-- Some number of tribes makes the coin roughly fair, since one more tribe at most halves a nation's chance of saying no. -/
theorem exists_fair (h : ℕ) (ht : 1 ≤ t) : ∃ m, |(unif _).pr (rule (2 ^ h) m t · = true) - 1 / 2| ≤ 1 / 4 := by
  have q := inv_two_pow_le_half ht
  have N1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ one_le_two
  obtain ⟨m, seldom, often⟩ := exists_nat_pow_near_of_lt_one (x := (3 / 4 / 2 ^ h : ℝ)) (y := 1 - 1 / 2 ^ t)
    (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) (by linarith) (by simp)
  rw [lt_div_iff₀' (by positivity), ← noChance] at seldom
  rw [div_le_iff₀' (by positivity)] at often
  replace often : 3 / 8 ≤ 2 ^ h * noChance (m + 1) t := by rw [noChance, pow_succ]; nlinarith
  have p1 : noChance (m + 1) t ≤ 1 := by nlinarith
  have below := one_sub_mul_le_one_sub_pow (p1.trans one_le_two) (2 ^ h)
  have above := one_sub_pow_le_inv (noChance_nonneg _ _) p1 (2 ^ h)
  push_cast at below above
  grw [← often] at above
  exact ⟨m + 1, by rw [pr_rule, abs_le]; constructor <;> linarith⟩

/-- Each nation then says no with probability about `2 ^ (-h)`. -/
theorem noChance_of_fair (hh : 1 ≤ h) (fair : |(1 - noChance m t) ^ 2 ^ h - 1 / 2| ≤ 1 / 4) :
    noChance m t ≤ 1 / 2 ∧ 1 / 4 ≤ 2 ^ h * noChance m t ∧ 2 ^ h * noChance m t ≤ 4 := by
  have p0 := noChance_nonneg m t
  have p1 : 0 ≤ 1 - noChance m t := pr_nation_says_yes ▸ Law.pr_nonneg _ _
  generalize noChance m t = p at *
  obtain ⟨low, high⟩ := abs_le.1 fair
  have square : (1 - p) ^ 2 ^ h ≤ (1 - p) ^ 2 := pow_le_pow_of_le_one p1 (by linarith) (Nat.le_self_pow (by omega) 2)
  have below := one_sub_mul_le_one_sub_pow (x := p) (by linarith) (2 ^ h)
  have above := one_sub_pow_le_inv p0 (by linarith) (2 ^ h)
  push_cast at below above
  refine ⟨by nlinarith, by linarith, ?_⟩
  linarith [(inv_le_inv₀ four_pos (by positivity : 0 < 1 + 2 ^ h * p)).1 (by linarith)]

/-- So a nation has about `h 2 ^ t` tribes. -/
theorem tribes_of_fair (hh : 1 ≤ h) (ht : 1 ≤ t) (fair : |(1 - noChance m t) ^ 2 ^ h - 1 / 2| ≤ 1 / 4) :
    (h / 8 : ℝ) ≤ m / 2 ^ t ∧ (m / 2 ^ t : ℝ) ≤ 3 * h := by
  obtain ⟨half, often, seldom⟩ := noChance_of_fair hh fair
  have q := inv_two_pow_le_half ht
  have some := (one_sub_mul_le_one_sub_pow (by linarith) m).trans half
  rw [noChance] at often seldom
  grw [one_sub_pow_le_exp_neg_mul (by linarith)] at often
  grw [← exp_neg_two_mul_le_one_sub_pow (by positivity) q] at seldom
  replace often := log_le_log (by norm_num) often
  replace seldom := log_le_log (by positivity) seldom
  rw [log_mul (by positivity) (exp_ne_zero _), log_exp, log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num] at often seldom
  simp only [one_div, log_inv, log_pow, div_eq_mul_inv (m : ℝ), Nat.cast_ofNat] at some often seldom ⊢
  have h1 : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  constructor <;> nlinarith [log_two_gt_d9, log_two_lt_d9]

/-- And the total influence is about `h t`. -/
theorem totalInfluence_of_fair (hh : 1 ≤ h) (ht : 1 ≤ t) (fair : |(1 - noChance m t) ^ 2 ^ h - 1 / 2| ≤ 1 / 4) :
    h * t / 128 ≤ totalInfluence (unif _) (rule (2 ^ h) m t) ∧
      totalInfluence (unif _) (rule (2 ^ h) m t) ≤ 128 * (h * t) := by
  obtain ⟨half, often, seldom⟩ := noChance_of_fair hh fair
  obtain ⟨many, few⟩ := tribes_of_fair hh ht fair
  obtain ⟨low, high⟩ := abs_le.1 fair
  have p0 := noChance_nonneg m t
  have q := inv_two_pow_le_half ht
  have : (0 : ℝ) ≤ 1 - 1 / 2 ^ t := by linarith
  have : 0 ≤ 1 - noChance m t := by linarith
  -- Each of the three missing factors is between `1 / 2` and 1.
  have missing {x : ℝ} (hx : 1 / 2 ≤ x) (k : ℕ) : x ^ (k - 1) ≤ 2 * x ^ k := by
    rcases k with _ | k
    · norm_num
    · rw [Nat.add_sub_cancel, pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ x) k]
  have regroup : (2 ^ h * (m * t) : ℝ) * ((1 / 2) ^ t * (1 - 1 / 2 ^ t) ^ m * (1 - noChance m t) ^ 2 ^ h) =
      t * (m / 2 ^ t) * (2 ^ h * noChance m t) * (1 - noChance m t) ^ 2 ^ h := by rw [← noChance, one_div_pow]; ring
  simp only [totalInfluence, influence_rule, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  constructor
  · calc _ = t * (h / 8 : ℝ) * (1 / 4) * (1 / 4) := by ring
      _ ≤ t * (m / 2 ^ t) * (2 ^ h * noChance m t) * (1 - noChance m t) ^ 2 ^ h := by gcongr _ * ?_ * ?_ * ?_; linarith
      _ ≤ _ := by
        rw [← regroup]
        gcongr _ * (?_ * ?_ * ?_) <;> exact pow_le_pow_of_le_one (by positivity) (by norm_num [p0]) (Nat.sub_le _ 1)
  · calc _ ≤ (2 ^ h * (m * t) : ℝ) * (2 * (1 / 2) ^ t * (2 * (1 - 1 / 2 ^ t) ^ m) * (2 * (1 - noChance m t) ^ 2 ^ h)) := by
          gcongr _ * (?_ * ?_ * ?_) <;> exact missing (by linarith) _
      _ = 8 * (t * (m / 2 ^ t) * (2 ^ h * noChance m t) * (1 - noChance m t) ^ 2 ^ h) := by linear_combination 8 * regroup
      _ ≤ 8 * (t * (3 * h) * 4 * (4 / 3)) := by gcongr; linarith
      _ = _ := by ring

/-- The smaller of `h` and `t` is at most `√(h t)`, so the cheaper attack costs `exp (O(√(h t)))` players. -/
theorem cheaper_attack (hh : 1 ≤ h) (ht : 1 ≤ t) (hm : 1 ≤ m) (few : (m : ℝ) ≤ 3 * h * 2 ^ t) :
    ∃ b Q, #Q ≤ exp (5 * √(h * t)) ∧ ∀ x, CanForce Q (rule (2 ^ h) m t) b x := by
  have cost {a : ℕ} (ha : a ≤ h) (ha' : a ≤ t) : 4 * h * t * 2 ^ a ≤ exp (5 * √(h * t)) := calc
    _ = (2 * √(h * t)) ^ 2 * 2 ^ a := by rw [mul_pow, sq_sqrt (by positivity)]; ring
    _ ≤ exp (2 * √(h * t)) ^ 2 * exp 1 ^ a := by gcongr <;> linarith [add_one_le_exp (2 * √(h * t)), add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_ofNat]
      linarith [le_sqrt_of_sq_le (x := a) (y := h * t) (by rw [sq]; gcongr)]
  have h1 : (1 : ℝ) ≤ h := Nat.one_le_cast.2 hh
  have t1 : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  rcases le_total h t with le | le
  · obtain ⟨Q, size, forces⟩ := canForce_true (N := 2 ^ h) (t := t) hm
    refine ⟨true, Q, le_trans ?_ (cost le_rfl le), forces⟩
    rw [size, mul_comm]; push_cast; gcongr; nlinarith
  · obtain ⟨Q, size, forces⟩ := canForce_false (N := 2 ^ h) (m := m) Nat.one_le_two_pow ht
    refine ⟨false, Q, le_trans ?_ (cost le le_rfl), forces⟩
    grw [size, few]; gcongr ?_ * _; nlinarith

end NationsOfTribes

open NationsOfTribes in
theorem nationsOfTribes : NationsOfTribes := by
  refine ⟨128, by norm_num, fun h m t hh ht => ?_⟩
  intro f K fair
  replace fair : |(1 - noChance m t) ^ 2 ^ h - 1 / 2| ≤ 1 / 4 := pr_rule ▸ fair
  obtain ⟨many, few⟩ := tribes_of_fair hh ht fair
  have total : h * t / 128 ≤ K ∧ _ := totalInfluence_of_fair hh ht fair
  rw [le_div_iff₀ (by positivity)] at many
  rw [div_le_iff₀ (by positivity)] at few
  have pos : (0 : ℝ) < h * 2 ^ t := by positivity
  obtain ⟨b, Q, small, forces⟩ := cheaper_attack hh ht ((Nat.cast_pos (α := ℝ)).1 (by linarith)) few
  refine ⟨⟨by linarith, by linarith⟩, total, b, Q, small.trans (exp_le_exp.2 ?_), forces⟩
  have root : √(h * t) ≤ √(12 ^ 2 * K) := sqrt_le_sqrt (by linarith [total.1, show (0 : ℝ) ≤ h * t by positivity])
  rw [sqrt_mul (sq_nonneg 12), sqrt_sq (by norm_num)] at root
  linarith [sqrt_nonneg K]

end CoinFlipping
