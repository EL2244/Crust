import ShortCollisions.Main
import Shared.Cryptography.Ideal.Permutations
import Shared.Cryptography.Ideal.RandomOracle

/-!
# Checks on the definitions

The salt, the limit on the length of the messages, the inverse queries of the sponge, the limit on the number of images and the limit
on the selector's queries each change the advantage. The ranges of the theorems contain parameters at which the bounds are small.
-/

noncomputable section
namespace ShortCollisions.Sanity
open Real Fintype Filter Topology Cryptography

variable {N M S T B D : ℕ} [NeZero N]

/-- Where there is only one message, nobody wins. -/
theorem one_message : (mdGame N 1 1).advantage S T ≤ 0 := by
  refine Game.advantage_le _ le_rfl fun A => Law.ex_le_const _ fun H => (Law.pr_eq_zero _ fun a ⟨ne, one, one', _⟩ => ne ?_).le
  obtain ⟨x, e⟩ := List.length_eq_one_iff.1 (le_antisymm one.2 one.1)
  obtain ⟨y, e'⟩ := List.length_eq_one_iff.1 (le_antisymm one'.2 one'.1)
  rw [e, e', Subsingleton.elim x y]

/-- Messages of different lengths may collide, and the blocks are hashed in order. -/
theorem different_lengths {V Block : Type} (H : V × Block → V) (a : V) (x y : Block) :
    IsCollision 2 (mdHash H a) [x] [x, y] ↔ H (a, x) = H (H (a, x), y) := by
  simp [IsCollision, mdHash]

/-- **Without the salt**, the advice holds a collision, and no query is needed. -/
theorem fixed_salt (compresses : N < M) (fits : M * M ≤ 2 ^ S) (hB : 1 ≤ B) (a : Fin N) :
    Game.advantage { mdGame N M B with challenge := fun _ => .pure a } S 0 = 1 := by
  have : NeZero M := ⟨by omega⟩
  choose x y ne same using fun H : Fin N × Fin M → Fin N =>
    exists_ne_map_eq_of_card_lt (fun m => H (a, m)) (by simpa using compresses)
  refine le_antisymm (Game.advantage_le_one _ _ _) (le_trans (Law.const_le_ex _ fun H => ?_)
    (Game.le_advantage _ (fun H => (x H, y H)) (by simpa using fits) (fun z _ _ => ([z.1], [z.2])) fun _ _ => .const _))
  have wins : IsCollision B (mdHash H a) [x H] [y H] := ⟨by simpa using ne H, ⟨le_rfl, hB⟩, ⟨le_rfl, hB⟩, same H⟩
  simp [Law.pr, mdGame, wins]

theorem lg_power (k j : ℕ) : lg (((2 ^ k) ^ j : ℕ) : ℝ) = j * k := by
  simp [lg, logb_pow]

/-- **Short collisions are hard** at `S = T = N ^ 0.38` and `B = N ^ 0.2`, where `S² T³ B` exceeds `N²`. -/
theorem short_is_hard : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (M : ℕ) [NeZero M],
    (mdGame ((2 ^ k) ^ 50) M ((2 ^ k) ^ 10)).advantage ((2 ^ k) ^ 19) ((2 ^ k) ^ 19) ≤ ε := by
  obtain ⟨c, bound⟩ := conjecture_above_square_root
  intro ε hε
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 5 (r := 2) one_lt_two).const_mul (|c| * 50 ^ 5 * 2)).eventually
    (ge_mem_nhds (by simpa using hε))
  filter_upwards [small, eventually_ge_atTop 1] with k small hk M _
  have two : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have power {i j : ℕ} (le : i ≤ j) : (2 ^ k) ^ i ≤ (2 ^ k) ^ j := Nat.pow_le_pow_right (by omega) le
  refine (bound _ M _ _ _ ⟨(Nat.pow_le_pow_left two 4).trans (power (by norm_num)), power (Nat.zero_le 19), power (Nat.zero_le 10),
    power (by norm_num)⟩ (.inl (by rw [← pow_mul _ 10]; exact power (by norm_num)))).trans (le_trans ?_ small)
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have value : stb ((2 ^ k) ^ 50) ((2 ^ k) ^ 19) ((2 ^ k) ^ 19) ((2 ^ k) ^ 10) ≤ 2 / 2 ^ k := by
    rw [stb]
    push_cast
    generalize (2 : ℝ) ^ k = x at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ one (by norm_num : 49 ≤ 50), pow_le_pow_right₀ one (by norm_num : 39 ≤ 50),
      show (x ^ 19 * x ^ 19 * x ^ 10 + (x ^ 19) ^ 2) * x = x ^ 49 + x ^ 39 by ring]
  have nonneg : 0 ≤ stb ((2 ^ k) ^ 50) ((2 ^ k) ^ 19) ((2 ^ k) ^ 19) ((2 ^ k) ^ 10) := by rw [stb]; positivity
  rw [lg_power]
  calc _ ≤ |c| * (((50 : ℕ) : ℝ) * k) ^ 5 * (2 / 2 ^ k) := by gcongr; exact le_abs_self c
    _ = _ := by push_cast; ring

/-- **Long collisions are easy** with the same advice and queries. So the limit on the length matters. -/
theorem long_is_easy : ∃ p > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ M, (2 ^ k) ^ 50 ≤ M →
    p ≤ (mdGame ((2 ^ k) ^ 50) M ((2 ^ k) ^ 19)).advantage ((2 ^ k) ^ 19) ((2 ^ k) ^ 19) := by
  obtain ⟨c, hc, bound⟩ := attack_matches
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) one_lt_two).const_mul 50).eventually
    (ge_mem_nhds (by simp : 50 * (0 : ℝ) < 1))
  refine ⟨1 / c, by positivity, ?_⟩
  filter_upwards [small, eventually_ge_atTop 1] with k small hk M large
  have two : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have power {i j : ℕ} (le : i ≤ j) : (2 ^ k) ^ i ≤ (2 ^ k) ^ j := Nat.pow_le_pow_right (by omega) le
  refine le_trans ?_ (bound _ M _ _ _ ⟨(Nat.pow_le_pow_left two 4).trans (power (by norm_num)), power (Nat.zero_le 19),
    power (Nat.zero_le 19), le_rfl⟩ (two.trans (le_self_pow₀ (by omega) (by norm_num))) large)
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [min_eq_left]
  rw [lg_power, one_le_div (by positivity), stb]
  push_cast
  rw [pow_one, ← mul_div_assoc, div_le_one (by positivity)] at small
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  generalize (2 : ℝ) ^ k = x at *
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ x ^ 50), pow_le_pow_right₀ one (by norm_num : 51 ≤ 57),
    show 0 ≤ (x ^ 19) ^ 2 by positivity, show x * x ^ 50 = x ^ 51 by ring, show x ^ 19 * x ^ 19 * x ^ 19 = x ^ 57 by ring]

/-- Short collisions are also hard at `S = T = N ^ 0.42` and `B = N ^ 0.14 = T ^ (1/3)`, where `S T²` exceeds `B N`. -/
theorem cube_root_is_hard : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (M : ℕ) [NeZero M],
    (mdGame ((2 ^ k) ^ 50) M ((2 ^ k) ^ 7)).advantage ((2 ^ k) ^ 21) ((2 ^ k) ^ 21) ≤ ε := by
  obtain ⟨c, bound⟩ := conjecture_above_cube_root
  intro ε hε
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (6 / (1 / 50)) ^ (c / (1 / 50)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 5 (r := 2) one_lt_two).const_mul (C * 50 ^ 5 * 2)).eventually
    (ge_mem_nhds (by simpa using hε))
  filter_upwards [small, eventually_ge_atTop 1] with k small hk M _
  have two : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have power {i j : ℕ} (le : i ≤ j) : (2 ^ k) ^ i ≤ (2 ^ k) ^ j := Nat.pow_le_pow_right (by omega) le
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  refine (bound _ M _ _ _ ⟨(Nat.pow_le_pow_left two 4).trans (power (by norm_num)), power (Nat.zero_le 21), power (Nat.zero_le 7),
    power (by norm_num)⟩ (.inl (by rw [← pow_mul _ 7])) (1 / 50) (by norm_num) (by norm_num) ?_).trans (le_trans ?_ small)
  · push_cast
    rw [← rpow_natCast _ 50, ← rpow_mul (by positivity), show ((50 : ℕ) : ℝ) * (1 - 1 / 50) = (49 : ℕ) by norm_num, rpow_natCast]
    exact le_of_eq (by ring)
  have value : stb ((2 ^ k) ^ 50) ((2 ^ k) ^ 21) ((2 ^ k) ^ 21) ((2 ^ k) ^ 7) ≤ 2 / 2 ^ k := by
    rw [stb]
    push_cast
    generalize (2 : ℝ) ^ k = x at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_right₀ one (by norm_num : 43 ≤ 50), show (x ^ 21 * x ^ 21 * x ^ 7 + (x ^ 21) ^ 2) * x = x ^ 50 + x ^ 43 by ring]
  rw [lg_power, ← hC]
  calc _ ≤ C * (((50 : ℕ) : ℝ) * k) ^ 5 * (2 / 2 ^ k) := by gcongr
    _ = _ := by push_cast; ring

/-- And at `S = T = N ^ 0.45 = (2 ^ k) ^ 9`, for all `B` up to a small power of `N`. -/
theorem very_short_is_hard : ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (M B : ℕ) [NeZero M], 1 ≤ B → B ≤ ((2 : ℝ) ^ k) ^ δ →
    (mdGame ((2 ^ k) ^ 20) M B).advantage ((2 ^ k) ^ 9) ((2 ^ k) ^ 9) ≤ ε := by
  obtain ⟨c, bound⟩ := conjecture_for_short_messages
  obtain ⟨δ, hδ, N₀, bound⟩ := bound (1 / 20) (by norm_num)
  refine ⟨min δ 1, by positivity, fun ε hε => ?_⟩
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 0 (r := 2) one_lt_two).const_mul (1 + |c|)).eventually
    (ge_mem_nhds (by simpa using hε))
  filter_upwards [small, eventually_ge_atTop 1, eventually_ge_atTop N₀] with k small hk late M B _ hB short
  have two : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have power {i j : ℕ} (le : i ≤ j) : (2 ^ k) ^ i ≤ (2 ^ k) ^ j := Nat.pow_le_pow_right (by omega) le
  have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have le_x : B ≤ 2 ^ k := by exact_mod_cast short.trans (rpow_le_self_of_one_le one (min_le_right _ _))
  refine (bound _ M _ _ _ ⟨(Nat.pow_le_pow_left two 4).trans (power (by norm_num)), power (Nat.zero_le 9), hB,
    le_x.trans (le_self_pow₀ (by omega) (by norm_num))⟩
    ((late.trans Nat.lt_two_pow_self.le).trans (le_self_pow₀ (by omega) (by norm_num))) ?_).trans (le_trans ?_ small)
  · push_cast
    exact short.trans ((rpow_le_rpow_of_exponent_le one (min_le_left _ _)).trans
      (rpow_le_rpow (by positivity) (le_self_pow₀ one (by norm_num)) hδ.le))
  push_cast
  rw [← rpow_natCast _ 20, ← rpow_mul (by positivity), show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, rpow_one, rpow_natCast]
  generalize (2 : ℝ) ^ k = x at *
  have first : x * (x ^ 9 * x ^ 9 / x ^ 20) = 1 / x := by field_simp
  have second : (x ^ 9) ^ 2 / x ^ 20 ≤ 1 / x := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul, ← pow_succ, one_mul]
    exact pow_le_pow_right₀ one (by norm_num)
  calc _ ≤ 1 / x + |c| * (1 / x) := by rw [first]; gcongr; exact le_abs_self c
    _ = _ := by ring

/-- **Two-block sponge collisions are hard** at `S = T = N ^ 0.4` and `R = N`, where `S² T⁴` exceeds `N²`. -/
theorem two_blocks_are_hard : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Fintype G], card G = (2 ^ k) ^ 5 →
    (spongeGame G ((2 ^ k) ^ 5) 2).advantage ((2 ^ k) ^ 2) ((2 ^ k) ^ 2) ≤ ε := by
  obtain ⟨c, bound⟩ := sponge_two_blocks
  intro ε hε
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 5 (r := 2) one_lt_two).const_mul (|c| * 17 ^ 5 * 3)).eventually
    (ge_mem_nhds (by simpa using hε))
  filter_upwards [small, eventually_ge_atTop 1] with k small hk G _ _ size
  have two : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have power {i j : ℕ} (le : i ≤ j) : (2 ^ k) ^ i ≤ (2 ^ k) ^ j := Nat.pow_le_pow_right (by omega) le
  refine (bound G _ _ _ ⟨(Nat.pow_le_pow_left two 4).trans (power (by norm_num)), power (Nat.zero_le 2), one_le_two,
    two.trans (le_self_pow₀ (by omega) two_ne_zero)⟩).trans (le_trans ?_ small)
  rw [size, spongeStb, min_self]
  push_cast
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have logarithm : lg (4 * (((2 : ℝ) ^ k) ^ 5) ^ 2 * ((2 : ℝ) ^ k) ^ 5) = 2 + 15 * k := by
    rw [show 4 * (((2 : ℝ) ^ k) ^ 5) ^ 2 * ((2 : ℝ) ^ k) ^ 5 = 2 ^ (2 + 15 * k) by ring]
    simp [lg, logb_pow]
  rw [logarithm, show ((2 : ℝ) ^ k) ^ 2 * (2 ^ k) ^ 2 * 2 / (2 ^ k) ^ 5 + ((2 ^ k) ^ 2) ^ 2 / (2 ^ k) ^ 5 = 3 / 2 ^ k by
    field_simp; norm_num]
  calc _ ≤ |c| * (17 * k) ^ 5 * (3 / 2 ^ k) := by
        gcongr
        · exact le_abs_self c
        · linarith
    _ = _ := by ring

/-- **Inverse queries count.** One query in each direction finds a one-block collision with probability about `1 / N`, however large
`R` is. -/
theorem inverse_collision (G : Type) [AddCommGroup G] [Fintype G] [Nontrivial G] (two : 2 ≤ N) :
    (1 / (2 * N) : ℝ) ≤ (spongeGame G N 1).advantage 0 2 := by
  classical
  let shift (w : G × Fin N) : G × Fin N := (w.1, w.2 + 1)
  have moved (w : G × Fin N) : w ≠ shift w := fun e => by
    exact absurd (congrArg Fin.val (left_eq_add.1 (congrArg Prod.snd e))) (by simp [Fin.val_one', Nat.mod_eq_of_lt two])
  refine le_trans ?_ (Game.le_advantage _ (fun _ => ()) (by simp)
    (fun _ a O => ([0], [(O (false, shift (O (true, (0, a))))).1]))
    fun _ a => (HasQueries.query _).bind fun w => (HasQueries.query (false, shift w)).map fun x => ([0], [x.1]))
  refine le_trans (Law.const_le_ex _ fun a => ?_) (Law.ex_comm (unif (Fin N)) (unif (Equiv.Perm (G × Fin N))) _).le
  have R2 : (2 : ℝ) ≤ card G := by exact_mod_cast one_lt_card
  have N2 : (2 : ℝ) ≤ N := by exact_mod_cast two
  have each (b : (G × Fin N) × G) (hb : b.2 ≠ 0) : (1 / (card G * N) ^ 2 : ℝ) ≤
      (unif (Equiv.Perm (G × Fin N))).pr fun F => ∀ i : Bool, F (bif i then (0, a) else (b.2, a)) = bif i then b.1 else shift b.1 := by
    rw [pr_perm_forall_eq (x := fun i => bif i then (0, a) else (b.2, a)) (y := fun i => bif i then b.1 else shift b.1)
      (Bool.injective_iff.2 (by simpa using hb)) (Bool.injective_iff.2 (moved _).symm)]
    refine one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.descFactorial_pos.2 ?_)) ?_
    · rw [card_bool, card_prod, card_fin]; nlinarith [one_lt_card (α := G)]
    · exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (by simp)
  refine le_trans ?_ (Law.pr_eq_sum_fiber _ _ fun F : Equiv.Perm (G × Fin N) => (F (0, a), (F.symm (shift (F (0, a)))).1)).ge
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ ×ˢ {0}ᶜ)) fun _ _ _ => Law.pr_nonneg _ _)
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ fun b hb => (each b (by simpa using hb)).trans (Law.pr_mono _ fun F h => ?_))
  · rw [Finset.card_product, Finset.card_compl, Finset.card_singleton, Finset.card_univ, card_prod, card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_sub card_pos, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [show (0 : ℝ) ≤ card G * N * N * (card G - 2) by positivity]
  · have first : F (0, a) = b.1 := h true
    have back : F.symm (shift b.1) = (b.2, a) := F.symm_apply_eq.2 (h false).symm
    have second : F (b.2, a) = shift b.1 := h false
    refine ⟨by rw [first, back], ?_⟩
    simp only [spongeGame, bothWays, ite_true, first, back, Bool.false_eq_true, ite_false]
    exact ⟨by simpa using Ne.symm (by simpa using hb), ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, by simp [spongeHash, first, second, shift]⟩

/-- With forward queries alone and no advice, the probability is at most about `T² / R`. -/
theorem forward_only (G : Type) [AddCommGroup G] [Fintype G] :
    Game.advantage { spongeGame G N 1 with oracle := fun F x => F x } 0 T ≤ (T + 2) ^ 2 / card G := by
  classical
  refine Game.advantage_le _ (by positivity) fun A => ?_
  refine (Law.ex_comm (unif (Equiv.Perm (G × Fin N))) (unif (Fin N)) _).le.trans (Law.ex_le_const _ fun a => ?_)
  -- Check the output with two more queries, and replace the permutation by a function.
  let check : QueryAlg (G × Fin N) (G × Fin N) Bool := (A.online default a).bind fun m =>
    .ask (m.1.headD 0, a) fun r => .ask (m.2.headD 0, a) fun r' => .ret (decide (m.1.headD 0 ≠ m.2.headD 0 ∧ r.1 = r'.1))
  have few : check.AtMost (T + 2) := (A.atMost _ _).bind fun _ _ _ => trivial
  have switch := (abs_le.1 (queryIndist_switching (T + 2) check few)).1
  have birthday : (randomOracle _ _).pr (check.run · = true) ≤ (T + 2).choose 2 * (1 / card G : ℝ) := by
    refine (Law.pr_mono _ fun O h => ?_).trans (few.pr_collision_le (h := fun _ r => r.1) (by positivity) fun _ g =>
      ((pr_unif_fst (· = g)).trans (pr_unif_eq g)).le)
    simp only [check, QueryAlg.run_bind, QueryAlg.run, decide_eq_true_eq] at h
    exact ⟨(_, a), by simp [check], (_, a), by simp [check], by simpa using h.1, h.2⟩
  refine le_trans (b := (law fun F : Equiv.Perm (G × Fin N) => ⇑F).pr (check.run · = true)) ?_ ?_
  · refine Law.pr_mono (unif (Equiv.Perm (G × Fin N))) fun F ⟨ne, one, one', same⟩ => ?_
    obtain ⟨x, e⟩ := List.length_eq_one_iff.1 (le_antisymm one.2 one.1)
    obtain ⟨y, e'⟩ := List.length_eq_one_iff.1 (le_antisymm one'.2 one'.1)
    rw [Subsingleton.elim (A.advice F) default] at e e' ne same
    change ((A.online default a).run F).1 = _ at e
    change ((A.online default a).run F).2 = _ at e'
    rw [e, e'] at ne same
    simp only [check, QueryAlg.run_bind, QueryAlg.run, e, e']
    simpa [spongeHash] using And.intro ne same
  have pairs : ((T + 2).choose 2 : ℝ) ≤ (T + 2) ^ 2 / 2 := by simpa using Nat.choose_le_pow_div 2 (T + 2) (α := ℝ)
  have pos : (0 : ℝ) < card G := Nat.cast_pos.2 card_pos
  have : ((T + 2).choose 2 / card (G × Fin N) : ℝ) ≤ (T + 2).choose 2 / card G :=
    div_le_div_of_nonneg_left (by positivity) pos (Nat.cast_le.2 (by simpa using Nat.le_mul_of_pos_right _ (NeZero.pos N)))
  rw [mul_one_div] at birthday
  linarith [div_le_div_of_nonneg_right pairs pos.le, div_right_comm (((T : ℝ) + 2) ^ 2) 2 (card G : ℝ)]

/-- **One of many images is hard to invert** at `S = T = D = N ^ 0.4`, where `D S T` exceeds `N`. -/
theorem many_images_are_hard : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (inversionGame ((2 ^ k) ^ 5) ((2 ^ k) ^ 5) ((2 ^ k) ^ 2)).advantage ((2 ^ k) ^ 2) ((2 ^ k) ^ 2) ≤ ε := by
  obtain ⟨c, bound⟩ := inversion_bound
  intro ε hε
  have small := ((tendsto_pow_const_div_const_pow_of_one_lt 5 (r := 2) one_lt_two).const_mul (|c| * 12 ^ 5 * 2)).eventually
    (ge_mem_nhds (by simpa using hε))
  filter_upwards [small, eventually_ge_atTop 1] with k small hk
  have two : 2 ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have power {i j : ℕ} (le : i ≤ j) : (2 ^ k) ^ i ≤ (2 ^ k) ^ j := Nat.pow_le_pow_right (by omega) le
  refine (bound _ _ _ _ _ ⟨(Nat.pow_le_pow_left two 4).trans (power (by norm_num)), power (Nat.zero_le 2), power (Nat.zero_le 2),
    le_rfl⟩).trans (le_trans ?_ small)
  rw [min_self]
  push_cast
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have logarithm : lg (4 * ((2 : ℝ) ^ k) ^ 5 * ((2 : ℝ) ^ k) ^ 5) = 2 + 10 * k := by
    rw [show 4 * ((2 : ℝ) ^ k) ^ 5 * ((2 : ℝ) ^ k) ^ 5 = 2 ^ (2 + 10 * k) by ring]
    simp [lg, logb_pow]
  rw [logarithm, show (((2 : ℝ) ^ k) ^ 2 + (2 ^ k) ^ 2) * (2 ^ k) ^ 2 / (2 ^ k) ^ 5 = 2 / 2 ^ k by field_simp; norm_num]
  calc _ ≤ |c| * (12 * k) ^ 5 * (2 / 2 ^ k) := by
        gcongr
        · exact le_abs_self c
        · linarith
    _ = _ := by ring

/-- **With many images and no query**, a table of `k` entries succeeds with probability about `D k / M`. So the bound for inversion
depends on `D ≤ T`. -/
theorem table_lookup [NeZero M] {k : ℕ} (le : k ≤ M) (fits : N ^ k ≤ 2 ^ S) :
    min 1 (D * (k / M) : ℝ) / 2 ≤ (inversionGame N M D).advantage S 0 := by
  refine le_trans ?_ ((inversionGame N M D).knows_le_advantage (fun f i => f (Fin.castLE le i)) (by simpa using fits)
    fun _ => Strategy.fixed fun _ => 0)
  refine Law.const_le_ex _ fun f => ?_
  have tries := Attack.le_pr_some_mem (le_refl D) (Finset.univ.map (Fin.castLEEmb le))
  rw [Finset.card_map, Finset.card_univ, card_fin, card_fin] at tries
  refine tries.trans (Law.pr_mono (unif (Fin D → Fin M)) fun x ⟨i, hit⟩ => ?_)
  obtain ⟨j, -, e⟩ := Finset.mem_map.1 hit
  exact ⟨Fin.castLE le j, fun f' same _ => ⟨i, (congrFun same j).trans (congrArg f e)⟩⟩

/-- **A selector that can repeat the whole earlier computation** has `D` tries at `S T` values. So the selection lemma depends on
the limit of `T` queries. -/
theorem full_replay [NeZero M] [NeZero D] (inputs : S * T ≤ M) (few : 2 * D ^ 2 ≤ N) :
    ∃ earlier : QueryAlg (Fin M) (Fin N) Unit, earlier.AtMost (S * T) ∧
      min 1 (D * S * T / N : ℝ) / 4 ≤ (selectionGame (unif _) earlier D).advantage 0 (S * T) := by
  obtain ⟨earlier, short, asks⟩ := Attack.exists_asks_first N inputs
  refine ⟨earlier, short, le_trans (le_of_eq ?_) (Attack.repeat_and_compare inputs asks le_rfl few)⟩
  congr 2
  push_cast
  ring

/-- The range of the general selection lemma contains parameters, with `S = T = D`, at which it beats the trivial bound. -/
theorem selection_range : ∃ (N S : ℕ) (L : ℝ), SelectionRange (2 * (N * N)) N S S L ∧ 2 ^ 10 * L * S ≤ N ∧
    2 ^ 59 * L ^ 4 * S * (S + L * S) < S * S * S := by
  have large : ((2 * (2 ^ 256 * 2 ^ 256) : ℕ) : ℝ) ≤ exp (513 : ℕ) :=
    le_trans (le_of_eq (by rw [← pow_add, ← pow_succ', Nat.cast_pow, Nat.cast_ofNat])) (Selection.two_pow_le_exp 513)
  refine ⟨2 ^ 256, 2 ^ 120, (513 : ℕ), ⟨by norm_num, by norm_num, by norm_num, le_trans (by norm_num) large, large⟩, ?_, ?_⟩ <;>
    norm_num

/-- The adversaries, and the runs of which the lemmas speak, exist. -/
theorem runs_exist {Ω Q R V C α : Type} [Finite Ω] [Nonempty Ω] [Nonempty Q] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]
    [Nonempty α] (M : Model Ω Q R V) {L : ℝ} (hL : 0 ≤ L) :
    Nonempty (Adversary Ω Q R C α S T) ∧ Nonempty (Offline M S T L) ∧ Nonempty (Finder Q R V T B) := by
  inhabit Q
  inhabit α
  refine ⟨⟨⟨fun _ _ => true, fun _ _ => .ret default, fun _ _ => QueryAlg.atMost_ret _⟩⟩,
    ⟨⟨.ofRuns M (fun _ : Fin S => Strategy.fixed fun _ => default) T, fun _ => True, fun _ _ _ => rfl, ?_⟩⟩,
    ⟨⟨fun _ => ⟨fun _ => default, fun _ => []⟩, by simp [Strategy.result], by simp [Strategy.result]⟩⟩⟩
  simpa using mul_nonneg (Nat.cast_nonneg S) hL

end ShortCollisions.Sanity
