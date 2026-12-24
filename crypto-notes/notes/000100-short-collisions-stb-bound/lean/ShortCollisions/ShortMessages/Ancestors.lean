import ShortCollisions.ShortMessages.Parameters
import ShortCollisions.MerkleDamgard.Closing

/-!
# After a few deletions every vertex has few ancestors

Let the runs make at most `N ^ (1 - y)` queries in all. Going back by one stage multiplies `y` by `1 + η`, and no run is left once
`y > 1`. So there are about `η / β` stages, and together they multiply the number of ancestors by a fixed power of `N ^ η`.

Ancestors are counted to depth `3 B`, where the paper has `B`, so that `MerkleDamgard/Closing.lean` can serve both this bound and the
one that reaches the cube root.
-/

noncomputable section
namespace ShortCollisions.MD.Short
open Real Fintype

variable {V Block : Type} [Fintype V] [Nonempty V] [Fintype Block] {S T B : ℕ} {N β η : ℝ}

/-- **The induction on the stages.** Each of `i` stages deletes about `z Λ³³` edges and multiplies the number of ancestors by `b⁷`. -/
theorem Regime.thinnable (reg : Regime N B β η) (hV : card V = N) (blocks : card Block ≤ card V ^ 2) (hT : 1 ≤ T)
    (birthday : 40 * (T : ℝ) ^ 2 ≤ N) {z : ℝ} (hz : 0 ≤ z) (i : ℕ) (stages : i * β ≤ 3 * η) {y : ℝ} (low : 44 * η ≤ y)
    (ends : 1 < (1 + η) ^ i * y) {r : ℕ} (sparse : r * T * N ^ y ≤ N) :
    Thinnable V Block r T (3 * B) (20 * lg N) (i * ((N ^ η) ^ 33 * (z + 3))) (((N ^ β) ^ 7) ^ i) (i * (2 * exp (-z))) := by
  have hN : 1 < N := by linarith [reg.large]
  have hN₀ : 0 < N := by linarith
  have hℓ := four_le_lg reg.large
  have hη : 0 < η := reg.pos.trans_le reg.le
  have wide (i : ℕ) : 1 ≤ ((N ^ β) ^ 7) ^ i := one_le_pow₀ (one_le_pow₀ (by linarith [reg.four_le_base]))
  have none {y : ℝ} {r : ℕ} (high : 1 < y) (sparse : r * T * N ^ y ≤ N) : r = 0 := Nat.eq_zero_of_not_pos fun pos => by
    have : N < N ^ y := (rpow_one N).ge.trans_lt (rpow_lt_rpow_of_exponent_lt hN high)
    have one : (1 : ℝ) ≤ r * T := by exact_mod_cast Nat.mul_pos pos hT
    nlinarith only [this, one, sparse, hN]
  induction i generalizing y r with
  | zero =>
    obtain rfl := none (by simpa using ends) sparse
    exact thinnable_zero (by positivity) (wide _) (by positivity)
  | succ i ih =>
    rcases lt_or_ge 1 y with high | high
    · obtain rfl := none high sparse
      exact thinnable_zero (by positivity) (wide _) (by positivity)
    push_cast at stages
    have ratio : 1 ≤ N ^ (η * y) := one_le_rpow hN.le (mul_nonneg hη.le (by linarith))
    -- The first `r' = r / N ^ (η y)` runs are old, and `i` stages are enough for them.
    obtain ⟨r', below, above⟩ : ∃ r' : ℕ, r' * N ^ (η * y) ≤ r ∧ r ≤ (r' + 1) * N ^ (η * y) :=
      ⟨⌊r / N ^ (η * y)⌋₊, (le_div_iff₀ (by linarith)).1 (Nat.floor_le (by positivity)),
        (div_le_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _).le⟩
    have old := ih (y := y + η * y) (r := r') (by linarith [reg.pos]) (by nlinarith only [low, hη])
      (by rw [pow_succ] at ends; linarith) (by
        calc _ = r' * N ^ (η * y) * T * N ^ y := by rw [rpow_add hN₀]; ring
          _ ≤ r * T * N ^ y := by gcongr
          _ ≤ N := sparse)
    -- One more stage adds the other runs.
    obtain ⟨n, k, bounds, cost⟩ := reg.exists_bounds (A := ((N ^ β) ^ 7) ^ i) hT birthday low high sparse (by positivity)
      (by rw [← pow_succ]; simp only [reg.rpow_pow]; exact reg.rpow_le (by push_cast; linarith)) hz
    subst hV
    exact (old.step (ν := 20 * lg (card V) * (card V : ℝ) ^ (η * y))
      (Nat.cast_le.1 ((le_mul_of_one_le_right (Nat.cast_nonneg r') ratio).trans below)) (wide i) bounds
      (by nlinarith only [hℓ, ratio]) (by nlinarith only [hℓ, above]) (by linarith) (Closing.card_edges_le blocks) z).mono
      (by push_cast; linarith) (pow_succ _ _).ge (by push_cast; linarith)

/-- **The ancestor lemma.** After `S Λ³⁸` edges have been deleted, no vertex has more than `Λ²¹` ancestors. -/
theorem Regime.few_ancestors (reg : Regime N B β η) (hV : card V = N) (blocks : card Block ≤ card V ^ 2) (hS : 1 ≤ S) (hT : 1 ≤ T)
    (birthday : 40 * (T : ℝ) ^ 2 ≤ N) (sparse : S * T * (N ^ η) ^ 44 ≤ N) :
    Overwhelmingly V Block S T fun H G =>
      ∃ X, count X ≤ S * (N ^ η) ^ 38 ∧ FewAncestors H (fun e => G e ∧ ¬X e) (3 * B) ((N ^ η) ^ 21) := by
  have large := reg.large
  have hℓ := four_le_lg large
  have hΛ := reg.four_le_scale
  have log_le := reg.log_le_scale
  have hβ := reg.pos
  have hη : 0 < η := hβ.trans_le reg.le
  have hS' : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have le_one : η ≤ 1 := (rpow_le_rpow_left_iff (by linarith : 1 < N)).1 <| (rpow_one N).symm ▸
    ((le_self_pow₀ (by linarith) (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos hS hT))).trans sparse
  -- After `I ≈ 2 η / β` stages no run is left.
  obtain ⟨I, many, few⟩ : ∃ I : ℕ, 2 * η / β ≤ I ∧ I * β ≤ 3 * η := ⟨_, Nat.le_ceil _, by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * η / β)).le hβ.le
    rw [add_mul, div_mul_cancel₀ _ hβ.ne'] at this
    linarith [reg.le]⟩
  have hI : I ≤ 3 * lg N := le_of_mul_le_mul_left (by linarith [reg.inv_le]) hβ
  have ends : 1 < (1 + η) ^ I * (44 * η) :=
    calc (1 : ℝ) < 2 / β * β := by rw [div_mul_cancel₀ _ hβ.ne']; exact one_lt_two
      _ ≤ _ := mul_le_mul (reg.stages.trans ((exp_le_exp.2 (by linear_combination η / 2 * many)).trans
          (exp_mul_div_two_le_one_add_pow hη.le (by linarith) I))) (by linarith [reg.le]) hβ.le (by positivity)
  have all := reg.thinnable hV blocks hT birthday (z := (7 * S : ℕ) * lg N) (by positivity) I few le_rfl ends (r := S)
    (by rwa [reg.rpow_pow, mul_comm η] at sparse)
  rw [show 20 * lg N = 20 * lg (card V) by rw [hV]] at all
  refine fun α runs => le_trans (Law.pr_mono _ fun H h => ⟨h.1.1, h.2⟩) (all.mono ?_ ?_ ?_ α runs)
  · -- The deletions.
    have : (7 * S : ℕ) * lg N + 3 ≤ 8 * S * N ^ η := by push_cast; nlinarith only [hS', log_le, hΛ]
    calc _ ≤ 3 * N ^ η * ((N ^ η) ^ 33 * (8 * S * N ^ η)) := by gcongr; linarith
      _ = S * (24 * (N ^ η) ^ 35) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [absorb hΛ 3 35 38, show 0 ≤ (N ^ η) ^ 35 by positivity]) (by linarith)
  · -- The ancestors.
    simp only [reg.rpow_pow]
    exact reg.rpow_le (by push_cast; linarith)
  · -- The probability of failure.
    have tail := Closing.exp_le_pow (V := V) (7 * S)
    rw [hV] at tail ⊢
    have hI : I ≤ N ^ 2 / 2 := by nlinarith only [hI, large, logb_two_le_self (by linarith : 0 ≤ N)]
    have tail := tail.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by omega : 5 * S + 2 ≤ _))
    calc _ ≤ N ^ 2 / 2 * (2 * N⁻¹ ^ (5 * S + 2)) := by gcongr
      _ = _ := by rw [pow_add]; field_simp

omit [Nonempty V] [Fintype Block] in
/-- A graph in which every vertex has few ancestors is tame. -/
theorem FewAncestors.tame {H : V × Block → V} {G : V × Block → Prop} {A : ℝ} (few : FewAncestors H G (3 * B) A) :
    Tame H G B T (fun _ => True) A (A * (2 * T * A)) where
  ancestors v := by simpa using few v
  closable G' sub w := by
    have ancestors (v : V) : count (Reaches H G' B · v) ≤ A := (count_mono fun _ h => (h.mono sub).of_le (by omega)).trans (few v)
    have hA : 0 ≤ A := (count_nonneg _).trans (few w)
    refine (count_le_mul (q := fun u => count (Reaches H G' (2 * B) u) ≤ 2 * T ∧ Reaches H G' B u w) (k := 2 * T * A)
      (r := fun u y => ∃ v, Reaches H G' B u v ∧ Reaches H G' B y v) (fun y ⟨u, small, h⟩ => ⟨u, ⟨small, h.1⟩, h.2⟩)
      fun u hu => ?_).trans (mul_le_mul_of_nonneg_right ((count_mono fun _ h => h.2).trans (ancestors w)) (by positivity))
    exact (count_le_mul (fun _ h => h) fun v _ => ancestors v).trans
      (mul_le_mul_of_nonneg_right ((count_mono fun _ h => h.of_le (by omega)).trans hu.1) hA)

end ShortCollisions.MD.Short
