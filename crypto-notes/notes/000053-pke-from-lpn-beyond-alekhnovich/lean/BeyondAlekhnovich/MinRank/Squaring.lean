import BeyondAlekhnovich.MinRank.Independent
import BeyondAlekhnovich.MinRank.Tiles

/-!
# Matrices that are only polynomially larger than their number (Lemma 17.2)

Proposition 10.4 may need the matrices to be extremely large compared with their number. So we use it only to square the
number of members, at ever larger values of the security parameter, and compose it with itself.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace BeyondAlekhnovich.MinRank
open Complexity Cryptography Filter Shared

/-- `Y` is a combination of the list `G` plus noise of width `w`. -/
def NearSpan {κ J R C : Type} [Fintype κ] [Fintype J] [Fintype R] [Fintype C] (w : ℝ) (G : κ → Fam J R C)
    (Y : Fam J R C) : Prop :=
  ∃ s E, Thin w E ∧ Y = combine G s + E

/-- With a secret of `n ^ a` bits and noise of width `w`, up to `n ^ d` matrices of side `n ^ m` can look uniform. -/
def ShortSecret (a d m : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ d' ≤ d, ∀ (J : Index d') (N : Index m), CanLookUniform fun n (G : Fin (n ^ a) → Fam (J n) (N n) (N n)) => NearSpan (w n) G

variable {a d m : ℕ} {w w' : ℕ → ℝ}

theorem ShortSecret.intro (J : Index d) (N : Index m)
    (h : CanLookUniform fun n (G : Fin (n ^ a) → Fam (J n) (N n) (N n)) => NearSpan (w n) G) : ShortSecret a d m w := by
  refine fun d' le J' N' => h.map 1 ((eventually_gt_atTop 0).mono fun n pos => ?_)
  obtain ⟨f⟩ : Nonempty (J' n ↪ J n) := Function.Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right pos le)
  have e := N'.equiv N rfl n
  refine ⟨fun G i => restrict f e e (G i), restrict f e e, degLE_of_affine (.pi fun i => .linearMap _ (.apply i)),
    restrict_surjective f.injective e.injective e.injective, ?_⟩
  rintro G _ ⟨s, E, thin, rfl⟩
  exact ⟨s, _, thin.restrict f e e (by simp) (by simp), by simp only [combine, map_add, map_sum, map_smul]⟩

theorem ShortSecret.mono (h : ShortSecret a d m w) {d' : ℕ} (fewer : d' ≤ d) (wider : ∀ᶠ n in atTop, w n ≤ w' n) :
    ShortSecret a d' m w' := fun _ le J N =>
  (h _ (le.trans fewer) J N).mono (wider.mono fun _ le _ _ ⟨s, E, thin, h⟩ => ⟨s, E, thin.mono le, h⟩)

theorem ThinNoiseHides.shortSecret (h : ThinNoiseHides (· ^ a) (· ^ d) (· ^ m) w) : ShortSecret a d m w := by
  obtain ⟨noise, hides, thin⟩ := h
  refine .intro (.digits d) (.digits m) ⟨_, hides.given, thin.mono fun n thin z hz => ?_⟩
  simp only [noisy, Law.mem_support_bind, Law.mem_support_map] at hz
  obtain ⟨G, -, s, -, E, hE, rfl⟩ := hz
  exact ⟨s, E, thin E hE, rfl⟩

/-- Step 3. The secrets of the tiles form a family with `n ^ k` members, and a pseudorandom family may be substituted
for it. -/
theorem ThinNoiseHides.compose {k h : ℕ} (outer : ThinNoiseHides (· ^ k) (· ^ d) (· ^ m) w) (hw : ∀ n, 0 ≤ w n)
    (inner : ShortSecret a k h w') : ShortSecret a d (m + h) fun n => w' n + n ^ 3 * w n := by
  obtain ⟨noise, hides, thin⟩ := outer
  have tiled := tiles (.digits k) (.digits d) (.digits m) h hw hides.given thin
  have substituted := tiled.subst (inner k le_rfl (.digits k) (box h)) (d := 1)
    (R := fun n (π : (Fin (n ^ k) → Fam (Fin (n ^ d)) (Fin (n ^ m)) (Fin (n ^ m))) ×
        (Fin (n ^ a) → Fam (Fin (n ^ k)) (Fin h → Fin n) (Fin h → Fin n))) =>
      NearSpan (w' n + n ^ 3 * w n) fun i => kron (fun j k => π.1 k j) (π.2 i))
    (fun _ T => kron fun j k => T k j)
    (fun n U => DegLE.bilin (d := 1) (e := 0) kron (degLE_of_affine (by fun_prop)) (.const U))
    (.of_forall fun n T Y ⟨U, F, thin, hY⟩ => ⟨U, F, hY, fun G U' ⟨s, E, thin', hU⟩ =>
      ⟨s, _, (thin'.kron fun j k => T k j).add thin, by simp only [hU, combine, map_add, map_sum, map_smul, add_assoc]⟩⟩)
  exact .intro (.digits d) ((Index.digits m).prod (box h)) <| substituted.map 2 <| .of_forall fun n =>
    ⟨fun π i => kron (fun j k => π.1 k j) (π.2 i), .id,
      degLE_pi.2 fun i => DegLE.bilin (d := 1) (e := 1) kron (degLE_of_affine (by fun_prop)) (degLE_of_affine (by fun_prop)),
      Function.surjective_id, fun _ _ h => h⟩

/-- **Lemma 17.2.** One length of secret serves for any number of matrices whose side is a fixed power of their
number. -/
theorem squaring (hard : Assumption) : ∃ a, ∃ κ ≥ 1, ∀ d m, 0 < d → κ * d ≤ m → ShortSecret a d m fun n => 1 / n := by
  obtain ⟨a, hides⟩ := independent_noise hard 5
  obtain ⟨m₀, hides⟩ := eventually_atTop.1 (hides (2 * (a + 1)))
  have doubling (i : ℕ) : ∀ m, 2 ^ (i + 1) * m₀ ≤ m →
      ShortSecret a (2 ^ (i + 1) * (a + 1)) m fun n => (i + 1) / (n : ℝ) ^ 2 := by
    induction i with
    | zero =>
      refine fun m large => (hides m (by omega)).shortSecret.mono le_rfl ((eventually_ge_atTop 1).mono fun n pos => ?_)
      rw [Nat.cast_zero, zero_add]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_le_pow_right pos (by omega))
    | succ i ih =>
      intro m large
      rw [pow_succ 2 (i + 1)] at large ⊢
      have pos : 0 < 2 ^ (i + 1) := by positivity
      generalize 2 ^ (i + 1) = e at *
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show e * m₀ ≤ m by linarith [Nat.zero_le (e * m₀)])
      have inner := (ih h (by linarith)).mono (Nat.mul_le_mul_left e a.le_succ) (.of_forall fun _ => le_rfl)
      refine (((hides m₀ le_rfl).at_power pos).compose (fun _ => by positivity) inner).mono (mul_assoc ..).le ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Nat.cast_succ, add_div _ 1 ((n : ℝ) ^ 2), add_div (_ + _) 1, add_div (i : ℝ) 1, add_le_add_iff_left, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_self_pow pos.ne' n) 5
  refine ⟨a, 2 * m₀ + 1, by omega, fun d m pos large => (doubling (Nat.log 2 d) m ?_).mono ?_ ?_⟩
  · have := Nat.mul_le_mul_right m₀ (Nat.pow_log_le_self 2 pos.ne')
    rw [pow_succ]
    linarith
  · exact (Nat.lt_pow_succ_log_self one_lt_two d).le.trans (Nat.le_mul_of_pos_right _ a.succ_pos)
  · filter_upwards [eventually_gt_atTop (Nat.log 2 d)] with n large
    have pos : 0 < n := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq]
    exact_mod_cast Nat.mul_le_mul_right n (Nat.succ_le_of_lt large)

end BeyondAlekhnovich.MinRank
