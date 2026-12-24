import BeyondAlekhnovich.Shortening.Decoding
import BeyondAlekhnovich.Conventions.Assumption
import BeyondAlekhnovich.Conventions.Rules

/-!
# A generator of constant degree with a structured seed (Lemma 13.3)
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- There is an integer `q` with `q ^ M` between `n ^ e` and `n ^ (e + 1)`. -/
theorem exists_root (e : ℕ) {M : ℕ} (pos : 0 < M) :
    ∃ q : ℕ → ℕ, ∀ᶠ n in atTop, 0 < q n ∧ n ^ e ≤ q n ^ M ∧ q n ^ M ≤ n ^ (e + 1) := by
  refine ⟨fun n => 2 ^ (Nat.log (2 ^ M) (n ^ e) + 1), (eventually_ge_atTop (2 ^ M)).mono fun n large => ⟨by positivity, ?_⟩⟩
  have base : 1 < 2 ^ M := Nat.one_lt_two_pow pos.ne'
  show n ^ e ≤ (2 ^ _) ^ M ∧ (2 ^ _) ^ M ≤ _
  rw [← pow_mul, mul_comm, pow_mul]
  exact ⟨(Nat.lt_pow_succ_log_self base _).le, Nat.mul_le_mul (Nat.pow_log_le_self _ (Nat.pow_pos (by omega)).ne') large⟩

/-- A uniform string `s` looks uniform to someone who sees `N` encryptions of each of its bits. -/
theorem Hides.repeated_encryption {κ O : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, Fintype (O n)] [PolyCard κ] [PolyCard O] {N c : ℕ}
    {η : ℕ → ℝ} {q : ℕ → ℕ} (lpn : Hides (fun n => unif (κ n → O n × Fin N → F2)) fun n => bernoulliBits (O n × Fin N) (η n))
    (large : ∀ᶠ n in atTop, n ≤ q n ^ c)
    (rate : ∀ᶠ n in atTop, 0 ≤ η n ∧ Fintype.card (O n) * (2 ^ N * η n ^ ((N + 1) / 2)) ≤ 1 / 2) :
    CanLookUniform fun n (c : (κ n → O n × Fin N → F2) × (O n × Fin N → F2)) (s : O n → F2) =>
      ∃ key e, FewSpoiledVotes (q n) e ∧ c.2 = combine c.1 key + e + fun p => s p.1 := by
  have pad : CanLookUniform fun n (g : κ n → O n × Fin N → F2) (y : O n × Fin N → F2) =>
      ∃ key e, FewSpoiledVotes (q n) e ∧ y = combine g key + e := by
    refine .of_negligible lpn (Negligible.inv_two_pow.comp large) (rate.mono fun n rate => ?_)
    simp only [noisy, Law.pr_bind, Law.pr_map]
    exact Law.ex_le_const _ fun g => Law.ex_le_const _ fun key =>
      (Law.pr_mono _ fun e => mt fun few => ⟨key, e, few, rfl⟩).trans (pr_spoiled_le rate.1 rate.2 _)
  have message : CanLookUniform fun n (_ : F2) (_ : O n → F2) => True :=
    ⟨fun n => (Law.pure 0).prod (unif _), .of_indist (.refl _), .of_forall fun _ _ _ => trivial⟩
  have encrypted := message.encrypt pad
    (R := fun n (c : F2 × (κ n → O n × Fin N → F2) × (O n × Fin N → F2)) (s : O n → F2) =>
      ∃ (key : κ n → F2) (e : O n × Fin N → F2), FewSpoiledVotes (q n) e ∧ c.2.2 = combine c.2.1 key + e + fun p => s p.1)
    (.of_forall fun n _ s _ => ⟨fun p => s p.1, by rintro g _ ⟨key, e, few, rfl⟩; exact ⟨key, e, few, rfl⟩⟩)
  exact encrypted.map 1 (.of_forall fun n =>
    ⟨Prod.snd, .id, degLE_of_affine IsAffine.id.snd, Function.surjective_id, fun _ _ h => h⟩)

/-- **Lemma 13.3.** A string of `n ^ γ` bits can be a public polynomial of any degree `N` in a hidden seed, with
`n ^ O(γ + 1)` monomials. -/
theorem short_seed (hard : Assumption) : ∃ c : ℕ, ∀ γ N : ℕ, 0 < N → ∃ k : ℕ → ℕ, PolyBounded k ∧
    (∀ᶠ n in atTop, k n ^ N ≤ n ^ (c * (γ + 1))) ∧
    CanLookUniform fun n (M : (Fin N → Fin (k n)) → Fin (n ^ γ) → F2) (s : Fin (n ^ γ) → F2) => ∃ u, s = polynomial M u := by
  obtain ⟨σ, -, lpn⟩ := hard.lpn
  refine ⟨4 * σ + 9, fun γ N pos => ?_⟩
  -- At the noise rate `1 / q`, a vote is wrong with probability about `1 / n ^ (γ + 1)`.
  obtain ⟨q, root⟩ := exists_root (γ + 1) (M := (N + 1) / 2) (by omega)
  have large : ∀ᶠ n in atTop, n ≤ q n ^ ((N + 1) / 2) :=
    root.mono fun n h => (Nat.le_self_pow (Nat.succ_ne_zero γ) n).trans h.2.1
  obtain ⟨η, rate, lpn⟩ := lpn q _ large
  let k (n : ℕ) := q n ^ σ + q n * (N * q n) + 1
  have monomials : ∀ᶠ n in atTop, k n ^ N ≤ n ^ ((4 * σ + 9) * (γ + 1)) := by
    filter_upwards [root, eventually_gt_atTop ((N + 2) ^ N)] with n ⟨hq, _, small⟩ hn
    have length : k n ≤ (N + 2) * q n ^ (σ + 2) :=
      calc k n = q n ^ σ + N * q n ^ 2 + 1 := by simp only [k]; ring
        _ ≤ q n ^ (σ + 2) + N * q n ^ (σ + 2) + q n ^ (σ + 2) :=
          have le {i : ℕ} (h : i ≤ σ + 2) := Nat.pow_le_pow_right hq h
          Nat.add_le_add (Nat.add_le_add (le (by omega)) (Nat.mul_le_mul_left N (le (by omega)))) (Nat.pow_pos hq)
        _ = _ := by ring
    have power : q n ^ N ≤ (n ^ (γ + 1 + 1)) ^ 2 :=
      (Nat.pow_le_pow_right hq (by omega)).trans ((pow_mul _ ((N + 1) / 2) 2).trans_le (Nat.pow_le_pow_left small 2))
    calc k n ^ N ≤ ((N + 2) * q n ^ (σ + 2)) ^ N := Nat.pow_le_pow_left length N
      _ = (q n ^ N) ^ (σ + 2) * (N + 2) ^ N := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm, mul_comm N]
      _ ≤ ((n ^ (γ + 1 + 1)) ^ 2) ^ (σ + 2) * n := Nat.mul_le_mul (Nat.pow_le_pow_left power _) hn.le
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, ← pow_succ]
        exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn) (by nlinarith [Nat.zero_le (σ * γ), Nat.zero_le γ])
  have bounded : PolyBounded k :=
    polyBounded_iff_eventually.2 ⟨_, monomials.mono fun n => (Nat.le_self_pow pos.ne' _).trans⟩
  have := PolyCard.fin bounded
  have := PolyCard.fin (k := fun n => q n ^ σ) (bounded.mono fun n => by simp only [k]; omega)
  refine ⟨k, bounded, monomials,
    (Hides.repeated_encryption (O := fun n => Fin (n ^ γ)) (lpn fun n => Fin (n ^ γ) × Fin N) large ?_).map N ?_⟩
  · filter_upwards [root, eventually_gt_atTop (2 ^ N * 2)] with n ⟨hq, enough, _⟩ hn
    have : η n ^ ((N + 1) / 2) ≤ 1 / (q n : ℝ) ^ ((N + 1) / 2) :=
      (pow_le_pow_left₀ (rate n).1 (rate n).2 _).trans_eq (by rw [div_pow, one_pow])
    refine ⟨(rate n).1, ?_⟩
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, Fintype.card_fin, mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_left (n ^ γ) hn.le).trans enough
  · filter_upwards [root, eventually_gt_atTop 0] with n ⟨hq, enough, _⟩ hn
    obtain ⟨M, degree, decodes⟩ := exists_decoder (O := Fin (n ^ γ)) (κ := Fin (q n ^ σ)) (q := q n) (k := k n) pos
      ((Fintype.card_fin _).trans_le <|
        (Nat.pow_le_pow_right hn γ.le_succ).trans (enough.trans (Nat.pow_le_pow_right hq (by omega))))
        (by rw [Fintype.card_fin])
    refine ⟨M, .id, degree, Function.surjective_id, ?_⟩
    rintro c s ⟨key, e, few, h⟩
    have decoded := decodes c.1 key e s few
    rwa [← h] at decoded

end BeyondAlekhnovich
