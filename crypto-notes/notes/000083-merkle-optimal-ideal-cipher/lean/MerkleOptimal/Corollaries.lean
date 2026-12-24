import MerkleOptimal.Main
import MerkleOptimal.LowerBound.Cipher
import MerkleOptimal.LowerBound.HashChain

/-!
# The remaining statements

Here the bounds are carried to the shared library's oracles, to a single permutation and to general losses. The file
also has the lower bounds for a cipher and for batches.
-/

namespace MerkleOptimal
open Finset Cryptography

/-! ## The usual oracles -/

/-- A random oracle with no points changes nothing. -/
theorem Relabeling.together_empty {Q R Q' R' : Type} {world : Law (Q → R)} {world' : Law (Q' → R')}
    (ρ : Relabeling world world') : Relabeling world (together (Law.pi (Empty.elim : Empty → Law Unit)) world') := by
  obtain ⟨Ω, μ, F, G, rfl, rfl, first, second⟩ := ρ
  refine ⟨_, (Law.pi (Empty.elim : Empty → Law Unit)).prod μ, fun s => F s.2, fun s => Sum.map s.1 (G s.2),
    congrArg (·.map F) (Law.prod_map_snd _ μ).symm, rfl, fun q => ?_, Sum.rec (·.elim) fun q => ?_⟩
  · obtain ⟨q', determines⟩ := first q
    exact ⟨.inr q', fun s t same => determines (Sum.inr.inj same)⟩
  · exact (second q).imp fun _ determines s t same => congrArg Sum.inr (determines same)

/-- With one set of blocks for all keys, `cipher` is the shared library's ideal cipher. -/
theorem relabeling_cipher (Key Block : Type) [Finite Key] [Finite Block] :
    Relabeling (idealCipher Key Block) (cipher fun _ : Key => Block) :=
  ⟨_, unif (Key → Equiv.Perm Block), _, _, rfl, rfl, fun q => ⟨⟨q.1, q.2⟩, fun _ _ => by simp⟩,
    fun q => ⟨(q.1, q.2), fun _ _ => by simp⟩⟩

theorem usual_ideal_cipher : Statements.UsualIdealCipher := by
  intro Key Block _ _ QA QB γ hA hB pos le_one
  exact (relabeling_cipher Key Block).together_empty.allBroken (ideal_ciphers _ _ _ _ _ QA QB γ hA hB pos le_one)

theorem usual_random_oracle : Statements.UsualRandomOracle := by
  intro X Y _ _ _
  rw [randomOracle, unif_fun]
  exact random_oracles X Y _

theorem barak_mahmoody : Statements.BarakMahmoody := by
  intro X Y _ _ answer QA QB δ hA hB pos le_one
  refine (random_oracles X Y answer QA QB δ hA hB pos le_one).mono ?_
  have square : δ ^ 2 ≤ δ := by nlinarith
  gcongr
  norm_num

/-- The same oracle beside both changes nothing. -/
theorem Relabeling.beside {Q R Q' R' Q₀ R₀ : Type} {world : Law (Q → R)} {world' : Law (Q' → R')}
    (ρ : Relabeling world world') (other : Law (Q₀ → R₀)) :
    Relabeling (together other world) (together other world') := by
  obtain ⟨Ω, μ, F, G, rfl, rfl, first, second⟩ := ρ
  have both {Q R Q' R' : Type} {F : Ω → Q → R} {G : Ω → Q' → R'} (h : DeterminedBy F G) :
      DeterminedBy (fun s : (Q₀ → R₀) × Ω => Sum.map s.1 (F s.2)) fun s => Sum.map s.1 (G s.2) := by
    rintro (q | q)
    · exact ⟨.inl q, fun s t same => congrArg Sum.inl (Sum.inl.inj same)⟩
    · obtain ⟨q', determines⟩ := h q
      exact ⟨.inr q', fun s t same => congrArg Sum.inr (determines (Sum.inr.inj same))⟩
  exact ⟨_, other.prod μ, _, _, rfl, rfl, both first, both second⟩

/-- A single permutation is a family with one key. -/
theorem relabeling_one_key (Block : Type) [Finite Block] :
    Relabeling (law fun (π : Equiv.Perm Block) x => π x) (forwardOnly fun _ : Unit => Block) :=
  ⟨_, unif (Unit → Equiv.Perm Block), fun π x => π () x, _,
    (law_comp (law_apply (K := fun _ => Equiv.Perm Block) ()) _).symm, rfl,
    fun x => ⟨⟨(), x⟩, fun _ _ => by simp⟩, fun q => ⟨q.2, fun _ _ => by simp⟩⟩

/-- A single permutation is large, or Eve reads all of it first. -/
theorem one_permutation_of_any_size : Statements.OnePermutationOfAnySize := by
  intro X Y _ _ answer Block _ QA QB γ hA hB pos le_one
  refine ((relabeling_one_key Block).beside _).allBroken ?_
  obtain large | small := le_total (32 * QA * QB / γ) (Nat.card Block)
  · exact (large_permutations _ _ _ _ _ QA QB γ hA hB pos le_one fun _ => large).mono (by gcongr; norm_num)
  · refine (attack_on_permutations _ _ hA hB pos le_one univ (by simp)).mono ?_
    simp only [univ_unique, sum_singleton, div_eq_mul_inv] at small ⊢
    linarith

/-- Without a random oracle, nothing is left to ask once she has read all of it. -/
theorem one_way_permutation : Statements.OneWayPermutation := by
  intro Block _ QA QB γ hA hB pos le_one
  have := Fintype.ofFinite Block
  have same := relabeling_one_key Block
  obtain large | small := le_total (32 * QA * QB / γ) (Nat.card Block)
  · exact same.together_empty.allBroken (large_permutations _ _ _ _ _ QA QB γ hA hB pos le_one fun _ => large)
  · refine (same.together_empty.allBroken (attack_on_permutations _ _ hA hB pos le_one univ (by simp))).read_all.mono ?_
    rw [← Nat.card_eq_fintype_card]
    exact small.trans (by gcongr; norm_num)

/-! ## Lower bounds -/

theorem lower_bound_for_ciphers : Statements.LowerBoundForCiphers := by
  intro QA QB j γ hA hB hj hγ
  obtain ⟨X, Y, _, _, _, unbroken⟩ := lower_bound QA QB j γ hA hB hj hγ
  exact ⟨X, Y, _, _, unbroken.idealCipher⟩

theorem tight_for_small_loss : Statements.TightForSmallLoss := by
  intro QA QB γ hA hB pos small
  obtain ⟨j, four, below, above⟩ : ∃ j : ℕ, 4 ≤ j ∧ j ≤ 1 / (5 * γ) ∧ 1 / (5 * γ) < j + 1 :=
    ⟨_, Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by push_cast; linarith)), Nat.floor_le (by positivity),
      Nat.lt_floor_add_one _⟩
  have four' : (4 : ℝ) ≤ j := mod_cast four
  rw [le_div_iff₀ (by positivity)] at below
  rw [div_lt_iff₀ (by positivity)] at above
  obtain ⟨X, Y, _, _, _, unbroken⟩ := lower_bound QA QB j _ hA hB four rfl
  have smaller : γ ≤ 1 / (5 * j) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have close : 20 * (1 / (5 * j)) ≤ 25 * γ := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left four' pos.le]
  have unbroken := unbroken.mono smaller (div_le_div_of_nonneg_left (by positivity) (by positivity) close)
  exact ⟨⟨X, Y, _, _, _, unbroken⟩, X, Y, _, _, unbroken.idealCipher⟩

theorem batches_are_needed : Statements.BatchesAreNeeded := by
  classical
  rintro X _ _ (_ | b) batches q fewer large broken
  · omega
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at large
  exact hash_chain (b := b) (q := q) (by nlinarith)
    (broken.mono le_rfl (Nat.cast_le.2 (Nat.le_of_lt_succ fewer)) le_rfl)

/-! ## Batches, for any loss -/

/-- Take `L = ⌈11 / γ⌉`, and about as few scales as are allowed. -/
theorem exists_scales {Q : ℕ} {γ : ℝ} (two : 2 ≤ Q) (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∃ L k : ℕ, 1 ≤ L ∧ 4 * Q * L ≤ 2 ^ k ∧ 11 / L ≤ γ ∧ L ≤ 12 / γ ∧ k ≤ 16 * Real.log (Q / γ) := by
  obtain ⟨L, low, high⟩ : ∃ L : ℕ, 11 / γ ≤ L ∧ L < 11 / γ + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have Lpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) low
  have hL : 0 < L := Nat.cast_pos.1 Lpos
  have high : L ≤ 12 / γ := high.le.trans ((add_le_add le_rfl ((one_le_div pos).2 le_one)).trans_eq (by ring))
  obtain ⟨k, enough, few⟩ : ∃ k, 4 * Q * L ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * Q * L * 2 :=
    ⟨_, Nat.lt_log2_self.le, Nat.mul_le_mul_right 2 (Nat.log2_self_le (Nat.mul_pos (by omega) hL).ne')⟩
  refine ⟨L, k, hL, enough, (div_le_iff₀' Lpos).2 ((div_le_iff₀ pos).1 low), high, ?_⟩
  have ratio : 2 ≤ Q / γ := le_trans (mod_cast two) (le_div_self (Nat.cast_nonneg Q) pos le_one)
  have power : 2 ^ k ≤ 2 ^ 7 * (Q / γ) :=
    calc (2 : ℝ) ^ k ≤ 4 * Q * L * 2 := mod_cast few
      _ ≤ 4 * Q * (12 / γ) * 2 := by gcongr
      _ = 96 * (Q / γ) := by ring
      _ ≤ _ := by linarith
  have logs := Real.log_le_log (by positivity) power
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at logs
  have half : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast at logs
  linarith [Real.log_le_log two_pos ratio, mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) k)]

theorem few_batches_for_any_loss : Statements.FewBatchesForAnyLoss := by
  refine ⟨672 * 16 * 12 ^ 2, fun X Y _ _ answer Key _ Block _ QA QB γ hA hB pos le_one => ?_⟩
  obtain ⟨L, k, hL, enough, loss, smallL, smallk⟩ := exists_scales (Nat.add_le_add hA hB) pos le_one
  rw [Nat.cast_add] at smallk
  have batches {c : ℝ} (le : c ≤ 672 * 16 * 12) : c * (QA + QB) * L ≤ 672 * 16 * 12 ^ 2 * (QA + QB) / γ :=
    calc _ ≤ 672 * 16 * 12 * (QA + QB) * (12 / γ) := by gcongr
      _ = _ := by ring
  have queries {c : ℝ} (le : c ≤ 672) :
      c * k * L ^ 2 * QA * QB ≤ 672 * 16 * 12 ^ 2 * QA * QB * Real.log ((QA + QB) / γ) / γ ^ 2 :=
    calc _ ≤ 672 * k * (12 / γ) ^ 2 * QA * QB := by gcongr
      _ ≤ 672 * (16 * Real.log ((QA + QB) / γ)) * (12 / γ) ^ 2 * QA * QB := by gcongr
      _ = _ := by ring
  exact ⟨(few_batches X Y answer QA QB L k hA hB hL ((Nat.mul_le_mul_right L (by omega)).trans enough)).mono loss
      (batches (by norm_num)) (queries (by norm_num)),
    (few_batches_for_ciphers X Y answer Key Block QA QB L k hA hB hL enough).mono loss
      (batches (by norm_num)) (queries le_rfl)⟩

end MerkleOptimal
