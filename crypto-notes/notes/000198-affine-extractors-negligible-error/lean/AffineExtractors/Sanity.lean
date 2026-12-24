import AffineExtractors.Parameters
import AffineExtractors.Pattern

/-!
# The definitions mean what they should

The hypotheses of the theorems can be met. Being an affine extractor is what one would get by counting points in
Mathlib's affine subspaces. It is a real demand, and so are the other properties that the theorems assert.
-/

namespace AffineExtractors

open Filter Module Real

variable {n m k : ℕ} {ε : ℝ}

/-- The range of dimensions in Theorem 1.2 is not empty for any `n ≥ 2¹⁰⁰⁰`: it contains `n`. -/
theorem range_nonempty (hn : 2 ^ 1000 ≤ n) : logb 2 n ^ 100 ≤ n := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 ((Nat.two_pow_pos _).trans_le hn)
  have large : (1000 : ℕ) ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two pos, rpow_natCast]
    exact_mod_cast hn
  have root : logb 2 n ≤ 2 ^ (logb 2 n / 100) := by
    generalize logb 2 n = l at large
    have : (2 : ℝ) ^ (l / 100) = 2 ^ 10 * exp (log 2 * (l / 100 - 10)) := by
      rw [← rpow_def_of_pos two_pos, ← rpow_natCast, ← rpow_add two_pos]
      norm_num
    push_cast at large
    nlinarith [add_one_le_exp (log 2 * (l / 100 - 10)), log_two_gt_d9]
  calc _ ≤ ((2 : ℝ) ^ (logb 2 n / 100)) ^ 100 := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans large) root _
    _ = n := by
        rw [← rpow_natCast, ← rpow_mul zero_le_two, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
          rpow_logb two_pos (by norm_num) pos]

/-- Nor is the range of Theorem 9.1. -/
theorem polylog_range_nonempty (hn : 2 ^ 1000 ≤ n) :
    ∃ L : ℕ, (∃ l, L = 2 ^ l) ∧ 8 * chi n ≤ L ∧ (8 * L * chi n) ^ 28 ≤ n :=
  have fits := binSize_fits hn (range_nonempty hn)
  ⟨binSize n n, ⟨_, rfl⟩, fits.1, fits.2.1⟩

/-- Theorem 8.5 allows any given number of output bits at dimension `n ^ 0.9`, whatever its constant `c` is. -/
theorem directional_range_nonempty {c : ℝ} (pos : 0 < c) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ^ (0.9 : ℝ) ≤ k → m ≤ c * n * (k / n : ℝ) ^ (9.65 : ℝ) := by
  have grows := ((tendsto_rpow_atTop (y := 0.035) (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop pos
  filter_upwards [grows.eventually_ge_atTop m, eventually_gt_atTop 0] with n many hn k hk
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have exponent : (n : ℝ) ^ (0.035 : ℝ) = n * ((n : ℝ) ^ (0.9 : ℝ) / n) ^ (9.65 : ℝ) := by
    rw [← rpow_sub_one hn.ne', ← rpow_mul hn.le, mul_comm (n : ℝ), ← rpow_add_one hn.ne']
    norm_num
  refine many.trans ?_
  rw [Function.comp, exponent, ← mul_assoc]
  gcongr

/-- The range of Theorem A.1 is not empty for any `n ≥ 2¹¹⁰⁰⁰⁰`. -/
theorem recursive_range_nonempty (hn : 2 ^ 110000 ≤ n) :
    ∃ m : ℕ, chi n ∣ m ∧ (2 : ℝ) ^ (2 * √(logb 2 n * logb 2 (logb 2 n))) ≤ m ∧ m ^ 40 ≤ n := by
  have n_pos : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have long := Nat.le_log_of_pow_le one_lt_two hn
  clear hn
  -- Take the largest multiple of `χ` up to `2 ^ ⌊log n / 40⌋`.
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 n / 40 = j + 1 := ⟨Nat.log 2 n / 40 - 1, by omega⟩
  have upper : Nat.clog 2 n ≤ Nat.log 2 n + 1 := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two n).le
  have lower := Nat.log_le_clog 2 n
  have small : chi n ≤ 2 ^ j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 10 := ⟨j - 10, by omega⟩
    have := i.lt_two_pow_self
    rw [chi, pow_add]
    omega
  have := Nat.div_add_mod (2 ^ (j + 1)) (chi n)
  have := Nat.mod_lt (2 ^ (j + 1)) (show 0 < chi n by unfold chi; omega)
  refine ⟨chi n * (2 ^ (j + 1) / chi n), Nat.dvd_mul_right .., ?_, ?_⟩
  · refine le_trans ?_ (Nat.cast_le.2 (show 2 ^ j ≤ _ by omega))
    rw [Nat.cast_pow, Nat.cast_two, ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    have floor : ⌊logb 2 n⌋₊ = Nat.log 2 n := by exact_mod_cast natFloor_logb_natCast 2 n
    have pos : 0 ≤ logb 2 n := logb_nonneg one_lt_two (Nat.one_le_cast.2 n_pos)
    have lt := Nat.lt_floor_add_one (logb 2 n)
    have le := Nat.floor_le pos
    have : (Nat.log 2 n + 1 : ℝ) ≤ 40 * j + 80 := by exact_mod_cast (by omega : Nat.log 2 n + 1 ≤ 40 * j + 80)
    have : (110000 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast long
    rw [floor] at lt le
    generalize logb 2 n = a at *
    have a_pos : 0 < a := by linarith
    have tangent : log a ≤ 17 * log 2 + a / 2 ^ 17 - 1 := by
      have := log_le_sub_one_of_pos (show 0 < a / 2 ^ 17 by positivity)
      rw [log_div a_pos.ne' (by positivity), log_pow] at this
      push_cast at this
      linarith
    have : (161 / 2) ^ 2 * logb 2 a ≤ a := by
      rw [logb, ← mul_div_assoc, div_le_iff₀ (log_pos one_lt_two)]
      nlinarith [log_two_gt_d9, log_two_lt_d9]
    have : √(a * logb 2 a) ≤ a / (161 / 2) := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith
  · calc _ ≤ (2 ^ (j + 1)) ^ 40 := Nat.pow_le_pow_left (Nat.mul_div_le _ _) _
      _ ≤ n := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 n_pos.ne')

/-- Theorem 8.2 has admissible parameters for every `T`, with as many copies as one likes. -/
theorem admissible_nonempty {T R : ℕ} (hT : 3 ≤ T) (hR : 7 * T * (T + 1) ≤ R) (s : ℕ) :
    ∃ n, Admissible n T R ∧ s < copies n T R := by
  obtain ⟨n, large, prime⟩ := Nat.exists_infinite_primes ((s + 1) * (3 * T * leaves R) * (R + 12))
  have many : s + 1 ≤ copies n T R := by
    rwa [copies, Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (leaves_pos R)), Nat.le_div_iff_mul_le (by omega)]
  exact ⟨n, .of_prime prime hT hR (by omega), many⟩

/-- There are sources of every dimension up to `n`. -/
theorem exists_subspace (le : k ≤ n) : ∃ U : Submodule 𝔽₂ (BitString n), finrank 𝔽₂ U = k :=
  (Submodule.exists_le_finrank_eq ⊤ (by simpa using le)).imp fun _ => And.right

/-- There is a field with `2 ^ n` elements for every positive `n`. -/
theorem binaryField_nonempty (pos : 0 < n) : Nonempty (BinaryField n) :=
  ⟨⟨GaloisField 2 n, (finBasisOfFinrankEq 𝔽₂ _ (GaloisField.finrank 2 pos.ne')).equivFun.symm⟩⟩

/-- Definition 1.1 by counting: on every large affine subspace, each set of outputs gets its fair share of the points,
up to `ε`. -/
theorem isAffineExtractor_iff_card {AExt : BitString n → BitString m} :
    IsAffineExtractor k ε AExt ↔
      ∀ S : AffineSubspace 𝔽₂ (BitString n), S ≠ ⊥ → k ≤ finrank 𝔽₂ S.direction → ∀ E : Set (BitString m),
        |(Nat.card {x : S // AExt x ∈ E} / Nat.card S - Nat.card E / 2 ^ m : ℝ)| ≤ ε := by
  have count {S : AffineSubspace 𝔽₂ (BitString n)} {x₀} (mem : x₀ ∈ S) (E : Set (BitString m)) :
      ((affineSource x₀ S.direction).map AExt).pr (· ∈ E) - (unif (BitString m)).pr (· ∈ E) =
        Nat.card {x : S // AExt x ∈ E} / Nat.card S - Nat.card E / 2 ^ m := by
    have : Nonempty S := ⟨x₀, mem⟩
    let shift : S.direction ≃ S := .vaddConst ⟨x₀, mem⟩
    have hits : {u : S.direction // AExt (x₀ + u.val) ∈ E} ≃ {x : S // AExt x ∈ E} :=
      shift.subtypeEquiv fun u => by rw [add_comm]; rfl
    rw [Law.pr_map, affineSource, pr_law, pr_unif', pr_unif', Nat.card_congr shift, Nat.card_congr hits,
      Nat.card_eq_fintype_card (α := BitString m), card_bitString, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun h S nonempty large E => ?_, fun h x₀ U large E => ?_⟩
  · obtain ⟨x₀, mem⟩ := S.nonempty_iff_ne_bot.2 nonempty
    exact count mem E ▸ h x₀ _ large (· ∈ E)
  · obtain ⟨S, mem, rfl⟩ : ∃ S : AffineSubspace 𝔽₂ (BitString n), x₀ ∈ S ∧ S.direction = U :=
      ⟨.mk' x₀ U, AffineSubspace.self_mem_mk' .., AffineSubspace.direction_mk' ..⟩
    exact (congrArg abs (count mem {y | E y})).trans_le (h S (S.nonempty_iff_ne_bot.1 ⟨x₀, mem⟩) large _)

/-- No parity is an affine extractor, even for dimension `n - 1`: the adversary asks for that very parity. -/
theorem parity_is_no_extractor (A : BitString n →ₗ[𝔽₂] BitString 1) (h : IsAffineExtractor (n - 1) ε A) :
    1 / 2 ≤ ε := by
  have large : n - 1 ≤ finrank 𝔽₂ (⊤ ⊓ LinearMap.ker A : Submodule 𝔽₂ _) :=
    Nat.sub_le_of_le_add (le_trans (by simp) (finrank_le_finrank_inf_ker_add A ⊤))
  have close := (h 0 _ large).pr_le (· = 0)
  rw [Law.pr_map, affineSource, pr_law, Law.pr_eq_one _ fun u => by rw [zero_add]; exact u.2.2, pr_unif_eq,
    card_bitString] at close
  norm_num at close
  linarith

/-- An extractor cannot output more bits than the dimension, so `0.9 k` is most of what is possible. -/
theorem output_le_dimension {AExt : BitString n → BitString m} (h : IsAffineExtractor k ε AExt) (le : k ≤ n)
    (small : ε < 1 / 2) : m ≤ k := by
  obtain ⟨U, dim⟩ := exists_subspace le
  let _ := Fintype.ofFinite U
  let outputs := Finset.univ.image fun u : U => AExt (0 + u.val)
  have close := (h 0 U dim.ge).pr_le (· ∈ outputs)
  rw [Law.pr_map, affineSource, pr_law, Law.pr_eq_one _ fun u => Finset.mem_image_of_mem _ (Finset.mem_univ u),
    pr_unif_mem, card_bitString] at close
  by_contra! more
  have few : outputs.card * 2 ≤ 2 ^ m :=
    calc _ ≤ Fintype.card U * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
      _ = 2 ^ (k + 1) := by rw [card_eq_pow_finrank (K := 𝔽₂), ZMod.card, ← dim, pow_succ]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos more
  have : (outputs.card / (2 ^ m : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos, one_mul]
    exact_mod_cast few
  linarith

/-- A directional extractor is an extractor. -/
theorem IsDirectionalExtractor.isAffineExtractor {AExt : BitString n → BitString m} (pos : 0 < n)
    (h : IsDirectionalExtractor k ε AExt) : IsAffineExtractor k ε AExt := fun x₀ U large => by
  have := Close.map (h x₀ U large 1 fun h => one_ne_zero (congrFun h ⟨0, pos⟩)) Prod.fst
  rwa [Law.map_map, Law.prod_map_fst] at this

/-- It is more than that. If a derivative is affine, as it is for every quadratic map, then the output at `x + d` gives
away the output at `x` on a subspace of dimension `n - m`. -/
theorem affine_derivative_is_not_directional {AExt : BitString n → BitString m} {d : BitString n} (ne : d ≠ 0)
    (A : BitString n →ₗ[𝔽₂] BitString m) (c : BitString m) (derivative : ∀ x, AExt x = AExt (x + d) + A x + c)
    (h : IsDirectionalExtractor (n - m) ε AExt) : 1 - 1 / 2 ^ m ≤ ε := by
  have large : n - m ≤ finrank 𝔽₂ (⊤ ⊓ LinearMap.ker A : Submodule 𝔽₂ _) :=
    Nat.sub_le_of_le_add (le_trans (by simp) (finrank_le_finrank_inf_ker_add A ⊤))
  have close := Close.pr_le (h 0 _ large d ne) fun p => p.1 = p.2 + c
  rw [Law.pr_map, Law.pr_prod', affineSource, pr_law,
    Law.pr_eq_one _ fun u => by rw [derivative, zero_add, show A u.val = 0 from u.2.2, add_zero]] at close
  simp only [pr_unif_eq, Law.ex_const, card_bitString, Nat.cast_pow, Nat.cast_ofNat] at close
  linarith

/-- No function is uncorrelated with its own degree. -/
theorem Uncorrelated.one_le {X : Law (BitString n)} {d : ℕ} {f : BitString n → 𝔽₂} (h : Uncorrelated X d ε f)
    (low : HasDegreeLE f d) : 1 ≤ ε := by
  simpa [bias, CharTwo.add_self_eq_zero] using h f low

/-- So the degree `2R + 2` in Theorem 8.2 cannot be raised. -/
theorem degree_cannot_be_raised {T R : ℕ} (𝕃 : BinaryField n) (α : 𝕃) (pos : 0 < R) {X : Law (BitString n)}
    (h : Uncorrelated X (2 * R + 3) ε (𝕃.traceP T R α)) : 1 ≤ ε := by
  let bit : BitString n →ₗ[𝔽₂] BitString 1 :=
    .pi fun _ => Algebra.trace 𝔽₂ 𝕃 ∘ₗ LinearMap.mulLeft 𝔽₂ α ∘ₗ 𝕃.ofBits.toLinearMap
  exact h.one_le ((𝕃.degree_bitsP (T := T) pos bit 0).congr fun x => by
    simp [bit, BinaryField.bitsP, BinaryField.traceP])

open Complexity in
/-- An explicit family runs in time polynomial in `n`, since the code of its input is short. -/
theorem Explicit.time_le {m : ℕ → ℕ → ℕ} {AExt : ∀ n k, BitString n → BitString (m n k)} (h : Explicit AExt) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n k x, k ≤ n →
      M.Outputs (encode (⟨n, k, x⟩ : Σ n, ℕ × BitString n)) (encode (AExt n k x)) ((n + 2) ^ c) := by
  obtain ⟨M, c, computes⟩ := h
  refine ⟨M, 3 * c, fun n k x le => (computes ⟨n, k, x⟩).mono ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  have length : (allOf (Fin n)).length = n := by
    simp only [allOf, sorted, Finset.length_sort]
    convert Finset.card_fin n
  have string : (enc x).size ≤ n * (2 * n + 4 + 1) + 1 := by
    have := size_enc_list_le (l := (allOf (Fin n)).map fun i => (⟨i, x i⟩ : Σ _ : Fin n, 𝔽₂)) (k := 2 * n + 4)
      (List.forall_mem_map.2 fun i _ => by
        change (enc i.val).size + (enc (x i).val).size + 1 ≤ _
        have := (x i).val_lt
        rw [size_enc_nat, size_enc_nat]
        omega)
    rwa [List.length_map, length] at this
  rw [codeLength_eq]
  change (enc n).size + ((enc k).size + (enc x).size + 1) + 1 + 1 ≤ _
  rw [size_enc_nat, size_enc_nat]
  nlinarith [Nat.zero_le (n ^ 3)]

open Complexity in
/-- An explicit family takes no advice: even one bit for each length, the same for all inputs, can be out of reach. -/
theorem exists_not_explicit : ∃ b : ℕ → 𝔽₂, ¬Explicit (Param := Unit) (m := fun _ _ => 1) fun n _ _ _ => b n := by
  classical
  have : Countable Move :=
    Function.Injective.countable (f := Move.offset) (by rintro (_ | _ | _) (_ | _ | _) <;> simp [Move.offset])
  have (s t : ℕ) : Countable (TuringMachine.Action s t) :=
    Function.Injective.countable (f := fun a => (a.next, a.inputMove, a.write, a.move, a.print))
      (by rintro ⟨⟩ ⟨⟩; simp)
  have : Countable TuringMachine :=
    Function.Surjective.countable
      (f := fun M : Σ s t, Fin s × (Fin s → Option Bool → (Fin t → Option Bool) → TuringMachine.Action s t) =>
        ⟨M.1, M.2.1, M.2.2.1, M.2.2.2⟩)
      fun M => ⟨⟨M.states, M.tapes, M.start, M.action⟩, rfl⟩
  -- List the machines, and disagree with machine number `n` at length `n`.
  obtain ⟨machine, onto⟩ := exists_surjective_nat (Option TuringMachine)
  let SaysZero (n : ℕ) : Prop := ∃ M t, machine n = some M ∧
    M.Outputs (encode (⟨n, (), 0⟩ : Σ n, Unit × BitString n)) (encode fun _ : Fin 1 => (0 : 𝔽₂)) t
  refine ⟨fun n => if SaysZero n then 1 else 0, fun ⟨M, _, computes⟩ => ?_⟩
  obtain ⟨n, hn⟩ := onto (some M)
  have output := computes ⟨n, (), 0⟩
  by_cases h : SaysZero n
  · simp only [h, ite_true] at output
    obtain ⟨M', t, eq, zero⟩ := h
    obtain rfl : M = M' := Option.some.inj (hn.symm.trans eq)
    exact one_ne_zero (congrFun (encode_injective (output.unique zero)) 0)
  · simp only [h, ite_false] at output
    exact h ⟨M, _, hn, output⟩

end AffineExtractors
