import SumsOfProducts.Main
import SumsOfProducts.Remarks.MostFunctions
import SumsOfProducts.Remarks.TwoBlocks
import SumsOfProducts.Remarks.Foreheads
import Shared.Complexity.Boolean.Depth

/-!
# Tests of the definitions

The statements already show that the models can compute: equality is shallow, shallow functions are layered and have
protocols, and the factors of the normal form have branching programs. The tests here show that the models cannot cheat.
-/

noncomputable section

namespace SumsOfProducts

open Filter Real

/-- Without the bound on the depth, Theorem 1.3 is false for every `c` and `ε`. -/
theorem depth_is_needed (c : ℕ) {ε : ℝ} (ε_pos : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ T : ℕ, logb 2 n ^ c ≤ T ∧ ∃ f : BoolFun (Fin n), ¬ IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) f := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ε_pos
  filter_upwards [eventually_log_pow_le ((c + 1) * (k + 1)), eventually_log_pow_le (c + c + 1),
    eventually_ge_atTop (2 ^ 5)] with n root square large
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have six : 6 ≤ Nat.log 2 n + 1 := Nat.succ_le_succ (Nat.le_log_of_pow_le (by omega) large)
  refine ⟨(Nat.log 2 n + 1) ^ c, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (logb_natCast_nonneg one_le_two n) (logb_lt_natLog_two_add_one n).le c
  rw [pow_mul, pow_succ _ c] at root
  rw [pow_succ, pow_add] at square
  have T_pos : 0 < (Nat.log 2 n + 1) ^ c := by positivity
  generalize (Nat.log 2 n + 1) ^ c = T at *
  have T_pos' : (0 : ℝ) < T := Nat.cast_pos.2 T_pos
  have saving : (T * 2 : ℕ) ≤ (n : ℝ) ^ ε :=
    ((le_rpow_div_iff (a := 1) k.succ_ne_zero).2 (by rw [pow_one]; exact root.trans' (by gcongr; omega))).trans
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) (by simpa using hk.le))
  have half : (n : ℝ) ^ (1 - ε) * (T * 2 : ℕ) ≤ n :=
    (mul_le_mul_of_nonneg_left saving (rpow_nonneg n_pos.le _)).trans (by simp [← rpow_add n_pos])
  have room : (n + (T + 1) * (T * 2) : ℕ) ≤ ((n / T * (T * 2) : ℕ) : ℝ) :=
    Nat.cast_le.2 (by nlinarith [Nat.div_add_mod n T, Nat.mod_lt n T_pos, Nat.mul_le_mul_left (T * T) six])
  have few := few_functions_are_shorter_sums n T ((n : ℝ) ^ (1 - ε)) <| by
    generalize n / T = q at room ⊢
    push_cast at half room
    have : (n : ℝ) ^ (1 - ε) + (T + 1) ≤ q := le_of_mul_le_mul_right (by linarith) (mul_pos T_pos' two_pos)
    linarith [logb_two_le_self T_pos'.le]
  by_contra! all
  rw [Set.eq_univ_of_forall (s := {f : BoolFun (Fin n) | IsSumOfProducts T ((n : ℝ) ^ (1 - ε)) f})
    all, Set.ncard_univ] at few
  have : 2 ^ 2 ^ (n - 1) < 2 ^ 2 ^ n := Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))
  exact this.not_ge (by simpa using few)

/-- A player in a protocol cannot look at their own forehead: two players need `m` bits to compare their strings. -/
theorem equality_needs_all_bits {m : ℕ} {Λ : ℝ} (h : HasProtocol (fun i => foreheadView (halves m i)) Λ (equality m)) :
    m ≤ Λ :=
  have ⟨N, h, few, ignores, sum, _⟩ := protocols_give_sums _ _ _ _ _ h
  equality_has_full_rank ⟨N, h, few, ignores, sum⟩

/-- With the nodes `0, …, 3`, the path sum is the sum over the four increasing paths. -/
theorem pathSum_three {R : Type} [CommRing R] (a : ℕ → ℕ → R) :
    pathSum a 3 = a 0 3 + a 0 1 * a 1 3 + a 0 2 * a 2 3 + a 0 1 * a 1 2 * a 2 3 := by
  have step (v) : pathSum a (v + 1) = ∑ u ∈ Finset.range (v + 1), pathSum a u * a u (v + 1) := by
    rw [pathSum, Finset.sum_range]
  have start : pathSum a 0 = 1 := by rw [pathSum]
  have one := step 0
  have two := step 1
  have three := step 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd] at one two three
  rw [three, two, one, start]
  ring

/-! ## Circuits -/

/-- A formula is a circuit of the same depth. With `onBits_mem_ofDepth`, the two notions of depth agree. -/
theorem Formula.inDepth {X : Type} (φ : Formula X) :
    Complexity.InDepth (fun x => φ.eval (fun i => if x i then 1 else 0) = 1) φ.depth := by
  have bit : ∀ b : 𝔽₂, (if decide (b = 1) then 1 else 0) = b := by decide
  induction φ with
  | var i => exact (Complexity.InDepth.input i).congr fun x => by rw [eval]; cases x i <;> decide
  | const b => exact (Complexity.InDepth.const (b = 1)).congr fun x => by rw [eval]
  | gate op φ ψ left right =>
    exact (Complexity.InDepth.op (fun u v => op (if u then 1 else 0) (if v then 1 else 0) = 1)
      (left.mono (le_max_left _ _)) (right.mono (le_max_right _ _))).congr fun x => by rw [eval, bit, bit]

/-! ## Layers and branching programs -/

/-- The product of two input bits. -/
def bothBits : BoolFun (Fin 2) := fun x => x 0 * x 1

theorem bothBits_not_affine : bothBits ∉ affine (inputBits (Fin 2)) := fun h => by
  have additive : ∀ f ∈ affine (inputBits (Fin 2)), f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] = 0 := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain rfl | ⟨i, rfl⟩ := hf
      · decide
      · revert i; decide
    | zero => decide
    | add f g _ _ hf hg => simp only [Pi.add_apply]; linear_combination hf + hg
    | smul c f _ hf => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hf
  exact absurd (additive _ h) (by decide)

/-- One gate with two arguments multiplies two bits, and no number of gates with one argument does. -/
theorem bothBits_needs_two_arguments : IsLayered 1 1 2 bothBits ∧ ∀ r B, ¬ IsLayered r B 1 bothBits := by
  refine ⟨⟨_, .layer {bothBits} .inputs (by simp) fun g hg => ?_, subset_affine (.inr (by simp))⟩, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 hg
    exact ⟨bothBits, fun k x => x k, fun k => subset_affine ⟨k, rfl⟩, fun _ => rfl⟩
  rintro r B ⟨S, layers, output⟩
  suffices S ⊆ affine (inputBits (Fin 2)) from bothBits_not_affine (affine_le.2 ⟨one_mem_affine, this⟩ output)
  clear output
  induction layers with
  | inputs => exact subset_affine
  | layer top _ _ areGates ih =>
    refine Set.union_subset ih fun g hg => ?_
    obtain ⟨φ, arg, isAffine, eq⟩ := areGates g hg
    have line (b : Fin 1 → 𝔽₂) : φ b = φ 0 * 1 + (φ 0 + φ 1) * b 0 := by
      obtain rfl | rfl : b = 0 ∨ b = 1 := (bit_cases (b 0)).imp (fun h => funext (by simpa)) fun h => funext (by simpa)
      · simp
      · simp [← add_assoc, CharTwo.add_self_eq_zero]
    obtain rfl : g = φ 0 • 1 + (φ 0 + φ 1) • arg 0 := funext fun x => (eq x).trans (line _)
    exact add_mem (Submodule.smul_mem _ _ one_mem_affine)
      (Submodule.smul_mem _ _ (affine_le.2 ⟨one_mem_affine, ih⟩ (isAffine 0)))

/-- At the sizes of Section 5, not every function is layered. -/
theorem exists_not_layered (r A : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∃ f : BoolFun (Fin n), ¬ IsLayered r (n ^ A) ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊ f := by
  obtain ⟨c, ε, ε_pos, short⟩ := layered_functions_are_short_sums r A
  filter_upwards [short, depth_is_needed c ε_pos] with n short ⟨T, many, f, long⟩
  exact ⟨f, fun layered => long (short T many f layered)⟩

/-- The product of two bits has a branching program of size 2, and none of size 1. -/
theorem bothBits_has_size_two : HasBranchingProgram 2 bothBits ∧ ¬ HasBranchingProgram 1 bothBits := by
  constructor
  · refine ⟨fun u v => if u = 0 ∧ v = 2 then 0 else fun x => x (if u = 0 then 0 else 1), fun u v => ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [zero_mem _, subset_affine ⟨_, rfl⟩, subset_affine ⟨_, rfl⟩]
    · funext x
      simp [pathSum, Fin.sum_univ_succ, bothBits]
  · rintro ⟨label, isAffine, eq⟩
    refine bothBits_not_affine (eq ▸ ?_)
    simpa [pathSum] using isAffine 0 1

/-- A path sum reads only the labels between its nodes. -/
theorem pathSum_congr {R : Type} [CommRing R] {a b : ℕ → ℕ → R} {S : ℕ}
    (same : ∀ u < S, ∀ v < S, a u (v + 1) = b u (v + 1)) : ∀ v ≤ S, pathSum a v = pathSum b v := by
  intro v
  induction v using Nat.strong_induction_on with | _ v ih =>
  intro hv
  obtain _ | v := v
  · rw [pathSum, pathSum]
  · rw [pathSum, pathSum]
    exact Finset.sum_congr rfl fun u _ => by rw [ih u u.2 (by omega), same u (by omega) v hv]

/-- A branching program of size `S` is described by `S ^ 2` affine functions. -/
theorem ncard_programs_le (N S : ℕ) : {f : BoolFun (Fin N) | HasBranchingProgram S f}.ncard ≤ 2 ^ ((N + 1) * S ^ 2) := by
  classical
  let basis : Option (Fin N) → BoolFun (Fin N) := fun o => o.elim 1 fun i x => x i
  have spans : affine (inputBits (Fin N)) ≤ Submodule.span 𝔽₂ (Set.range basis) :=
    affine_le.2 ⟨Submodule.subset_span ⟨none, rfl⟩, fun _ ⟨i, e⟩ => Submodule.subset_span ⟨some i, e⟩⟩
  let program (c : Fin S → Fin S → Option (Fin N) → 𝔽₂) : BoolFun (Fin N) :=
    pathSum (fun u v => if h : u < S ∧ v - 1 < S then ∑ o, c ⟨u, h.1⟩ ⟨v - 1, h.2⟩ o • basis o else 0) S
  have described : {f : BoolFun (Fin N) | HasBranchingProgram S f} ⊆ Set.range program := by
    rintro _ ⟨label, isAffine, rfl⟩
    choose c hc using fun u v => (Submodule.mem_span_range_iff_exists_fun 𝔽₂).1 (spans (isAffine u v))
    refine ⟨fun u v => c u (v + 1), pathSum_congr (fun u hu v hv => ?_) S le_rfl⟩
    exact (dite_eq_left ⟨hu, hv⟩).trans (hc u (v + 1))
  refine (Set.ncard_le_ncard described).trans ((ncard_range_le _).trans_eq ?_)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, ZMod.card, ← pow_mul]
  ring_nf

/-- The bound on the branching programs in Theorem 6.3 excludes some functions of `K ^ 4` bits. -/
theorem exists_large_program {K : ℕ} (hK : 4 ≤ K) :
    ∃ f : BoolFun (Fin (K ^ 4)), ¬ HasBranchingProgram (2 ^ K ^ 3) f := by
  by_contra! all
  have few := ncard_programs_le (K ^ 4) (2 ^ K ^ 3)
  rw [Set.eq_univ_of_forall (s := {f : BoolFun (Fin (K ^ 4)) | HasBranchingProgram (2 ^ K ^ 3) f}) all,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.pow_le_pow_iff_right Nat.one_lt_two] at few
  have inputs : K ^ 4 + 1 ≤ 2 ^ K ^ 3 :=
    calc K ^ 4 < (2 ^ K) ^ 4 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
      _ ≤ 2 ^ K ^ 3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul hK hK])
  have cube : 0 < K ^ 3 := by positivity
  refine few.not_gt ?_
  calc (K ^ 4 + 1) * (2 ^ K ^ 3) ^ 2 ≤ 2 ^ K ^ 3 * (2 ^ K ^ 3) ^ 2 := Nat.mul_le_mul_right _ inputs
    _ = 2 ^ (K ^ 3 * 3) := by rw [pow_mul]; ring
    _ < 2 ^ K ^ 4 := Nat.pow_lt_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left (K ^ 3) hK])

/-! ## Small views -/

/-- If `σ + K + h ≤ n`, some function of `n` bits is not a sum of `2 ^ h` products with one factor for each of `K` views of
`σ` bits. So Theorem 6.3 is false without the layers, for large `K` and `n ≥ K ^ 3`. -/
theorem exists_not_sum_on_views {n K σ h : ℕ} (room : σ + K + h ≤ n) (view : Fin K → (Fin n → 𝔽₂) → Fin σ → 𝔽₂) :
    ∃ f : BoolFun (Fin n),
      ¬ ∃ χ : (Fin h → 𝔽₂) → Fin K → BoolFun (Fin σ), ∀ x, f x = ∑ μ, ∏ a, χ μ a (view a x) := by
  by_contra! all
  choose χ form using all
  have few := Fintype.card_le_of_injective χ fun f g same => funext fun x => by rw [form f, form g, same]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul] at few
  refine (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 few |>.not_gt ?_
  calc 2 ^ σ * K * 2 ^ h < 2 ^ σ * 2 ^ K * 2 ^ h := by gcongr; exact Nat.lt_two_pow_self
    _ ≤ 2 ^ n := by rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

/-- The same for protocols, so the first step is false without the bound on the depth. -/
theorem exists_without_protocol {n K σ h : ℕ} (K_pos : 0 < K) (room : σ + K + h ≤ n)
    (view : Fin K → (Fin n → 𝔽₂) → Fin σ → 𝔽₂) : ∃ f : BoolFun (Fin n), ¬ HasProtocol view h f := by
  have : Nonempty (Fin K) := ⟨⟨0, K_pos⟩⟩
  refine (exists_not_sum_on_views room view).imp fun f long ⟨protocol, cost, correct⟩ =>
    long ⟨protocol.factor h, fun x => ?_⟩
  obtain ⟨transcript, product⟩ := protocol.exists_transcript (Nat.cast_le.1 cost) fun a => view a x
  simp [product, correct]

/-! ## The digest, and the range of Proposition 6.4 -/

/-- In the game of Section 2, put `s` bits on each forehead and take as gates the `s ^ t` products of one bit from each.
A digest of `L` bits that serves them all has `s ^ t < 2 ^ L`. So the players need a digest (`s = 1`), and one of `K t` bits,
with `K = t`, cannot serve arbitrarily many gates (`s = 2 ^ t`). -/
theorem digest_serves_few_gates {t s L : ℕ} (t_pos : 0 < t) (digest : (Fin t × Fin s → 𝔽₂) → Fin L → 𝔽₂)
    (splits : ∀ j : Fin t → Fin s, ∃ (ofDigest : BoolFun (Fin L)) (share : Fin t → BoolFun (Fin t × Fin s)),
      (∀ i, Ignores (share i) {p | p.1 = i}) ∧ ∀ x, ∏ i, x (i, j i) = ofDigest (digest x) + ∑ i, share i x) :
    s ^ t < 2 ^ L := by
  choose ofDigest share ignores split using splits
  -- Sum over the inputs that vanish outside the bits of the product `j`.
  let place (j : Fin t → Fin s) (z : Fin t → 𝔽₂) : Fin t × Fin s → 𝔽₂ := fun p => if p.2 = j p.1 then z p.1 else 0
  have even (j i) (g : BoolFun (Fin t × Fin s)) (h : Ignores g {p | p.1 = i}) : ∑ z, g (place j z) = 0 := by
    have flip : ∀ a : 𝔽₂, a + 1 ≠ a ∧ a + 1 + 1 = a ∧ a + a = 0 := by decide
    refine Finset.sum_involution (fun z _ => Function.update z i (z i + 1)) (fun z _ => ?_)
      (fun z _ _ same => (flip (z i)).1 (by simpa using congrFun same i)) (fun _ _ => Finset.mem_univ _)
      fun z _ => by simp [(flip (z i)).2.1]
    rw [h (x := place j (Function.update z i (z i + 1))) (y := place j z) fun p hp => by
      simp only [place, Function.update_of_ne hp]]
    exact (flip _).2.2
  have dual (j j') : ∑ z, ofDigest j' (digest (place j z)) = if j' = j then 1 else 0 := by
    have total : ∑ z : Fin t → 𝔽₂, ∏ i, place j z (i, j' i) = if j' = j then 1 else 0 := by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
        fun i (a : 𝔽₂) => if j' i = j i then a else 0]
      have one : ∑ a : 𝔽₂, a = 1 := by decide
      simp [Finset.sum_ite_irrel, one, Finset.prod_boole, funext_iff]
    simp only [split, Finset.sum_add_distrib] at total
    rwa [Finset.sum_comm, Finset.sum_eq_zero fun i _ => even j i _ (ignores j' i), add_zero] at total
  let test (g : BoolFun (Fin L)) (j : Fin t → Fin s) : 𝔽₂ := ∑ z, g (digest (place j z))
  have onto : Function.Surjective test := fun w => ⟨∑ j', w j' • ofDigest j', funext fun j => by
    simp only [test, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, dual]⟩
  have collision : test 1 = test 0 := funext fun j =>
    (even j ⟨0, t_pos⟩ 1 fun _ _ _ => rfl).trans (even j ⟨0, t_pos⟩ 0 fun _ _ _ => rfl).symm
  have less := Fintype.card_lt_of_surjective_not_injective test onto fun h => one_ne_zero (h collision)
  simpa [Nat.pow_lt_pow_iff_right] using less

/-- Whatever `C` is, the premises of Proposition 6.4 can hold with `K = m ^ h` and `Λ T < K σ`. Then `Λ` is below the
length of the views that fall to each player when the factors are dealt out among the `T` players. -/
theorem views_to_blocks_has_content {C : ℕ} (C_pos : 0 < C) : ∀ᶠ ℓ : ℕ in atTop, ∃ m h σ : ℕ, 2 ≤ m ∧ 1 ≤ h ∧ 1 ≤ σ ∧
    m ^ h ≤ 2 ^ ℓ ∧ ℓ ^ (C * h) * σ ≤ 2 ^ ℓ ∧ ℓ ^ C * (m ^ h + m * ℓ ^ (C * h) * σ) * (m * ℓ ^ C) < m ^ h * σ := by
  have exponential : ∀ᶠ ℓ : ℕ in atTop, ((ℓ : ℝ) ^ (C * 16) / 2 ^ ℓ) < 1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt _ one_lt_two).eventually_lt_const one_pos
  filter_upwards [exponential, eventually_ge_atTop 2] with ℓ fits large
  rw [div_lt_one (by positivity)] at fits
  norm_cast at fits
  have two_le : 2 ≤ ℓ ^ C := large.trans (Nat.le_self_pow C_pos.ne' ℓ)
  refine ⟨(ℓ ^ C) ^ 2, 8, (ℓ ^ C) ^ 5, ?_⟩
  simp only [pow_mul] at fits ⊢
  generalize ℓ ^ C = y at *
  have power {i j : ℕ} (h : i ≤ j) : y ^ i ≤ y ^ j := Nat.pow_le_pow_right (by omega) h
  refine ⟨two_le.trans (Nat.le_self_pow (by omega) y), by omega, Nat.one_le_pow _ _ (by omega), ?_, ?_, ?_⟩
  · rw [← pow_mul]; exact fits.le
  · rw [← pow_add]; exact (power (by omega)).trans fits.le
  · calc _ = y ^ 20 + y ^ 19 := by ring
      _ < y ^ 20 + y ^ 20 := Nat.add_lt_add_left (Nat.pow_lt_pow_right (by omega) (by omega)) _
      _ = y ^ 20 * 2 := by ring
      _ ≤ y ^ 20 * y := Nat.mul_le_mul_left _ two_le
      _ = _ := by ring

end SumsOfProducts
