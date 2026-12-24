import ThreeXors.AnyPredicate.DistinctPositions.IteratedSquareArray
import ThreeXors.AnyPredicate.DistinctPositions.ProjectingOneSample
import ThreeXors.AnyPredicate.ToParities.ParityInsidePredicate

/-! # Independent positions from distinct ones

Samples on distinct positions of a randomized predicate with non-constant mean simulate noisy parities with independent
uniform positions in one block of the key, given a dense balanced set in every block
(`distinct_samples_simulate_parities`). The simulation projects the samples by rejection sampling and then applies the
iterated square array.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace DistinctPositions
open Pke KeySearch Finset Classical NoisyPredicate
open AnyPredicate (Hyperedge)

/-- For every key that is balanced on the given sets H, one of density 2^-j in each block, 2^z samples with distinct
positions simulate 2^a noisy parities with independent positions in block β, up to distance 2^-y. After t rounds of the
square array, the tuples that are still missing are too rare to matter. -/
theorem distinct_samples_simulate_parities {k : ℕ} {T : Type} [Finite T] [Nonempty T] (P : V k → T → F2)
    (rd : Reads P) (t : ℕ) :
    ∃ (K : ℕ) (N : Type) (_ : Finite N) (_ : Nonempty N) (ν : N → F2) (c : ℕ),
      0 < K ∧ ((unif N).pr fun n => ν n = 1) < 1 / 2 ∧
      ∀ (u w a b B j y z : ℕ) [Nonempty (DistinctTuple u k)] (φ : V u ≃ V k × V w) (H : V k → V w → Prop) (β : V k),
        w ≤ u → 2 * k + 1 ≤ w → B ≤ 2 ^ b → a + b * (t + 1) + j * k + c ≤ z → z + y ≤ B → a + c + y ≤ w * (t + 1) →
        (∀ γ, 1 / 2 ^ j ≤ (unif (V w)).pr (H γ)) →
        Sim (fun x : {x : Key u // ∀ γ, BalancedOn (H γ) (blockOfKey φ x γ)} => distinctSample P x.1)
          (fun x => noisyParitySample (K := K) ν (blockOfKey φ x.1 β)) (Fin (2 ^ z)) (Fin (2 ^ a))
          (2 ^ (z + c * (u + 1))) (1 / 2 ^ y) := by
  -- Take a parity inside P, and apply t rounds of the square array to it.
  obtain ⟨r, e, T', N₀, _, _, _, _, g, ν₀, pj, lt⟩ := fourSt k T P rd
  obtain ⟨K, N, _, _, ν, c, K1, l1, h⟩ := iterated_square_array (K₀ := r + 1) ν₀ (Nat.succ_pos r) lt t
  have rk : r + 1 ≤ k := by
    have := Fintype.card_le_of_injective e e.injective; rwa [Fintype.card_fin, Fintype.card_fin] at this
  refine ⟨K, N, inferInstance, inferInstance, ν, c + 2 * (k * k) + 2 * k + 7, K1, l1,
    fun u w a b B j y z _ φ H β wu kw hB h1 h2 h3 hH => ?_⟩
  -- The bounds on the exponents of the number of samples, of the sizes and of the errors.
  have ar : a + b * t + c + ((k + j) * k + (k * k + 1) + b) ≤ z ∧
      a + b * t + c * (w + 1) + 1 ≤ z + (c + 2 * (k * k) + 2 * k + 7) * (u + 1) ∧
      a + b * t + c + ((k + j) * k + (k * k + 1) + b + (2 * (k * u + 1) + 4)) + 1 ≤
        z + (c + 2 * (k * k) + 2 * k + 7) * (u + 1) ∧
      a + b * t + c + (y + 2) ≤ 0 + B ∧ a + c + (y + 2) ≤ 0 + w * (t + 1) ∧ r + 1 ≤ w := by
    clear hB hH h
    have e3 : (c + 2 * (k * k) + 2 * k + 7) * (u + 1) =
        c * (u + 1) + 2 * (k * k * (u + 1)) + 2 * (k * u) + 2 * k + 7 * u + 6 + 1 := by ring
    have e4 : c * (w + 1) ≤ c * (u + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [e3, Nat.add_mul k j]
    rw [Nat.mul_succ b t] at h1
    clear e3
    generalize c * (w + 1) = p1 at *
    generalize c * (u + 1) = p2 at *
    generalize k * k * (u + 1) = p3 at *
    generalize w * (t + 1) = p4 at *
    omega
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ar
  haveI : Nonempty (DistinctTuple w (r + 1)) := nonempty_distinctTuple a6
  -- S: parities on distinct positions simulate longer parities on the tuples in D.
  obtain ⟨D, _, -, bad, h⟩ := h w
  obtain ⟨I, _, cI, S⟩ := h (Fin (2 ^ a)) a b B (Fintype.card_fin _).le hB
  -- R: the samples simulate parities on distinct positions of block β. Input i is sent to block σ i, which is β with
  -- bit i flipped.
  let σ : Fin k → V k := fun i l => if l = i then β l + 1 else β l
  have n1 : ∀ a : F2, ¬a + 1 = a := by decide
  have σβ (i : Fin k) : σ i ≠ β := fun q => n1 _ ((ite_eq_left rfl).symm.trans (congrFun q i))
  have σi : Function.Injective σ :=
    fun i i' q => by_contra fun c => n1 _ (((ite_eq_left rfl).symm.trans (congrFun q i)).trans (ite_eq_right c))
  have m1 : len (Unit → Hyperedge u k × F2) = k * u + 1 := by simp
  have m2 : len (Hyperedge w (r + 1) × F2) = (r + 1) * w + 1 := by simp
  have R := Sim.of_rejection (J := I) (B := B) (τ := k * u + 1)
    (src := fun x : {x : Key u // ∀ γ, BalancedOn (H γ) (blockOfKey φ x γ)} => distinctSample P x.1)
    (mid := fun x => noisyParitySampleIn Function.Injective ν₀ (blockOfKey φ x.1 β))
    (projectToBlock φ e g (fun i v => (φ v).1 = σ i ∧ H (σ i) (φ v).2) β) (fun _ => 0, 0) m1.le
    (m2.le.trans (Nat.succ_le_succ (Nat.mul_le_mul rk wu))) fun x => projectToBlock_is_parity pj φ β σ σi σβ _ (j := j)
        (fun _ _ h => h.1) (fun i => by
      rw [pr_position_in_block, pow_add, ← one_div_mul_one_div]
      exact mul_le_mul_of_nonneg_left (hH _) (by positivity)) kw x.1 fun i => balancedOn_of_blockOfKey (x.2 (σ i))
  -- Nr: the set D has nearly all tuples.
  have Nr := Sim.of_close (I := Fin (2 ^ a)) fun x : {x : Key u // ∀ γ, BalancedOn (H γ) (blockOfKey φ x γ)} =>
    (noisyParitySampleIn_close D ν (blockOfKey φ x.1 β)).mono bad
  -- Ct: there are enough samples.
  have cG := mul_le_two_pow_add (le_refl (2 ^ ((k + j) * k + (k * k + 1)))) hB
  have Ct := Sim.of_card_le (I := Fin (2 ^ z)) (J := I × Fin (2 ^ ((k + j) * k + (k * k + 1)) * B) × Unit)
      (fun x : {x : Key u // ∀ γ, BalancedOn (H γ) (blockOfKey φ x γ)} => distinctSample P x.1) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact raise_exponent _ (mul_le_two_pow_add cI cG) a1)
  -- Compose the four simulations, and add up their sizes and errors.
  have S1 := S.comap fun x : {x : Key u // ∀ γ, BalancedOn (H γ) (blockOfKey φ x γ)} => blockOfKey φ x.1 β
  have S2 := Ct.trans R
  have S3 := S2.trans S1
  have S4 := S3.trans Nr
  refine S4.mono ?_ ?_
  · rw [zero_add, add_zero]
    exact add_le_larger_two_pow le_rfl (mul_le_two_pow_add cI (mul_le_two_pow_add cG le_rfl)) a2 a3
  · rw [zero_add, Fintype.card_fin]
    push_cast
    rw [← mul_div_assoc ((2 : ℝ) ^ a), ← pow_add]
    have b1 := (cast_mul_le_two_pow_ratio (B := B) cI).trans (two_pow_ratio_le_two_pow_ratio a4)
    have b2 := two_pow_ratio_le_two_pow_ratio a4
    have b3 := two_pow_ratio_le_two_pow_ratio a5
    have b4 : (2 : ℝ) ^ 0 / 2 ^ (y + 2) = 1 / 2 ^ y / 4 := by rw [pow_zero, pow_add, div_div]; norm_num
    have b5 : (0 : ℝ) < 1 / 2 ^ y := by positivity
    rw [b4] at b1 b2 b3
    exact (add_le_add (add_le_add b1 b2) b3).trans
      ((show ∀ q : ℝ, 0 < q → q / 4 + q / 4 + q / 4 ≤ q from fun q _ => by linarith) _ b5)

end DistinctPositions
