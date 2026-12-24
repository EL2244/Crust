import Shared.Probability.LeftoverHash
import Shared.Probability.RandomLinear
import WhiteBox.Lattice.Compiler

/-!
# The addresses are almost uniform

They encode `w` and `A r`, by the Chinese remainder theorem, and `A r` is almost uniform by the leftover hash lemma.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography Finset

variable {σ : Sizes}

/-- The vectors `w h` and `w h + u` of the two passes are in bijection with `w` and `u`. -/
def beforeAndAfter : Residues σ (Fin σ.d) × (Fin σ.d → ZMod σ.Q) ≃ Residues σ (Fin 2 × Fin σ.d) where
  toFun x h i := x.1 h i.2 + (i.1.val : ZMod (σ.q h)) * reduce h (x.2 i.2)
  invFun v := (fun h j => v h (0, j), fun j => lift fun h => v h (1, j) - v h (0, j))
  left_inv x := by simp [lift_reduce]
  right_inv v := funext₂ fun h i => match i with
    | (0, j) => by simp
    | (1, j) => by simp [reduce_lift]

/-- The bits of these vectors are the addresses. -/
def asAddresses : Words σ (Fin 2 × Fin σ.d) ≃ Addresses σ.params where
  toFun y ℓ _ := let t := table.symm ℓ; y t.1 (t.2.1, t.2.2.1) t.2.2.2
  invFun c h i k := c (table (h, i.1, i.2, k)) 0
  left_inv y := by simp only [Equiv.symm_apply_apply]
  right_inv c := funext₂ fun ℓ i => by
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    exact congrArg (c ℓ) (Subsingleton.elim (α := Fin 1) ..)

/-- The addresses that encode uniform vectors `w` and `u` are almost uniform. -/
theorem close_addresses :
    Close σ.slack (law fun x : Residues σ (Fin σ.d) × (Fin σ.d → ZMod σ.Q) => addresses x.2 (toWords x.1)) (unif _) := by
  have close := (close_toWords (σ := σ) (ι := Fin 2 × Fin σ.d) (by
    have := Nat.le_mul_of_pos_right σ.d σ.b_pos
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega)).map asAddresses
  rw [unif_map, law_bijective asAddresses.bijective, law_map, ← law_equiv beforeAndAfter] at close
  have bits (x) : addresses x.2 (toWords x.1) = asAddresses (toWords (beforeAndAfter (σ := σ) x)) :=
    funext₂ fun _ _ => address_toWords ..
  simpa only [bits] using close

/-- The map `r ↦ A r` is a universal hash function. -/
theorem isUniversalHash_hash : (law (hash (σ := σ))).IsUniversalHash := isUniversalHash_of_law_sub fun r r' ne => by
  obtain ⟨i, differ⟩ := Function.ne_iff.1 ne
  -- The difference of the two hashes is additive in `A`, and row `i` alone can give it any value.
  refine law_of_surjective (AddMonoidHom.mk' (fun A : Rows σ => hash A r - hash A r') fun A A' => funext fun j => ?_)
    fun u => ?_
  · simp only [Pi.sub_apply, Pi.add_apply, hash, subsetSum, mul_add, sum_add_distrib]
    ring
  · refine ⟨fun k j => if k = i then ((r i).val - (r' i).val) * u j else 0, funext fun j => ?_⟩
    simp only [AddMonoidHom.mk'_apply, Pi.sub_apply, hash, subsetSum, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [F2.cast_val, F2.cast_val]
    rcases F2.eq_zero_or_one (r i) with h | h <;> rcases F2.eq_zero_or_one (r' i) with h' | h' <;> simp_all

/-- The leftover hash lemma for `A r`. -/
theorem ex_statDist_hash_le {k : ℕ} (long : (σ.b + σ.b) * σ.d + 2 * k ≤ σ.N) :
    ((unif (Rows σ)).ex fun A => statDist (law (hash A)) (unif _)) ≤ 1 / 2 ^ k := by
  have collision : (unif (Str σ.N)).collision ≤ 1 / 2 ^ σ.N := Law.collision_le _ fun _ => by simp [mass_unif]
  have count : Fintype.card (Fin σ.d → ZMod σ.Q) * (2 ^ k) ^ 2 ≤ 2 ^ σ.N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left σ.Q_le _)).trans ?_
    rw [← pow_mul, ← pow_mul', ← pow_add]
    exact Nat.pow_le_pow_right two_pos long
  refine (Law.IsUniversalHash.ex_statDist_le isUniversalHash_hash (unif _)).trans
    ((half_le_self (Real.sqrt_nonneg _)).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩))
  refine (mul_le_mul_of_nonneg_left collision (Nat.cast_nonneg _)).trans ?_
  rw [mul_one_div, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast count

/-- The addresses are almost as uniform as `A r`. -/
theorem statDist_accessPattern_le (A : Rows σ) (T : Tables σ.params) :
    statDist (law (accessPattern (rounds A) T)) (unif _) ≤ statDist (law (hash A)) (unif _) + (σ.slack + σ.slack) := by
  have real : law (accessPattern (rounds A) T) = (law (hash A)).bind fun u => law (addresses u) := by
    rw [← law_equiv pack, law_congr fun x : State σ => accessPattern_rounds A T x.1 x.2.1 x.2.2,
      law_snd fun x : Str σ.N × _ => addresses (hash A x.1) x.2]
    exact law_prod _
  have ideal := close_addresses (σ := σ)
  rw [law_prod'] at ideal
  rw [real]
  exact (((close_statDist _ _).bind_left _).trans
    ((Close.bind _ fun u => (close_toWords σ.card_coordinates).symm.map (addresses u)).trans ideal)).statDist_le

/-- The distance of the addresses from uniform, on average over the public coins. It is the same under every key. -/
def Sizes.addressBias (σ : Sizes) : ℝ :=
  (unif (PublicCoins σ)).ex fun ρ₀ => statDist (law (accessPattern (rounds (readMatrix ρ₀)) 0)) (unif _)

theorem statDist_access {r : ℕ} (seed : Str r → Seed σ) : statDist (compiler seed).access (unif _) = σ.addressBias := by
  have keyless (A : Rows σ) (T : Tables σ.params) : accessPattern (rounds A) T = accessPattern (rounds A) 0 :=
    funext <| pack.surjective.forall.2 fun (y, r, w) => (accessPattern_rounds ..).trans (accessPattern_rounds ..).symm
  have access : (compiler seed).access =
      (unif (compiler seed).Coins).bind fun ρ => (law (accessPattern (rounds (readMatrix ρ.1)) 0)).map (ρ, ·) :=
    (law_prod _).trans (Law.bind_congr _ fun ρ => by simp only [left_compile, law_map, keyless _ ρ.2.1.1])
  rw [access, unif_prod (Ξ := (compiler seed).Coins), statDist_bind_pair, ex_unif_pair]
  simp only [Law.ex_const, Sizes.addressBias]

/-- **The addresses are almost uniform** if `r` has `2k` more bits than `A r`. -/
theorem addressBias_le {k : ℕ} (long : (σ.b + σ.b) * σ.d + 2 * k ≤ σ.N) : σ.addressBias ≤ 1 / 2 ^ k + 3 * σ.slack := by
  have matrix := (close_read (close_writeMatrix (σ := σ)) readMatrix_writeMatrix).abs_ex_sub_le
    (φ := fun A => statDist (law (hash A)) (unif _)) (fun _ => statDist_nonneg ..) fun _ => statDist_le_one ..
  refine (Law.ex_mono _ fun ρ₀ => statDist_accessPattern_le ..).trans ?_
  rw [ex_law] at matrix
  rw [Law.ex_add, Law.ex_const]
  linarith [(abs_le.1 matrix).2, ex_statDist_hash_le long]

end WhiteBox.Lattice
