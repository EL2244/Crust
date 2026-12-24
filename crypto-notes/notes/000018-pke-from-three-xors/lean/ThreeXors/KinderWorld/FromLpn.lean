import ThreeXors.KinderWorld.LabelsFromEncryption
import Shared.Complexity.PolyTime.Search.Echelon
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.Rank
import Shared.Probability.Triangular

/-! # The assumptions of the kinder world can be met

Note 000053 on LPN beyond Alekhnovich's barrier proves from LPN that a product of uniform factors hides a short secret. Such a sample
is a pad. It also encrypts, with decryption by rank, and so gives a hard hint problem. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Filter Complexity Cryptography BeyondAlekhnovich Shared

section OneLength
variable {ι : Type} [Fintype ι] {M N r h k S : ℕ} {ε : ℝ}

theorem uniformBorder_eq : uniformBorder M N r r = law (product (r := r)) := by
  ext φ
  simp only [ex_law, ex_unif_pair]
  refine Law.ex_congr (unif _) fun P₁ => Law.ex_congr (unif _) fun P₂ => ?_
  rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow ..).symm, ex_unif_pair]
  rfl

theorem law_product_restrict {M' : ℕ} (e : Fin M' ↪ Fin M) :
    ((law (product (N := N) (r := r))).map fun E j => E (e j)) = law (product (r := r)) :=
  law_comp_snd (e := fun (_ : Left N r) (Q : Right M N r) j => Q (e j)) (fun _ => law_restrict e.injective) product

/-- The noise still hides the secret if only some members of each list are kept. -/
theorem fewer_members {D : Law (Fin M → Mat N)} (hides : HidesSecret D h S ε) (e : ι ↪ Fin M) :
    Pseudorandom (noisySample (Fin h) (D.map fun E j => E (e j))) S ε := by
  have one : (law fun (A : Fin M → Mat N) j => A (e j)) = unif _ := law_restrict e.injective
  have all : (law fun (T : Fin h → Fin M → Mat N) i j => T i (e j)) = unif _ := law_pi_unif fun _ => one
  have kept := pseudorandom_rearrange (f := fun x : (Fin h → Fin M → Mat N) × (Fin M → Mat N) =>
    (fun i j => x.1 i (e j), fun j => x.2 (e j))) (hidesSecret_iff.1 hides) (by fun_prop) (law_pair_unif all fun _ => one)
  convert kept using 1
  simp only [noisySample, Law.map_bind, Law.bind_map, law_map]
  refine D.bind_congr fun E => Law.bind_congr _ fun s => ?_
  rw [← law_comp all]
  exact law_congr fun T => congrArg (Prod.mk _) (funext fun j => by simp [combine])

/-- Decryption of one bit, as in the scheme. -/
def rankTest (A : Mat N) : F2 := if 2 * A.rank < N then 0 else 1

theorem rankTest_product (thin : 4 * r < N) (f : Left N r × Right M N r) (j : Fin M) (b : F2) :
    rankTest (product f j + b • 1) = b := by
  have low : (product f j).rank ≤ r + r := (Matrix.rank_add_le ..).trans <|
    add_le_add ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_width _))
      ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_width _))
  have high := Matrix.rank_add_le (product f j) (product f j + 1)
  rw [add_same_left, Matrix.rank_one, Fintype.card_fin] at high
  obtain rfl | rfl := zero_or_one b
  · rw [zero_smul, add_zero, rankTest, ite_eq_left (by omega)]
  · rw [one_smul, rankTest, ite_eq_right (by omega)]

/-- Each bit of each label is written as a multiple of the identity matrix. -/
def asMatrices (h k N : ℕ) : (Fin (h + 1) → Str k) →ₗ[F2] Fin (h + 1) × Fin k → Mat N where
  toFun ℓ j := ℓ j.1 j.2 • 1
  map_add' _ _ := funext fun _ => add_smul ..
  map_smul' _ _ := funext fun _ => mul_smul ..

theorem exists_hintProblem {T s : ℕ} (thin : 4 * r < N) (members : (h + 1) * k ≤ M) (test : HasCirc (rankTest (N := N)) T)
    (size : (h + 1) * (k * T) + 2 * (h + 1) * ((h + 1) * k * (N * N)) ≤ s) :
    ∃ H : HintProblem h k, H.HasSize s ∧
      ∀ S ε, HidesSecret (uniformBorder M N r r) h (S + 1) ε → Unpredictable H.game S (1 / 2 + ε) := by
  let V := Fin (h + 1) × Fin k → Mat N
  let e : Fin (h + 1) × Fin k ↪ Fin M := finProdFinEquiv.toEmbedding.trans ⟨_, Fin.castLE_injective members⟩
  obtain ⟨code, names⟩ := exists_isRenaming ((Fin h → V) × V)
  have decode : HasCirc (fun (A : V) v i => rankTest (A (v, i))) _ :=
    .pi_const fun v => .pi_const fun i => test.comp_proj (IsProj.apply (v, i))
  refine ⟨encryptedLabels ((uniformBorder M N r r).map fun E j => E (e j)) code (asMatrices h k N) _,
    encryptedLabels_hasSize names decode (by simpa [V] using size),
    fun S ε hides => encryptedLabels_hard names ?_ (fewer_members hides e)⟩
  simp only [uniformBorder_eq, law_map, mem_support_law]
  rintro _ ⟨f, rfl⟩ ℓ
  exact funext₂ fun v i => rankTest_product thin f (e (v, i)) (ℓ v i)

end OneLength

/-- What the note on LPN proves: for every θ, a product of uniform factors with r = N / n^θ hides a secret whose length does not
depend on the number of members. -/
def UniformProductsHide : Prop := ∀ θ : ℕ, ∃ a : ℕ, ∀ d : ℕ, ∀ᶠ m : ℕ in atTop,
  Polynomially fun n => HidesSecret (uniformBorder (n ^ d) (n ^ (m + θ)) (n ^ m) (n ^ m)) (n ^ a)

theorem pads_of_uniform_products (hide : UniformProductsHide) : LowRankPadsExist := by
  refine fun θ => (hide θ).imp fun a hide d => ?_
  obtain ⟨m₀, hide⟩ := eventually_atTop.1 (hide (d + 1))
  filter_upwards [eventually_ge_atTop (m₀ + θ)] with m large
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + θ := ⟨m - θ, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨fun n => (unif _).bind fun factors => (unif _).bind fun key => law fun tuple => ⟨key, tuple, factors⟩, ?_,
    (hide m (by omega)).imp ?_⟩
  · simp only [Law.bind_map, law_map, law_const, Law.bind_const]
    unfold product
    efficient
  filter_upwards [eventually_gt_atTop 1] with n hn S ε hides
  let e : Fin (n ^ d + 1) ↪ Fin (n ^ (d + 1)) := ⟨_, Fin.castLE_injective (Nat.pow_lt_pow_succ hn)⟩
  have restricted : ((uniformBorder _ (n ^ (m + θ)) (n ^ m) (n ^ m)).map fun E j => E (e j)) = law (product (r := n ^ m)) := by
    rw [uniformBorder_eq, law_product_restrict]
  have pad := fewer_members hides e
  rw [restricted] at pad
  simpa only [noisySample, law_bind, Law.bind_map, law_map, Pad.view] using pad

theorem labels_of_uniform_products (hide : UniformProductsHide) : HardHintProblemsExist := by
  refine (hide 1).imp fun σ hide a => ?_
  obtain ⟨m, hides⟩ := (hide (σ + 1 + a)).exists
  obtain ⟨T, hT, test⟩ : PolySize fun n => rankTest (N := n ^ (m + 1)) := Efficient.polySize (by unfold rankTest; efficient)
  obtain ⟨b, size⟩ := polyBounded_iff_eventually.1 (show PolyBounded fun n =>
    (n ^ σ + 1) * (n ^ a * T n) + 2 * (n ^ σ + 1) * ((n ^ σ + 1) * n ^ a * (n ^ (m + 1) * n ^ (m + 1))) by fun_prop)
  have problems : ∀ᶠ n in atTop, ∃ H : HintProblem (n ^ σ) (n ^ a), H.HasSize (n ^ b) ∧ ∀ S ε,
      HidesSecret (uniformBorder (n ^ (σ + 1 + a)) (n ^ (m + 1)) (n ^ m) (n ^ m)) (n ^ σ) (S + 1) ε →
        Unpredictable H.game S (1 / 2 + ε) := by
    filter_upwards [size, eventually_gt_atTop 4] with n size hn
    refine exists_hintProblem ?_ ?_ (test n) size
    · rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by omega))
    · rw [pow_add n (σ + 1)]
      exact Nat.mul_le_mul_right _ (Nat.pow_lt_pow_succ (by omega))
  have some_problem (h k : ℕ) : Nonempty (HintProblem h k) := ⟨⟨0, .pure 0, 0⟩⟩
  obtain ⟨H, problems⟩ := Filter.skolem.1 problems
  refine ⟨H, b, problems.mono fun _ h => h.1, hides.of_reduces (.linear (a := fun _ => 1) (t := fun _ => 1) (m := fun _ => 1)
    (fun _ _ _ _ _ => Indist.mono) (fun _ _ _ _ _ h hS hε => h.mono hS (by linarith)) (.const 1) (.const 1) (.const 1) ?_)⟩
  filter_upwards [problems] with n problem S ε _
  simpa only [one_mul, Nat.cast_one] using problem.2 S ε

end ThreeXors.KinderWorld
