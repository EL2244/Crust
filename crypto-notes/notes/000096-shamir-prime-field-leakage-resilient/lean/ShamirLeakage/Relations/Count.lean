import ShamirLeakage.Background.LargeK
import ShamirLeakage.ListRecovery
import ShamirLeakage.Relations.Few

/-!
# The counting bound, from list recovery (Lemma 11.6)

Up to a scaling of the coordinates, a nearly dual vector with modulus `q` lists the values of a rational function with
denominator `q` and a numerator of low degree. So list recovery for rational functions counts such vectors.
-/

namespace ShamirLeakage

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k ℓ : ℕ}

/-- **Lemma 9.1(c).** The dual of a Reed–Solomon code is a generalized Reed–Solomon code. -/
theorem Orthogonal.exists_numerator {v : ZMod p → ZMod p} {q : (ZMod p)[X]} {s : ℕ} (hv : Orthogonal I v q s) :
    ∃ g : (ZMod p)[X], g.natDegree ≤ #I + q.natDegree - s ∧
      ∀ z ∈ I, g.eval z = v z * q.eval z * ∏ y ∈ I.erase z, (z - y) := by
  obtain ⟨g, low, values⟩ := exists_mem_degreeLT_eval_eq (s := I) Function.injective_id.injOn
    fun z => v z * q.eval z * ∏ y ∈ I.erase z, (z - y)
  refine ⟨g, le_of_not_gt fun high => ?_, values⟩
  have ne : g ≠ 0 := by rintro rfl; simp at high
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (natDegree_lt_of_mem_degreeLT low ne)
  have top := Lagrange.coeff_eq_sum (s := I) (P := g * X ^ m) Function.injective_id.injOn
    (mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega))))
  rw [hm, Nat.add_sub_cancel, coeff_mul_X_pow] at top
  refine leadingCoeff_ne_zero.2 ne (top.trans (Eq.trans (sum_congr rfl fun z hz => ?_)
    (hv (q * X ^ m) (dvd_mul_right _ _) (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)))))
  have : ∏ y ∈ I.erase z, (z - y) ≠ 0 := Lagrange.prod_sub_ne_zero (Set.injOn_id _) hz
  rw [eval_mul, eval_mul, values z hz]
  simp only [id]
  field_simp

/-- The exponent `D` of Proposition 11.2, for `δ = 1 / (9 + 2 d)`. -/
abbrev listExponent (d ℓ : ℕ) : ℕ := (2000 * ℓ * (9 + 2 * d) ^ 3) ^ (2 * (9 + 2 * d))

/-- Proposition 11.2, with the parameters that Lemma 11.6 needs. -/
theorem card_listed_fractions_le (config : IsConfiguration I d k) (pos : 1 ≤ ℓ) (large : 100 * listExponent d ℓ ^ 4 ≤ k)
    (many : k < #I + 3 * (k / 100)) (S : ZMod p → Finset (ZMod p)) (short : ∀ z, #(S z) ≤ ℓ)
    {Φ : Finset ((ZMod p)[X] × (ZMod p)[X])} (distinct : ∀ φ ∈ Φ, ∀ φ' ∈ Φ, φ.1 * φ'.2 = φ'.1 * φ.2 → φ = φ')
    (close : ∀ φ ∈ Φ, φ.1.natDegree ≤ #I + 2 * (k / 100) - k ∧ φ.2.natDegree ≤ k / 100 ∧
      #{z ∈ I | ¬(φ.2.eval z ≠ 0 ∧ φ.1.eval z / φ.2.eval z ∈ S z)} ≤ k / 4 + k / 100) :
    #Φ ≤ #I ^ (7 * listExponent d ℓ) := by
  have := Nat.le_self_pow four_ne_zero (listExponent d ℓ)
  refine list_recovery (9 + 2 * d : ℝ)⁻¹ ℓ (#I - k / 4 - k / 100 : ℕ) (listExponent d ℓ) (#I + 2 * (k / 100) - k)
    (k / 100) p I (by positivity) ?third (by exact_mod_cast pos) ?exponent (by omega) config.card_lt ?half ?degrees S
    (fun z => Nat.cast_le.2 (short z)) Φ distinct fun φ hφ => ?close
  case third => exact (inv_anti₀ three_pos (by linarith [d.cast_nonneg (α := ℝ)])).trans_eq (one_div _).symm
  case exponent =>
    rw [show (2 / (9 + 2 * d : ℝ)⁻¹) = (2 * (9 + 2 * d) : ℕ) by simp, Real.rpow_natCast, inv_pow, div_inv_eq_mul]
    exact_mod_cast (Nat.ceil_natCast (R := ℝ) (listExponent d ℓ)).symm
  case half =>
    rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : #I ≤ (#I - k / 4 - k / 100) * 2)
  case degrees =>
    obtain ⟨m, hm⟩ : ∃ m, #I + 2 * (k / 100) - k + k / 100 + 2 * listExponent d ℓ = m := ⟨_, rfl⟩
    have room : 3 * m + k ≤ 3 * (#I - k / 4 - k / 100) := by omega
    have ratio : 9 * m ≤ (9 + 2 * d) * k := by
      linarith [config.card_le, Nat.mul_le_mul_left d (by omega : 9 * (k / 8) ≤ 2 * k), (by omega : m ≤ #I)]
    generalize #I - k / 4 - k / 100 = τ at room ⊢
    generalize #I + 2 * (k / 100) - k = a at hm ⊢
    generalize k / 100 = b, listExponent d ℓ = D at hm ⊢
    replace room : (3 * m + k : ℝ) ≤ 3 * τ := by exact_mod_cast room
    replace ratio : (9 * m : ℝ) ≤ (9 + 2 * d) * k := by exact_mod_cast ratio
    rw [show (a + b + 2 * D : ℝ) = m by exact_mod_cast hm]
    linarith [(inv_mul_le_iff₀ (by positivity)).2 ratio]
  case close =>
    obtain ⟨num, den, few⟩ := close φ hφ
    have := card_filter_add_card_filter_not (s := I) fun z => φ.2.eval z ≠ 0 ∧ φ.1.eval z / φ.2.eval z ∈ S z
    exact ⟨num, den, Nat.cast_le.2 (by omega)⟩

/-- Lemma 11.6 for a single vector. Vectors that are far apart give different rational functions. -/
theorem card_nearlyDual_le (config : IsConfiguration I d k) (pos : 1 ≤ ℓ) (large : 100 * listExponent d ℓ ^ 4 ≤ k)
    {α : Type} (𝓕 : Finset α) (v : α → ZMod p → ZMod p) (S : ZMod p → Finset (ZMod p)) (short : ∀ z, #(S z) ≤ ℓ)
    (listed : ∀ a ∈ 𝓕, (∃ q, NearlyDual I k (v a) q) ∧ #{z ∈ I | v a z ∉ S z} ≤ k / 4)
    (distinct : ∀ a ∈ 𝓕, ∀ b ∈ 𝓕, #{z ∈ I | v a z ≠ v b z} ≤ k / 50 → a = b) :
    #𝓕 ≤ ((d + 1) * k) ^ (7 * listExponent d ℓ) := by
  choose! q dual using fun a ha => (listed a ha).1
  have close (a) (ha : a ∈ 𝓕) (b) (hb : b ∈ 𝓕)
      (agree : ∀ z ∈ I, (q a).eval z ≠ 0 → (q b).eval z ≠ 0 → v a z = v b z) : a = b :=
    distinct a ha b hb (card_le_of_roots (dual a ha).ne_zero (dual b hb).ne_zero (dual a ha).natDegree_le
      (dual b hb).natDegree_le (by simpa using agree))
  obtain small | many := le_or_gt (#I + 3 * (k / 100)) k
  · -- There are too few parties for two vectors to be far apart.
    have hk : 0 < k := lt_of_lt_of_le (by unfold listExponent; positivity) large
    exact (card_le_one.2 fun a ha b hb => close a ha b hb fun z => (dual a ha).eq_of_not_far (dual b hb)
      ((Nat.add_le_add_right (card_filter_le _ _) _).trans small)).trans (Nat.pow_pos (Nat.mul_pos d.succ_pos hk))
  choose! g low values using fun a ha => (dual a ha).orthogonal.exists_numerator
  have ratio (a) (ha : a ∈ 𝓕) (b) (hb : b ∈ 𝓕) (same : g a * q b = g b * q a) : a = b :=
    close a ha b hb fun z hz hq hq' => by
      have := congrArg (eval z) same
      rw [eval_mul, eval_mul, values a ha z hz, values b hb z hz] at this
      have scale : ∏ y ∈ I.erase z, (z - y) ≠ 0 := Lagrange.prod_sub_ne_zero (Set.injOn_id _) hz
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hq hq') scale) (by linear_combination this)
  rw [← card_image_of_injOn (f := fun a => (g a, q a)) fun a ha b hb same => ratio a ha b hb (by
    obtain ⟨first, second⟩ := Prod.mk.inj same; rw [first, second])]
  refine (card_listed_fractions_le config pos large many (fun z => (S z).image (· * ∏ y ∈ I.erase z, (z - y)))
    (fun z => card_image_le.trans (short z)) ?_ ?_).trans (Nat.pow_le_pow_left config.card_le_mul _) <;>
    simp only [forall_mem_image]
  · exact fun a ha b hb same => by rw [ratio a ha b hb same]
  · intro a ha
    have deg := (dual a ha).natDegree_le
    have roots := (card_filter_eval_eq_zero_le (dual a ha).ne_zero I).trans deg
    refine ⟨(low a ha).trans (by omega), deg, card_le_of_imp_or (listed a ha).2 roots fun z hz missed => ?_⟩
    by_contra! hit
    obtain ⟨mem, hq⟩ := hit
    exact missed ⟨hq, mem_image.2 ⟨_, mem, by rw [values a ha z hz]; field_simp⟩⟩

/-- Being nearly equal is transitive, for nearly dual vectors. -/
theorem NearlyDual.near_of_near {u v w : ZMod p → ZMod p} {q q' : (ZMod p)[X]} (hu : NearlyDual I k u q)
    (hv : NearlyDual I k v q') (left : #{z ∈ I | u z ≠ w z} ≤ k / 50) (right : #{z ∈ I | v z ≠ w z} ≤ k / 50) :
    #{z ∈ I | u z ≠ v z} ≤ k / 50 := by
  have : #{z ∈ I | u z ≠ v z} ≤ k / 25 := card_le_of_imp_or left right (by grind)
  exact card_le_of_roots hu.ne_zero hv.ne_zero hu.natDegree_le hv.natDegree_le fun z hz hq hq' =>
    not_not.2 (hu.eq_of_not_far hv (by omega) hz hq hq')

/-- **Lemma 11.6.** Each vector lies in one of few classes, and the classes of its vectors determine a member. -/
theorem lists_give_few (ℓ : ℕ → ℕ → ℕ) (hℓ : BelowK ℓ := by size_class) : ForLargeK fun d C k =>
    ∀ (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p)), IsConfiguration I d k → ListsGiveFew I k (ℓ d C) := by
  for_large_k [.le fun d C => 100 * listExponent d (ℓ d C) ^ 4, .le fun d _ => d + 1,
    .le fun d C => (6 * (2 * (7 * listExponent d (ℓ d C)) * ℓ d C)) ^ 6]
  intro d C k ⟨large₁, hd, large₂⟩ p _ I config α κ 𝓕 J v S hJ short listed distinct
  classical
  have classes (j : J) := exists_transversal (P := (· ∈ 𝓕)) (N := (k ^ (2 * (7 * listExponent d (ℓ d C))) : ℕ))
    (same := fun a b => #{z ∈ I | v a j z ≠ v b j z} ≤ k / 50) (by simp) (fun _ _ h => by simpa only [ne_comm] using h)
    fun 𝓖 sub apart => Nat.cast_le.2 <|
      (card_nearlyDual_le config ((card_pos.2 ⟨j.1, j.2⟩).trans_le hJ) large₁ 𝓖 (v · j) (S j) (short j j.2)
        (fun a ha => listed a (sub a ha) j j.2) apart).trans (by rw [pow_mul k 2, sq]; gcongr)
  choose 𝓖 all card using classes
  choose rep mem near using fun (a : 𝓕) j => (all j).complete a a.2
  have : #𝓕.attach ≤ #(Fintype.piFinset 𝓖) :=
    card_le_card_of_injOn rep (fun a _ => Fintype.mem_piFinset.2 (mem a)) fun a _ b _ same =>
      Subtype.ext <| distinct a a.2 b b.2 fun j hj =>
        (listed a a.2 j hj).1.choose_spec.near_of_near (listed b b.2 j hj).1.choose_spec (near a ⟨j, hj⟩)
          (same ▸ near b ⟨j, hj⟩)
  rw [card_attach, Fintype.card_piFinset] at this
  refine le_trans ?_ (pow_le_few large₂)
  rw [← Nat.cast_pow, Nat.cast_le, pow_mul _ _ (ℓ d C)]
  exact (this.trans (prod_le_pow_card _ _ _ fun j _ => Nat.cast_le.1 (card j))).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by simpa using hJ))

end ShamirLeakage
