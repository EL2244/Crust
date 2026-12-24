import AESIndependence.Angles.Orbits
import OptimalRounds.LowMC.AffineFunctions
import OptimalRounds.LowMC.Frequencies

/-!
# The cosine of two groups of gates

One group adds functions of the bits `J` to the bits `T`, and another adds functions of still other bits to `J`. This is
the slide and the turn again. If the functions of `J` are linear or quadratic, the squared cosine is about `2 ^ (-#J)`,
as in Lemma 8.7.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Finset AESIndependence

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T J Z : Finset ι} {Φ : Space (Point ι)}

/-- The linear functions of the bits in `J`. -/
def linear (J : Finset ι) : Space (Point ι) := Submodule.span (ZMod 2) (bit '' J)

omit [Fintype ι] [DecidableEq ι] in
theorem linear_le_iff : linear J ≤ Φ ↔ ∀ j ∈ J, bit j ∈ Φ := Submodule.span_le.trans Set.image_subset_iff

theorem linear_le_affine : linear J ≤ affine J := linear_le_iff.2 fun _ => bit_mem_affine

theorem linear_le_functionsOf : linear J ≤ functionsOf J := linear_le_affine.trans affine_le_functionsOf

/-- **Lemma 8.3** for two groups of gates. -/
theorem cosLE_gates (Ψ : Space (Point ι)) (source : Φ ≤ functionsOf Z) (apart : Disjoint T (J ∪ Z)) {p : ℝ} (hp : 0 ≤ p)
    (rare : ∀ W, (∃ h : ι → Φ, ¬Annihilates W (Ψ.map (pull (addTo J fun i => h i)))) →
      ((unif (ι → Φ)).pr fun h => Annihilates W (Ψ.map (pull (addTo J fun i => h i)))) ≤ p) :
    CosLE (gates T Ψ ⊔ gates J Φ) (gates T Ψ) (gates J Φ) √p := by
  have mem (h : ι → Φ) : (addTo J fun i => h i) ∈ gates J Φ := addTo_mem fun i => (h i).2
  have acts (h : ι → Φ) : ActsOn Tᶜ (addTo J fun i => h i) :=
    (actsOn_of_mem_gates source (mem h)).mono fun i hi => mem_compl.2 (disjoint_right.1 apart hi)
  let turned (h : ι → Φ) := Ψ.map (pull (addTo J fun i => h i))
  have contains : conjugates (gates T Ψ) (gates J Φ) ≤ gates T (⨆ h, turned h) := by
    refine conjugates_le.2 ?_
    rintro γ hγ _ ⟨h, inside, rfl⟩
    exact gates_mono (le_iSup turned fun i => ⟨h i, inside i⟩)
      ((mem_gates_map_iff (acts _)).2 (by simpa [mul_assoc] using hγ))
  refine (Spreads.of_law (unif (ι → Φ)) _ mem fun ρ f bias => ?_).cosLE
  have bound := ex_sq_norm_avg_gates_le ρ T (unif (ι → Φ)) turned (Ψ₁ := ⨆ h, turned h) (Ψ₂ := ⨆ h, turned h) hp le_rfl
    (fun W sees => rare W (not_forall.1 fun all => sees (iSup_le all)))
    (fun _ yes no => (no yes).elim) f
  rw [← ρ.avg_avg_of_ge contains, bias] at bound
  simpa [turned, norm_avg_gates_map ρ T (acts _)] using bound

theorem pr_shifted_bits {W : Functional (Point ι)} (sees : ¬Annihilates W Φ) (J : Finset ι) :
    ((unif (ι → Φ)).pr fun h => ∀ j ∈ J, W (bit j + (h j).1) = 0) = (1 / 2) ^ #J := by
  rw [unif_fun, Law.pr_pi_forall_mem _ J fun j (φ : Φ) => W (bit j + φ.1) = 0]
  simp only [map_add, add_eq_zero_iff_eq_neg', pr_apply_eq sees, prod_const]

/-- **Lemma 8.7(a).** The first group adds linear functions of `J`. -/
theorem cosLE_linear (source : Φ ≤ functionsOf Z) (apart : Disjoint T (J ∪ Z)) (apart' : Disjoint J Z) :
    CosLE (gates T (linear J) ⊔ gates J Φ) (gates T (linear J)) (gates J Φ) √((1 / 2) ^ #J) := by
  refine cosLE_gates _ source apart (by positivity) fun W => ?_
  have conditions (h : ι → Φ) :
      Annihilates W ((linear J).map (pull (addTo J fun i => h i))) ↔ ∀ j ∈ J, W (bit j + (h j).1) = 0 := by
    refine Submodule.map_le_iff_le_comap.trans (linear_le_iff.trans ?_)
    exact forall₂_congr fun j hj => by simp [pull_addTo_bit (fun i => source (h i).2) apart', hj]
  simp only [conditions]
  rintro ⟨h₀, fails⟩
  by_cases blind : Annihilates W Φ
  · refine (Law.pr_eq_zero _ fun h holds => fails fun j hj => ?_).trans_le (by positivity)
    simpa [blind.eq_zero (h j).2, blind.eq_zero (h₀ j).2] using holds j hj
  · exact (pr_shifted_bits blind J).le

/-- Adding multiples of the bit `z` to the bits `J` changes an affine function of `J` by at most `z`. -/
theorem pull_addTo_affine {z : ι} (hz : z ∉ J) (h : ι → linear {z}) {a : Point ι → ZMod 2} (ha : a ∈ affine J) :
    pull (addTo J fun i => h i) a = a ∨ pull (addTo J fun i => h i) a = a + bit z := by
  have expand : pull (addTo J fun i => h i) a = a + ∑ j : J, linearPart J a j • (h j).1 := by
    funext p
    rw [pull_apply, Pi.add_apply, eq_linearPart ha, eq_linearPart ha p,
      copy_addTo_of_source (fun i => linear_le_functionsOf (h i).2) (disjoint_singleton_right.2 hz)]
    simp [dotProduct, mul_add, sum_add_distrib, add_right_comm]
  have change : ∑ j : J, linearPart J a j • (h j).1 ∈ Submodule.span (ZMod 2) {bit z} :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <|
      linear_le_iff.2 (by simp) (h j).2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 change
  rw [expand, ← hc]
  rcases zero_or_one c with rfl | rfl <;> simp

/-- In place of **Lemma 8.7(b).** The first group adds quadratic functions of `J`, and the second adds multiples of a
single bit `z`. Then a frequency survives for at most two of the `2 ^ #J` turns. -/
theorem cosLE_quadratic {z : ι} (apart : Disjoint T (J ∪ {z})) (hz : z ∉ J) :
    CosLE (gates T (square (affine J)) ⊔ gates J (linear {z})) (gates T (square (affine J))) (gates J (linear {z}))
      √(2 * (1 / 2) ^ #J) := by
  refine cosLE_gates _ linear_le_functionsOf apart (by positivity) fun W => ?_
  have conditions (η : Pair ι) : Annihilates W ((square (affine J)).map (pull η)) ↔
      ∀ a ∈ affine J, ∀ b ∈ affine J, W (pull η a * pull η b) = 0 :=
    Submodule.map_le_iff_le_comap.trans Submodule.mul_le
  have shifted (h : ι → linear {z}) {j : ι} (hj : j ∈ J) : pull (addTo J fun i => h i) (bit j) = bit j + (h j).1 := by
    rw [pull_addTo_bit (fun i => linear_le_functionsOf (h i).2) (disjoint_singleton_right.2 hz), ite_eq_left hj]
  -- A function `c` with `W (c z) = 1` pins down the turn.
  have pins (c : Point ι → ZMod 2) (sees : W (c * bit z) = 1) :
      ((unif (ι → linear {z})).pr fun h => ∀ j ∈ J, W (c * (bit j + (h j).1)) = 0) = (1 / 2) ^ #J :=
    pr_shifted_bits (W := weighted W c) (not_annihilates_iff.2 ⟨_, linear_le_iff.1 le_rfl z (by simp), sees⟩) J
  have idem : bit z * bit z = bit z := funext fun p => by rcases zero_or_one (bit z p) with h | h <;> simp [h]
  have positive : (0 : ℝ) < (1 / 2) ^ #J := by positivity
  simp only [conditions]
  rintro ⟨h₀, fails⟩
  rcases (zero_or_one (W (bit z))).symm with one | zero
  · refine le_trans (Law.pr_mono _ fun h all j hj => ?_) ((pins 1 (by rwa [one_mul])).trans_le (by linarith))
    exact shifted h hj ▸ all 1 one_mem_affine _ (bit_mem_affine hj)
  by_cases blind : Annihilates (weighted W (bit z)) (affine J)
  · have constant (h : ι → linear {z}) {a b} (ha : a ∈ affine J) (hb : b ∈ affine J) :
        W (pull (addTo J fun i => h i) a * pull (addTo J fun i => h i) b) = W (a * b) := by
      have left : W (a * bit z) = 0 := mul_comm a _ ▸ blind.eq_zero ha
      have right : W (bit z * b) = 0 := blind.eq_zero hb
      rcases pull_addTo_affine hz h ha with ea | ea <;> rcases pull_addTo_affine hz h hb with eb | eb <;>
        simp [ea, eb, add_mul, mul_add, left, right, idem, zero]
    refine (Law.pr_eq_zero _ fun h holds => fails fun a ha b hb => ?_).trans_le (by linarith)
    rw [constant h₀ ha hb, ← constant h ha hb, holds a ha b hb]
  · obtain ⟨c, hc, sees⟩ := not_annihilates_iff.1 blind
    rw [weighted_apply, mul_comm] at sees
    refine le_trans (Law.pr_le_add _ fun h all => ?_) ((congrArg₂ (· + ·) (pins c sees)
      (pins (c + bit z) (by simp [add_mul, idem, sees, zero]))).trans (two_mul _).symm).le
    refine (pull_addTo_affine hz h hc).imp (fun moved j hj => ?_) fun moved j hj => ?_ <;>
      simpa only [moved, shifted h hj] using all c hc _ (bit_mem_affine hj)

end OptimalRounds.LowMC
