import LogDepthKeys.Affine.Codes
import LogDepthKeys.Affine.Formulas

/-!
# Labels that form a codeword

To add up labels quickly, the decoder needs them as part of a codeword. Labels `α G + β` of the entries of a codeword
`G` on the cube extend to one: the sender extends `α`, and extends `β` at random. The degree goes up by one. This is the
step `e* = α* G + β*` in the proof of Lemma 11.4.

All labels are bits. The bits of a field element `x` are `χ (γ * x)`, for all `γ`, where `χ` is additive and `χ 1 = 1`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {K Γ Y ι : Type} [Field K] {𝒞 : Code K Γ} {χ : K →+ F2} {A A' : Set (Y → F2)} {D D' t t' k w : ℕ}
  {G H : Y → Γ → K}

theorem bit_algebraMap_mul [Algebra F2 K] (χ : K →+ F2) (b : F2) (x : K) : χ (algebraMap F2 K b * x) = b * χ x := by
  rw [← Algebra.smul_def, ZMod.map_smul, smul_eq_mul]

theorem bit_algebraMap [Algebra F2 K] (hχ : χ 1 = 1) (b : F2) : χ (algebraMap F2 K b) = b := by
  simpa [hχ] using bit_algebraMap_mul χ b 1

/-- `G` is always a codeword of degree `D`, and the bits of its entries have depth `t` in `A`. -/
structure Code.IsWord (𝒞 : Code K Γ) (χ : K →+ F2) (D t : ℕ) (A : Set (Y → F2)) (G : Y → Γ → K) : Prop where
  mem : ∀ y, G y ∈ 𝒞.degree D
  bits : ∀ γ x, HasDepth A t fun y => χ (γ * G y x)

namespace Code.IsWord

theorem mono (h : 𝒞.IsWord χ D t A G) (hD : D ≤ D') (ht : t ≤ t') (hA : A ⊆ A') : 𝒞.IsWord χ D' t' A' G :=
  ⟨fun y => 𝒞.degree_mono hD (h.mem y), fun γ x => ((h.bits γ x).mono ht).of_subset hA⟩

theorem const_mul (h : 𝒞.IsWord χ D t A G) (c : K) : 𝒞.IsWord χ D t A fun y x => c * G y x :=
  ⟨fun y => Submodule.smul_mem _ c (h.mem y), fun γ x => by simpa only [mul_assoc] using h.bits (γ * c) x⟩

theorem comp (h : 𝒞.IsWord χ D t A G) {π : Γ → Γ} (hπ : 𝒞.IsSymmetry π) : 𝒞.IsWord χ D t A fun y x => G y (π x) :=
  ⟨fun y => hπ D _ (h.mem y), fun γ x => h.bits γ (π x)⟩

/-- A bit times a fixed codeword. -/
theorem bit_mul [Algebra F2 K] {f : Y → F2} (hf : HasDepth A t f) {U : Γ → K} (hU : U ∈ 𝒞.degree D) :
    𝒞.IsWord χ D t A fun y x => algebraMap F2 K (f y) * U x :=
  ⟨fun y => Submodule.smul_mem _ (algebraMap F2 K (f y)) hU, fun γ x => (hf.const_mul (χ (γ * U x))).congr fun y => by
    rw [mul_left_comm, bit_algebraMap_mul, mul_comm]⟩

theorem sum [Fintype ι] {G : ι → Y → Γ → K} (h : ∀ i, 𝒞.IsWord χ D t A (G i)) (hι : Fintype.card ι ≤ 2 ^ k) :
    𝒞.IsWord χ D (t + k) A fun y x => ∑ i, G i y x :=
  ⟨fun y => by simpa using 𝒞.sum_mul_mem univ (fun _ => 1) fun i => (h i).mem y,
    fun γ x => (HasDepth.sum_univ hι fun i => (h i).bits γ x).congr fun y => by rw [mul_sum, map_sum]⟩

/-- To multiply two entries, go through the possible values of the first. -/
theorem mul [Fintype K] (hχ : χ 1 = 1) (hK : Fintype.card K ≤ 2 ^ w) (hG : 𝒞.IsWord χ D t A G)
    (hH : 𝒞.IsWord χ D' t A H) : 𝒞.IsWord χ (D + D') (t + 1 + w + 1 + w) A fun y x => G y x * H y x := by
  classical
  refine ⟨fun y => 𝒞.mul_mem (hG.mem y) (hH.mem y), fun γ x => ?_⟩
  have zero_test (z : K) : (if z = 0 then 1 else 0) = ∏ γ, (χ (γ * z) + 1) :=
    F2.prod_eq_ite _ _ ⟨fun h => by simp [h], fun h => by_contra fun hz => by simpa [hz, hχ] using h z⁻¹ (mem_univ _)⟩
  have equals (c : K) : HasDepth A (t + 1 + w) fun y => if G y x - c = 0 then 1 else 0 :=
    (HasDepth.prod (s := univ) hK fun γ _ => (hG.bits γ x).add (.const (1 - χ (γ * c)))).congr fun y =>
      (zero_test _).trans (prod_congr rfl fun γ _ => by rw [mul_sub, map_sub]; ring)
  exact (HasDepth.sum_univ hK fun c => (equals c).mul ((hH.bits (γ * c) x).mono (by omega))).congr fun y => by
    simp [sub_eq_zero, mul_assoc]

end Code.IsWord

variable [Algebra F2 K]

/-- Labels on the cube come from two codewords of degree one. -/
theorem Code.exists_extended_pairs (hχ : χ 1 = 1) {a : 𝒞.cube → Y → F2}
    (ha : ∀ c : 𝒞.cube, a c ∈ label fun y => χ (G y c)) :
    ∃ α ∈ 𝒞.degree 1, ∃ β ∈ 𝒞.degree 1, ∀ (c : 𝒞.cube) y, a c y = χ (α c * G y c + β c) := by
  choose α β e using fun c => mem_label.1 (ha c)
  refine ⟨_, 𝒞.extend_mem fun c => algebraMap F2 K (α c), _, 𝒞.extend_mem fun c => algebraMap F2 K (β c), fun c y => ?_⟩
  rw [𝒞.extend_apply, 𝒞.extend_apply, map_add, bit_algebraMap_mul, bit_algebraMap hχ, e]

/-- Labels on the cube are replaced by the bits of a codeword `α G + β` that extends them. It is uniform among all such
codewords, because `β` can absorb any change of `α`. -/
def Replacement.codeword (hχ : χ 1 = 1) (hG : ∀ y, G y ∈ 𝒞.degree D) :
    Replacement (fun c : 𝒞.cube => label fun y => χ (G y c))
      fun p : K × Γ => affineForms fun γ y => χ (γ * G y p.2) where
  rel a b := (∀ c : 𝒞.cube, a c ∈ label fun y => χ (G y c)) ∧ ∃ α ∈ 𝒞.degree 1, ∃ β ∈ 𝒞.degree (1 + D),
    (∀ (c : 𝒞.cube) y, a c y = χ (α c * G y c + β c)) ∧ ∀ p y, b p y = χ (p.1 * (α p.2 * G y p.2 + β p.2))
  mem_old h := h.1
  mem_new := by
    rintro a b ⟨-, α, -, β, -, -, hb⟩ p
    exact label_le_affineForms (apply_mem_affineForms _ (p.1 * α p.2))
      (mem_label.2 ⟨1, χ (p.1 * β p.2), fun y => by simp [hb, mul_add, mul_assoc]⟩)
  total _ ha :=
    let ⟨α, hα, β, hβ, e⟩ := 𝒞.exists_extended_pairs hχ ha
    ⟨_, ha, α, hα, β, 𝒞.degree_mono (Nat.le_add_right 1 D) hβ, e, fun _ _ => rfl⟩
  add := by
    rintro a b a' b' ⟨mem, α, hα, β, hβ, ha, hb⟩ ⟨mem', α', hα', β', hβ', ha', hb'⟩
    refine ⟨fun c => add_mem (mem c) (mem' c), _, add_mem hα hα', _, add_mem hβ hβ', fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    · simp only [Pi.add_apply, ha, ha', hb, hb', ← map_add]
      exact congrArg χ (by ring)
  correct := by
    rintro a b ⟨-, α, -, β, -, ha, hb⟩ y zero c
    rw [ha, ← zero (1, c), hb, one_mul]
  hides := by
    rintro a b ⟨-, α, hα, β, hβ, ha, hb⟩ y a' mem same
    obtain ⟨α', hα', β', -, ha'⟩ := 𝒞.exists_extended_pairs hχ mem
    refine ⟨_, ⟨mem, α', hα', (α - α') * G y + β, add_mem (𝒞.mul_mem (sub_mem hα hα') (hG y)) hβ, fun c y' => ?_,
      fun _ _ => rfl⟩, fun p => ?_⟩
    · have := same c
      simp only [ha, ha', Pi.add_apply, Pi.mul_apply, Pi.sub_apply, sub_mul, map_add, map_sub] at this ⊢
      linear_combination this
    · simp only [hb, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      exact congrArg χ (by ring)

/-- Labels on the cube of a codeword are replaced by labels of the quantities from which it is computed. The decoder
gets them back as part of a codeword, at little more depth. -/
theorem Code.IsWord.replacedBy [Fintype K] [Fintype Γ] (h : 𝒞.IsWord χ D t A G) (hχ : χ 1 = 1)
    (hK : Fintype.card K ≤ 2 ^ w) :
    ReplacedBy (fun c : 𝒞.cube => label fun y => χ (G y c)) (formulas A 0) (Fintype.card (K × Γ) * 2 ^ (w + t))
      fun new old => ∃ E, 𝒞.IsWord χ (1 + D) (t + 1 + w) (new ∪ formulas A (t + t)) E ∧
        ∀ y (c : 𝒞.cube), old y c = χ (E y c) := by
  refine (ReplacedBy.of_formulas (fun (p : K × Γ) γ => h.bits γ p.2) hK).after (.codeword hχ h.mem) le_rfl
    fun a b new hab shallow => ?_
  choose α hα β hβ ha hb using fun y => (hab y).2
  exact ⟨fun y => α y * G y + β y, ⟨fun y => add_mem (𝒞.mul_mem (hα y) (h.mem y)) (hβ y),
    fun γ x => (shallow (γ, x)).congr fun y => (hb y (γ, x) y).symm⟩, fun y c => ha y c y⟩

end LogDepthKeys
