import Vrf.Symmetric.Keys.Statement.Stages
import Vrf.Math.UnifHom
/-! # Random linear rows take independent values at affinely independent points -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Finset
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {Ω ι K A : Type} {m : ℕ}

theorem ofReal_mass (p : PMF Ω) (E : Ω → Prop) : ENNReal.ofReal (mass p {w | E w}) = mean p fun w => ind (E w) := by
  rw [mass, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
theorem mass_eq (p : PMF Ω) (E : Ω → Prop) : mass p {w | E w} = (mean p fun w => ind (E w)).toReal := by rw [mass, mean_ind]
theorem mass_nonneg (p : PMF Ω) (T : Set Ω) : 0 ≤ mass p T := ENNReal.toReal_nonneg
theorem mass_le_one (p : PMF Ω) (E : Ω → Prop) : mass p {w | E w} ≤ 1 := by
  rw [mass_eq]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using mean_ind_le_one p E)
theorem mass_mono (p : PMF Ω) {E E' : Ω → Prop} (h : ∀ w, E w → E' w) : mass p {w | E w} ≤ mass p {w | E' w} := by
  simp only [mass_eq]; exact ENNReal.toReal_mono (mean_ind_ne_top _ _) (mean_ind_mono p fun w _ => h w)
theorem mass_sum (p : PMF Ω) (s : Finset ι) (E : ι → Ω → Prop) : mass p {w | ∃ i ∈ s, E i w} ≤ ∑ i ∈ s, mass p {w | E i w} := by
  simp only [mass_eq]
  rw [← ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _, ← mean_sum]
  refine ENNReal.toReal_mono ?_ (mean_mono p fun w _ => ind_exists_mem_le s (E · w))
  rw [mean_sum]; exact ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _
theorem mass_union (p : PMF Ω) (s : Finset ι) (E : ι → Ω → Prop) {b : ℝ} (h : ∀ i ∈ s, mass p {w | E i w} ≤ b) :
    mass p {w | ∃ i ∈ s, E i w} ≤ s.card * b := (mass_sum p s E).trans (by simpa using sum_le_card_nsmul s _ b h)
theorem mass_hom {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] (φ : G →+ H) (h : Function.Surjective φ)
    (E : H → Prop) : mass (unif G) {g | E (φ g)} = mass (unif H) {y | E y} := by
  simp only [mass_eq]; rw [← Math.unif_map_hom φ h, mean_map]
theorem mass_point [Fintype Ω] [Nonempty Ω] (c : Ω) : mass (unif Ω) {w | w = c} = (Fintype.card Ω : ℝ)⁻¹ := by
  rw [mass_eq, mean_ind_eq]; simp

variable [AddCommGroup A] [Module F2 A]
theorem onto [Fintype ι] {ψ : ι → Module.Dual F2 A} (h : LinearIndependent F2 ψ) : Function.Surjective (LinearMap.pi ψ) := by
  by_contra c
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mt LinearMap.range_eq_top.1 c))
  have := Fintype.linearIndependent_iff.1 h (fun i => f fun j => if i = j then 1 else 0) (LinearMap.ext fun a => by
    have := hf (LinearMap.mem_range_self _ a)
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
    simpa [mul_comm] using this)
  exact f0 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [this])
/-- The value at a point with offset `z` and linear form `φ` on each row. -/
def rowsAt (z : Bits m) (φ : Module.Dual F2 A) (M : Fin m → A) : Bits m := fun i => z i + φ (M i)
variable [Fintype A]
theorem same_le [Fintype ι] {ψ : ι → Module.Dual F2 A} (h : AffineIndependent F2 ψ) (z : ι → Bits m) :
    mass (unif (Fin m → A)) {M | ∃ y, ∀ i, rowsAt (z i) (ψ i) M = y} ≤ 1 / 2 ^ (m * (Fintype.card ι - 1)) := by
  rcases isEmpty_or_nonempty ι with e | ⟨⟨i₀⟩⟩
  · exact (mass_le_one _ _).trans (by simp)
  have on := onto ((affineIndependent_iff_linearIndependent_vsub F2 ψ i₀).1 h)
  set Φ := LinearMap.pi (R := F2) fun i : {i // i ≠ i₀} => (ψ i -ᵥ ψ i₀ : Module.Dual F2 A)
  have := mass_hom (Φ.toAddMonoidHom.compLeft (Fin m)) (Function.Surjective.comp_left on)
    (· = fun j (i : {i // i ≠ i₀}) => z i₀ j - z i j)
  refine le_trans ?_ (this.trans_le ?_)
  · refine mass_mono _ fun M ⟨y, hy⟩ => ?_
    funext j i
    have a := congrFun ((hy i).trans (hy i₀).symm) j
    simp only [rowsAt] at a
    show ψ i (M j) - ψ i₀ (M j) = _
    linear_combination a
  · rw [mass_point]; simp [← pow_mul, mul_comm]
/-- Sets of `t` independent points with one value. -/
theorem free_le (φ : K → Module.Dual F2 A) (z : K → Bits m) (S : Finset K) (t : ℕ) :
    mass (unif (Fin m → A)) {M | ∃ U ∈ S.powersetCard t, AffineIndependent F2 (fun k : U => φ k) ∧
      ∃ y, ∀ k ∈ U, rowsAt (z k) (φ k) M = y} ≤ S.card ^ t / t.factorial / 2 ^ (m * (t - 1)) := by
  refine (mass_union _ _ _ (b := 1 / 2 ^ (m * (t - 1))) fun U hU => ?_).trans ?_
  · by_cases h : AffineIndependent F2 fun k : U => φ k
    · refine (mass_mono _ fun M ⟨_, y, hy⟩ => ⟨y, fun k => hy k k.2⟩).trans ((same_le h fun k => z k).trans_eq ?_)
      rw [Fintype.card_coe, (mem_powersetCard.1 hU).2]
    · simp [h, mass]
  · rw [card_powersetCard, mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
theorem pair_le {φ φ' : Module.Dual F2 A} (h : φ ≠ φ') (z z' : Bits m) :
    mass (unif (Fin m → A)) {M | rowsAt z φ M = rowsAt z' φ' M} ≤ 1 / 2 ^ m := by
  have := same_le (m := m) (affineIndependent_of_ne F2 h) ![z, z']
  rw [Fintype.card_fin, show m * (2 - 1) = m by simp] at this
  refine le_trans (mass_mono _ fun M e => ⟨rowsAt z' φ' M, fun i => ?_⟩) this
  fin_cases i <;> simp [e]
/-- More than `2 ^ r` different points hold `r + 2` affinely independent ones. -/
theorem exists_free {φ : K → Module.Dual F2 A} (hφ : φ.Injective) (S : Finset K) {r : ℕ} (h : 2 ^ r < S.card) :
    ∃ U ∈ S.powersetCard (r + 2), AffineIndependent F2 fun k : U => φ k := by
  obtain ⟨T, hT, span, free⟩ := exists_affineIndependent F2 (Module.Dual F2 A) (φ '' S)
  have fin : T.Finite := ((S.finite_toSet).image φ).subset hT
  lift T to Finset (Module.Dual F2 A) using fin
  have big : r + 2 ≤ T.card := by
    by_contra c
    obtain ⟨k₀, hk₀⟩ : S.Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
    have : Finite (Module.Dual F2 A) := Finite.of_injective _ DFunLike.coe_injective
    have mem (k) (hk : k ∈ S) : φ k ∈ affineSpan F2 (T : Set _) := span ▸ mem_affineSpan F2 (Set.mem_image_of_mem φ hk)
    have d : Module.finrank F2 (vectorSpan F2 (T : Set (Module.Dual F2 A))) ≤ r := by
      have ne : T.card ≠ 0 := fun e => by
        have := mem k₀ hk₀; rw [card_eq_zero.1 e, coe_empty, AffineSubspace.span_empty] at this; exact AffineSubspace.notMem_bot _ _ _ this
      have := finrank_vectorSpan_image_finset_le F2 id T (n := T.card - 1) (by omega)
      rw [image_id] at this; omega
    have := Nat.card_le_card_of_injective (fun k : S => (⟨φ k - φ k₀, by
      rw [← direction_affineSpan]; exact AffineSubspace.vsub_mem_direction (mem k k.2) (mem k₀ hk₀)⟩ : vectorSpan F2 (T : Set (Module.Dual F2 A))))
      fun a b e => Subtype.ext (hφ (sub_left_injective (congrArg Subtype.val e)))
    rw [Module.natCard_eq_pow_finrank (K := F2) (V := vectorSpan F2 (T : Set (Module.Dual F2 A)))] at this
    have := this.trans (Nat.pow_le_pow_right (by simp) d)
    simp at this; omega
  obtain ⟨T', sub, card⟩ := exists_subset_card_eq big
  refine ⟨T'.preimage φ hφ.injOn, mem_powersetCard.2 ⟨fun k hk => ?_, ?_⟩, ?_⟩
  · obtain ⟨k', hk', e⟩ := hT (sub (mem_preimage.1 hk)); exact hφ e ▸ hk'
  · rw [card_preimage, filter_true_of_mem fun x hx => Set.image_subset_range _ _ (hT (sub hx)), card]
  · let e : T'.preimage φ hφ.injOn ↪ (T : Set (Module.Dual F2 A)) :=
      ⟨fun k => ⟨φ k, sub (mem_preimage.1 k.2)⟩, fun a b e => Subtype.ext (hφ (Subtype.mk.inj e))⟩
    exact free.comp_embedding e
end Vrf.Symmetric.Keys
