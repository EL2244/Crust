import OptimalRounds.LowMC.Frequencies
import OptimalRounds.LowMC.Parts
import OptimalRounds.LowMC.RandomAffine

/-!
# The S-boxes of one part (Steps 2 to 4 of Proposition 10.7)

Let `y` be one part of the block and `x` the other. The group `𝒩₁` adds affine functions of `y` to the bits of `x`, and
`𝒩₂` adds quadratic ones. The Fourier transform in `x` writes a bias as a combination of sums over sets of values of
`y`, and these groups sort the sets into three kinds.

* Some affine function has a non-zero sum. Such a set almost never gets through the S-boxes.
* Only some quadratic function has. Such a set gets through each S-box with probability at most `β`.
* Every quadratic function sums to zero. Such sets always get through, but by Step 1 they carry almost no bias.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset AESIndependence
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The maps that add affine functions of the bits in `Y` to the other bits. -/
abbrev 𝒩₁ (Y : Finset ι) : Subgroup (Pair ι) := gates Yᶜ (affine Y)

/-- The maps that add quadratic functions of the bits in `Y` to the other bits. -/
abbrev 𝒩₂ (Y : Finset ι) : Subgroup (Pair ι) := gates Yᶜ (square (affine Y))

/-- Let the gates `D` fix `w`. Then the average of `w` over a group `Γ` of maps of the other bits is no longer, in mean
square, than its average over a random conjugate of `D`. The reason is that the conjugates of `D` commute with `D`. -/
theorem sq_norm_avg_le_conjugates (ρ : OrthRep (Pair ι) E) {T : Finset ι} {Ψ : Space (Point ι)} {Γ : Subgroup (Pair ι)}
    (acts : ∀ η ∈ Γ, ActsOn Tᶜ η) {w : E} (fixed : ρ.Fixed (gates T Ψ) w) :
    ‖ρ.avg Γ w‖ ^ 2 ≤ (unif Γ).ex fun η => ‖ρ.avg (gates T Ψ) (ρ η w)‖ ^ 2 := by
  let _ := Fintype.ofFinite Γ
  have each (η : Γ) :
      ⟪ρ η w, w⟫ ≤ (‖ρ.avg (gates T Ψ) (ρ η w)‖ ^ 2 + ‖ρ.avg (gates T Ψ) (ρ (η⁻¹ : Γ) w)‖ ^ 2) / 2 := by
    have moved : ρ.Fixed (gates T (Ψ.map (pull η))) (ρ η.1⁻¹ w) :=
      fixed.map fun γ hγ => by simpa using (mem_gates_map_iff (acts η η.2)).1 hγ
    have split : ⟪ρ η w, w⟫ = ⟪ρ.avg (gates T (Ψ.map (pull η))) w, ρ.avg (gates T Ψ) (ρ η.1⁻¹ w)⟫ := by
      rw [← (ρ.isProjection _).isSymmetric, avg_gates_comm, fixed.avg_eq, moved.inner_avg, ρ.inner_map_left]
    rw [split, ← norm_avg_gates_map ρ T (acts η η.2), Subgroup.coe_inv]
    linarith [norm_sub_sq_real (ρ.avg (gates T (Ψ.map (pull η))) w) (ρ.avg (gates T Ψ) (ρ η.1⁻¹ w)),
      sq_nonneg ‖ρ.avg (gates T (Ψ.map (pull η))) w - ρ.avg (gates T Ψ) (ρ η.1⁻¹ w)‖]
  calc ‖ρ.avg Γ w‖ ^ 2
    _ = (unif Γ).ex fun η => ⟪ρ η w, w⟫ := by
      rw [← (ρ.isProjection Γ).inner_self, real_inner_comm, OrthRep.avg_apply, real_inner_smul_left, sum_inner, ex_unif,
        div_eq_inv_mul]
    _ ≤ _ := Law.ex_mono _ each
    _ = (unif Γ).ex fun η => ‖ρ.avg (gates T Ψ) (ρ η w)‖ ^ 2 := by
      rw [Law.ex_div_const, Law.ex_add, ex_unif_comp law_inv fun η : Γ => ‖ρ.avg (gates T Ψ) (ρ η w)‖ ^ 2]
      ring

end

namespace Part

variable {g rest : ℕ} (y : Part g rest) (π : Perm (Word 3)) (ρ : OrthRep (Pair (Position g rest)) E) {c : ℝ}

/-- The bits of the part, after an affine map and the S-boxes, are the outputs of the layer on affine inputs. -/
theorem pull_layer_bit (η : Pair (Position g rest)) {i : Position g rest} (hi : i ∈ y.bits) :
    pull (y.layer π * η) (bit i) = output (boxLayer fun _ => π) (fun j => pull η (bit j)) i := by
  funext p
  simp [pull_apply, bit, copy_layer, hi, pointwise]

theorem output_congr {Ω : Type} {a a' : Position g rest → Ω → ZMod 2} (same : ∀ j ∈ y.bits, a j = a' j)
    {i : Position g rest} (hi : i ∈ y.bits) : output (boxLayer fun _ => π) a i = output (boxLayer fun _ => π) a' i :=
  (cellwise_boxLayer _).output_congr fun j cell => same j (y.cellOf_mem.1 (cell ▸ y.cellOf_mem.2 hi))

theorem norm_avg_gates_layer (Ψ : Space (Point (Position g rest))) (η : affineOn y.bits) (v : E) :
    ‖ρ.avg (gates y.bitsᶜ Ψ) (ρ (y.layer π) (ρ η v))‖ = ‖ρ.avg (gates y.bitsᶜ (Ψ.map (pull (y.layer π * η)))) v‖ := by
  rw [norm_avg_gates_map ρ _ (by simpa only [compl_compl] using (y.actsOn_layer π).mul η.2.2), ρ.mul_apply]

variable (large : 10 ≤ #y.bits)
include large

/-- **Step 2.** After a random affine map and the S-boxes of `y`, little of `v` is fixed by `𝒩₁`. -/
theorem affine_after_sboxes (price : 1 ≤ c * independentFraction 2 #y.bits (3 * #y.boxes)) (hc : 0 ≤ c) (v : E) :
    ((unif (affineOn y.bits)).ex fun η => ‖ρ.avg (𝒩₁ y.bits) (ρ (y.layer π) (ρ η v))‖ ^ 2) ≤
      3.47 * (1 / 2) ^ #y.bits * ‖v‖ ^ 2 + c * passRate π ^ #y.boxes * ‖ρ.avg (𝒩₁ y.bits) v‖ ^ 2 +
        ‖ρ.avg (𝒩₂ y.bits) v‖ ^ 2 := by
  -- It is enough to test the outputs of a smaller part `z`, and then only its rows of the matrix are conditioned.
  have test (z : Part g rest) (sub : z.bits ⊆ y.bits) {c : ℝ} (price : 1 ≤ c * independentFraction 2 #y.bits #z.bits)
      (W : Functional (Point (Position g rest))) :
      ((unif (affineOn y.bits)).pr fun η => Annihilates W ((affine y.bits).map (pull (y.layer π * η)))) ≤
        c * (unif (Position g rest → affine y.bits)).pr fun a =>
          ∀ i ∈ z.bits, W (output (boxLayer fun _ => π) (fun j => a j) i) = 0 := by
    refine le_trans (Law.pr_mono _ fun η all i hi => ?_)
      (pr_affineOn_le (event := fun a => ∀ i ∈ z.bits, W (output (boxLayer fun _ => π) a i) = 0) sub
        (fun a a' same all i hi => z.output_congr π same hi ▸ all i hi) price)
    rw [← y.pull_layer_bit π η (sub hi)]
    exact annihilates_map_iff.1 all _ (bit_mem_affine (sub hi))
  have := passRate_pos π
  simp only [𝒩₁, norm_avg_gates_layer]
  refine ex_sq_norm_avg_gates_le ρ _ _ _ (by positivity) (by positivity) (fun W sees => ?_)
    (fun W linear quadratic => ?_) v
  · exact (test y subset_rfl (one_le_mul_independentFraction large le_rfl) W).trans
      (mul_le_mul_of_nonneg_left (y.pr_outputs_of_linear π sees) (by norm_num))
  · exact (test ⟨y.boxes, ∅⟩ (by rintro (i | i) <;> simp)
      (by simpa only [card_bits, card_empty, add_zero] using price) W).trans
      (mul_le_mul_of_nonneg_left (pr_outputs_of_quadratic π _ linear quadratic) hc)

/-- **Step 3.** After a random affine map and the S-boxes of `y`, hardly more of `v` is fixed by `𝒩₂` than before. -/
theorem quadratic_after_sboxes (v : E) :
    ((unif (affineOn y.bits)).ex fun η => ‖ρ.avg (𝒩₂ y.bits) (ρ (y.layer π) (ρ η v))‖ ^ 2) ≤
      3.47 * ((1 + 7 / 3 * #y.bits) * (1 / 2) ^ #y.bits) * ‖v‖ ^ 2 + ‖ρ.avg (𝒩₂ y.bits) v‖ ^ 2 := by
  simp only [𝒩₂, norm_avg_gates_layer]
  refine (ex_sq_norm_avg_gates_le ρ _ _ _ (Ψ₁ := square (affine y.bits)) (Ψ₂ := square (affine y.bits))
    (p₁ := 3.47 * ((1 + 7 / 3 * #y.bits) * (1 / 2) ^ #y.bits)) (by positivity) le_rfl (fun W sees => ?_)
    (fun _ yes no => (no yes).elim) v).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (y.pr_products π sees) (by norm_num))
  refine le_trans (Law.pr_mono _ fun η all i i' hi hi' => ?_)
    (pr_affineOn_le (event := fun a => ∀ i i', i ∈ y.bits → i' ∈ y.bits →
        W (output (boxLayer fun _ => π) a i * output (boxLayer fun _ => π) a i') = 0) subset_rfl
      (fun a a' same all i i' hi hi' => by
        rw [← y.output_congr π same hi, ← y.output_congr π same hi', all i i' hi hi'])
      (one_le_mul_independentFraction large le_rfl))
  rw [← y.pull_layer_bit π η hi, ← y.pull_layer_bit π η hi', ← pull_mul]
  exact annihilates_map_iff.1 all _ (Submodule.mul_mem_mul (bit_mem_affine hi) (bit_mem_affine hi'))

/-- **Step 4.** Let `Γ` fix `f`, and let `𝒩₂` fix only a share `Φ₀` of it. Then the S-boxes of `y` and another average
over `Γ_y` shrink `f` by the factor `φ = c β ^ (number of S-boxes)`, up to a small error. Step 2 is used twice, forwards
and backwards through the S-boxes, which is why `φ` bounds the length and not only its square. -/
theorem one_part (price : 1 ≤ c * independentFraction 2 #y.bits (3 * #y.boxes)) (hc : 0 ≤ c) {f : E} {Φ₀ : ℝ}
    (fixed : ρ.Fixed (affinePairs _) f) (rare : ‖ρ.avg (𝒩₂ y.bits) f‖ ^ 2 ≤ Φ₀ * ‖f‖ ^ 2) :
    ‖ρ.avg (affineOn y.bits) (ρ (y.layer π) f)‖ ^ 2 ≤
      ((c * passRate π ^ #y.boxes) ^ 2 + (2 * Φ₀ + 3.47 * (3 + 7 / 3 * #y.bits) * (1 / 2) ^ #y.bits)) * ‖f‖ ^ 2 := by
  have forwards := y.affine_after_sboxes π ρ large price hc f
  have quadratic := y.quadratic_after_sboxes π ρ large f
  have backwards := y.affine_after_sboxes π⁻¹ ρ large price hc (ρ (y.layer π) f)
  simp only [fun η : affineOn y.bits => fixed η η.2.1, Law.ex_const] at forwards quadratic
  -- The vector after the S-boxes is fixed by the gates that add affine functions of their inputs, the paper's `D₋`.
  have undo : ActsOn y.bitsᶜᶜ (y.layer π⁻¹) := by simpa only [compl_compl] using y.actsOn_layer π⁻¹
  have conjugate : ρ.Fixed (gates y.bitsᶜ ((affine y.bits).map (pull (y.layer π⁻¹)))) (ρ (y.layer π) f) :=
    fixed.map fun γ hγ => gates_le_affinePairs disjoint_compl_left (by simpa using (mem_gates_map_iff undo).1 hγ)
  have average := sq_norm_avg_le_conjugates ρ (Γ := affineOn y.bits)
    (fun η hη => by rw [compl_compl]; exact hη.2) conjugate
  simp only [norm_avg_gates_map ρ _ undo] at average
  replace backwards := average.trans backwards
  rw [passRate_inv, OrthRep.norm_map] at backwards
  have nonneg : 0 ≤ c * passRate π ^ #y.boxes := mul_nonneg hc (pow_nonneg (passRate_pos π).le _)
  have error : 0 ≤ (1 / 2 : ℝ) ^ #y.bits * ‖f‖ ^ 2 := by positivity
  have share := (sq_nonneg _).trans rare
  generalize c * passRate π ^ #y.boxes = φ at *
  rcases le_total φ 1 with small | big
  · have linear : ‖ρ.avg (𝒩₁ y.bits) (ρ (y.layer π) f)‖ ^ 2 ≤
        φ * ‖f‖ ^ 2 + 3.47 * ((1 / 2) ^ #y.bits * ‖f‖ ^ 2) + Φ₀ * ‖f‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left ((ρ.isProjection (𝒩₁ y.bits)).sq_norm_le f) nonneg]
    linarith [mul_le_mul_of_nonneg_left linear nonneg, mul_le_of_le_one_left error small,
      mul_le_of_le_one_left share small]
  · have trivial := (ρ.isProjection (affineOn y.bits)).sq_norm_le (ρ (y.layer π) f)
    rw [OrthRep.norm_map] at trivial
    linarith [le_mul_of_one_le_left (sq_nonneg ‖f‖) (one_le_pow₀ (n := 2) big),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) #y.bits) error]

end Part

end OptimalRounds.LowMC
