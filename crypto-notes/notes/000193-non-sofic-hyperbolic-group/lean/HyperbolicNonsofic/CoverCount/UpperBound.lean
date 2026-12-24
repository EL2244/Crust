import HyperbolicNonsofic.CoverCount.LinearAlgebra
import HyperbolicNonsofic.CoverCount.Lines

/-!
# If the lamps go out, the code is small (Section 6.2)

A codeword is determined by its values on the lit triangles. The product of two codewords is a cycle, so its sum over
the lit triangles does not change when switches are pressed. If nearly all the lamps go out, the code is therefore
nearly orthogonal to itself, and has little more than half a dimension for each lit triangle.

The paper bounds the rank of this dot product. Equivalently, we use that its radical contains every codeword that
vanishes on the lamps left on.
-/

noncomputable section

namespace HyperbolicNonsofic

open Equiv Finset LinearCode

variable {I : Finset K} {J : Type} {p : Edge → Perm J} {f f' : G × J → K}

/-- The triangles on which `φ` is `1`. -/
def litTriangles (I : Finset K) : Finset G := {g | ∀ i, g.x i ∈ I}

/-- One triangle in eight is lit. -/
theorem card_litTriangles (hI : IsHalf I) : 8 * #(litTriangles I) = Fintype.card G := by
  have : #(litTriangles I) = #((Fintype.piFinset fun _ : Fin 3 => I) ×ˢ (univ : Finset (Fin 4 → K))) :=
    card_equiv ⟨fun g => (g.x, g.z), Function.uncurry G.mk, fun _ => rfl, fun _ => rfl⟩ fun g =>
      show _ ↔ (g.x, g.z) ∈ _ by simp [litTriangles]
  rw [this, card_product, Fintype.card_piFinset_const, hI, card_univ, Fintype.card_fun, card_K, card_G]
  norm_num

/-- A codeword that vanishes on half of a line vanishes on all of it. -/
theorem interpolate_line (hI : IsHalf I) (hf : f ∈ code p) (i : Fin 3) {ω : G × J}
    (h : ∀ t ∈ I, f (line p i ω t) = 0) : f ω = 0 := by
  have : f ∘ line p i ω = 0 :=
    eq_zero_of_mem_reedSolomon Function.injective_id (mem_lineCode_of_mem_code hf i ω) (Eq.ge hI) h
  simpa using congrFun this (ω.1.x i)

/-- **Lemma 6.4.** A codeword that vanishes on the lit triangles is zero, by interpolating three times. -/
theorem eq_zero_of_vanishes_on_lit (hI : IsHalf I) (hf : f ∈ code p) (h : ∀ ω, ω.1 ∈ litTriangles I → f ω = 0) :
    f = 0 := by
  ext ω
  refine interpolate_line hI hf 0 fun t₀ h₀ => ?_
  refine interpolate_line hI hf 1 fun t₁ h₁ => ?_
  refine interpolate_line hI hf 2 fun t₂ h₂ => ?_
  exact h _ (by simp [litTriangles, Fin.forall_fin_succ, h₀, h₁, h₂])

/-- The paper's `δβ`: the number of toggled edges along a lift, modulo 2. -/
def toggles (p : Edge → Perm J) (β : Edge → J → ZMod 2) (ω : G × J) : ZMod 2 :=
  ∑ i, β (edge ω.1 i) (entry p i ω.1 ω.2)

variable [Fintype J] [DecidableEq J]

/-- The lifts whose lamps are on after toggling. Their number is the paper's `D`. -/
def lampsOn (I : Finset K) (p : Edge → Perm J) (β : Edge → J → ZMod 2) : Finset (G × J) :=
  {ω | toggles p β ω ≠ φ I ω.1}

/-- The dot product of two codewords over the lamps that are on is the same before and after toggling. -/
theorem sum_lit_eq_sum_lampsOn (hf : f ∈ code p) (hf' : f' ∈ code p) (β : Edge → J → ZMod 2) :
    ∑ ω ∈ litTriangles I ×ˢ univ, f ω * f' ω = ∑ ω ∈ lampsOn I p β, f ω * f' ω := by
  let ι := algebraMap (ZMod 2) K
  have cycle : ∑ ω, ι (toggles p β ω) * (f ω * f' ω) = 0 := by
    simp only [toggles, map_sum, sum_mul]
    exact sum_comm.trans <| sum_eq_zero fun i _ =>
      product_is_cycle (mem_lineCode_of_mem_code hf i) (mem_lineCode_of_mem_code hf' i) fun e j => ι (β e j)
  have parity : ∀ a b : ZMod 2, a + b = if a ≠ b then 1 else 0 := by decide
  calc _ = ∑ ω, ι (φ I ω.1) * (f ω * f' ω) := by
        simp only [φ, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul, ← sum_filter]
        exact sum_congr (by ext; simp [litTriangles]) fun _ _ => rfl
    _ = ∑ ω, ι (toggles p β ω + φ I ω.1) * (f ω * f' ω) := by
        simp only [map_add, add_mul, sum_add_distrib, cycle, zero_add]
    _ = _ := by simp only [parity, apply_ite ι, map_one, map_zero, ite_mul, one_mul, zero_mul, lampsOn, sum_filter]

/-- **Lemma 6.5.** -/
theorem code_is_small (hI : IsHalf I) (p : Edge → Perm J) (β : Edge → J → ZMod 2) :
    2 * dim (code p) ≤ (Fintype.card (G × J) / 8 + #(lampsOn I p β) : ℚ) := by
  have count : Fintype.card (G × J) / 8 = (#(litTriangles I ×ˢ (univ : Finset J)) : ℚ) := by
    rw [Fintype.card_prod, ← card_litTriangles hI, card_product, card_univ]
    push_cast
    ring
  rw [count]
  norm_cast
  refine two_mul_dim_le_of_radical
    (fun f hf h => eq_zero_of_vanishes_on_lit hI hf fun ω lit => h ω (mem_product.2 ⟨lit, mem_univ _⟩))
    fun f hf f' hf' h => ?_
  rw [sum_lit_eq_sum_lampsOn hf hf' β]
  exact sum_eq_zero fun ω hω => by rw [h ω hω, mul_zero]

end HyperbolicNonsofic
