import OneWayActions.Definitions.LinearGroups

/-!
# Seven matrices in a coset that give elementary matrices in the subgroup

Let a coset of `H` contain matrices `1 + Bᵥᵀ Xᵥ Aᵥ`, and suppose that we control the products `Aᵤ Bᵥᵀ` for `u ≠ v`, but
know next to nothing about the `Xᵥ`. If the product has rank one in one order and vanishes in the other, then the
commutator of the two matrices is a transvection. Three *sources* and three *sinks* give, in this way, the six
elementary matrices of a copy of `SL₃`. A seventh matrix, which commutes with all the others, takes us from the coset to
`H` itself.
-/

noncomputable section
namespace OneWayActions.LinearGroups
open Matrix
open scoped commutatorElement

/-- If `y x = 0`, then a commutator of `1 + x` and `1 + y` is `1 - x y`. -/
theorem val_commutator_of_mul_eq_zero {R : Type} [Ring R] {γ γ' : Rˣ} {x y : R} (hx : γ.val = 1 + x) (hy : γ'.val = 1 + y)
    (zero : y * x = 0) : (⁅γ, γ'⁻¹⁆ : Rˣ).val = 1 - x * y := by
  have inverses : γ'⁻¹.val * γ⁻¹.val = γ'⁻¹.val + γ⁻¹.val - 1 := by
    have h : γ'⁻¹.val * ((γ'.val - 1) * (γ.val - 1)) * γ⁻¹.val = 0 := by
      rw [hx, hy, add_sub_cancel_left, add_sub_cancel_left, zero, mul_zero, zero_mul]
    simp only [mul_sub, sub_mul, mul_one, one_mul, Units.inv_mul_cancel_left, Units.mul_inv, Units.inv_mul,
      Units.mul_inv_cancel_right] at h
    rw [← sub_eq_zero, ← h]
    abel
  calc (⁅γ, γ'⁻¹⁆ : Rˣ).val = γ.val * (γ'⁻¹.val * γ⁻¹.val) * γ'.val := by simp [commutatorElement_def, mul_assoc]
    _ = γ.val + γ'.val - γ.val * γ'.val := by simp [inverses, mul_sub, sub_mul, mul_add, add_mul]
    _ = 1 - x * y := by rw [hx, hy]; noncomm_ring

/-- A factor that commutes with both members drops out of a commutator. -/
theorem commutator_mul_inv_of_commute {G : Type} [Group G] {g γ γ' : G} (h : Commute g γ) (h' : Commute g γ') :
    ⁅γ * g⁻¹, (γ' * g⁻¹)⁻¹⁆ = ⁅γ, γ'⁻¹⁆ :=
  calc ⁅γ * g⁻¹, (γ' * g⁻¹)⁻¹⁆ = γ * γ'⁻¹ * (g * (γ⁻¹ * γ') * g⁻¹) := by simp [commutatorElement_def, mul_assoc]
    _ = ⁅γ, γ'⁻¹⁆ := by rw [(h.inv_right.mul_right h').eq]; simp [commutatorElement_def, mul_assoc]

variable {E : Type} [Field E] {m k : ℕ}

/-- Up to scaling, the functionals `d` are dual to the vectors `c`, and `H` contains the six elementary matrices that they
define. -/
structure HasElementary (H : Subgroup (GL (Fin m) E)) (c d : Fin 3 → Fin m → E) : Prop where
  dual : ∀ a b, d a ⬝ᵥ c b = 0 ↔ a ≠ b
  mem : ∀ a b, a ≠ b → ∃ h ∈ H, h.val = 1 + vecMulVec (c a) (d b)

namespace HasElementary
variable {H H' : Subgroup (GL (Fin m) E)} {c d : Fin 3 → Fin m → E}

theorem mono (h : HasElementary H c d) (le : H ≤ H') : HasElementary H' c d :=
  ⟨h.dual, fun a b ne => (h.mem a b ne).imp fun _ => And.imp_left fun mem => le mem⟩

theorem dot_self_ne_zero (h : HasElementary H c d) (a : Fin 3) : d a ⬝ᵥ c a ≠ 0 := fun zero => (h.dual a a).1 zero rfl

theorem vecMulVec_ne_zero (h : HasElementary H c d) (a b : Fin 3) : vecMulVec (c a) (d b) ≠ 0 :=
  Matrix.vecMulVec_ne_zero (fun zero => h.dot_self_ne_zero a (by simp [zero]))
    fun zero => h.dot_self_ne_zero b (by simp [zero])

/-- Each elementary matrix is a commutator of two others, so they survive all the way down the derived series. -/
theorem exists_mem_derivedSeries (h : HasElementary H c d) (n : ℕ) {a b : Fin 3} (ne : a ≠ b) :
    ∃ g ∈ derivedSeries H n, ∃ t : E, t ≠ 0 ∧ g.val.val = 1 + t • vecMulVec (c a) (d b) := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨g, mem, eq⟩ := h.mem a b ne
    exact ⟨⟨g, mem⟩, Subgroup.mem_top _, 1, one_ne_zero, by rw [one_smul, ← eq]⟩
  | succ n ih =>
    obtain ⟨i, ai, ib⟩ := (by decide : ∀ a b : Fin 3, ∃ i, a ≠ i ∧ i ≠ b) a b
    obtain ⟨g, mem, s, hs, eq⟩ := ih ai
    obtain ⟨g', mem', t, ht, eq'⟩ := ih ib
    refine ⟨⁅g, g'⁻¹⁆, Subgroup.commutator_mem_commutator mem (inv_mem mem'), -(t * (s * d i ⬝ᵥ c i)),
      neg_ne_zero.2 (mul_ne_zero ht (mul_ne_zero hs (h.dot_self_ne_zero i))), ?_⟩
    refine (val_commutator_of_mul_eq_zero eq eq' ?_).trans ?_
    · simp [vecMulVec_mul_vecMulVec, (h.dual b a).2 ne.symm]
    · simp [vecMulVec_mul_vecMulVec, smul_smul, sub_eq_add_neg]

/-- **A group with all six elementary matrices is not solvable.** -/
theorem not_isSolvable (h : HasElementary H c d) : ¬Group.IsSolvable H := by
  rintro ⟨n, trivial⟩
  obtain ⟨g, mem, t, ht, eq⟩ := h.exists_mem_derivedSeries n (a := 0) (b := 1) (by decide)
  obtain rfl : g = 1 := by simpa [trivial] using mem
  exact smul_ne_zero ht (h.vecMulVec_ne_zero 0 1) (left_eq_add.1 eq)

end HasElementary

/-! ## The pattern -/

/-- Three sources, three sinks, and one more. -/
abbrev Vertex : Type := Option (Fin 3 ⊕ Fin 3)

@[match_pattern] abbrev source (a : Fin 3) : Vertex := some (.inl a)
@[match_pattern] abbrev sink (b : Fin 3) : Vertex := some (.inr b)

/-- Every source meets every sink. In the other order, a sink meets only its own source. -/
def pattern : Vertex → Vertex → E
  | source _, sink _ => -1
  | sink b, source a => if b = a then 1 else 0
  | _, _ => 0

/-- **The pattern gives elementary matrices.** All the products are multiples of one matrix `e lᵀ` of rank one, and all that
we need of each `Xᵥ` is that `lᵀ Xᵥ e` is not zero. -/
theorem hasElementary_of_pattern {H : Subgroup (GL (Fin m) E)} {γ : Vertex → GL (Fin m) E}
    (coset : ∀ u v, γ u * (γ v)⁻¹ ∈ H) {A B : Vertex → Matrix (Fin k) (Fin m) E} {X : Vertex → Matrix (Fin k) (Fin k) E}
    (form : ∀ v, (γ v).val = 1 + (B v)ᵀ * X v * A v) {l e : Fin k → E} (entry : ∀ v, l ⬝ᵥ X v *ᵥ e ≠ 0)
    (products : ∀ u v, u ≠ v → A u * (B v)ᵀ = (pattern u v : E) • vecMulVec e l) :
    HasElementary H (fun a => (X (source a) *ᵥ e) ᵥ* B (source a)) fun b => l ᵥ* X (sink b) ᵥ* A (sink b) := by
  have mul (u v : Vertex) (ne : u ≠ v) : (B u)ᵀ * X u * A u * ((B v)ᵀ * X v * A v) =
      (pattern u v : E) • vecMulVec ((X u *ᵥ e) ᵥ* B u) (l ᵥ* X v ᵥ* A v) :=
    calc _ = (B u)ᵀ * (X u * (A u * (B v)ᵀ * X v * A v)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        simp only [products u v ne, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec, mulVec_transpose]
  have dot (u v : Vertex) (ne : u ≠ v) : (l ᵥ* X u ᵥ* A u) ⬝ᵥ (X v *ᵥ e) ᵥ* B v =
      pattern u v * ((l ⬝ᵥ X u *ᵥ e) * (l ⬝ᵥ X v *ᵥ e)) := by
    rw [← mulVec_transpose (B v), dotProduct_mulVec _ (B v)ᵀ, vecMul_vecMul _ (A u), products u v ne, vecMul_smul,
      vecMul_vecMulVec, smul_dotProduct, smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul, smul_eq_mul]
  have commutes (v : Fin 3 ⊕ Fin 3) : Commute (γ none) (γ (some v)) := by
    have zero : pattern (some v) none = (0 : E) := by cases v <;> rfl
    refine Units.ext ?_
    simp only [Units.val_mul, form, mul_add, add_mul, one_mul, mul_one]
    rw [mul none (some v) nofun, mul (some v) none nofun, zero, show pattern none (some v) = (0 : E) from rfl, zero_smul,
      zero_smul]
    abel
  refine ⟨fun b a => ?_, fun a b ne => ⟨⁅γ (source a), (γ (sink b))⁻¹⁆, ?_, ?_⟩⟩
  · rw [dot (sink b) (source a) nofun]
    simp [pattern, entry]
  · rw [← commutator_mul_inv_of_commute (commutes _) (commutes _), commutatorElement_def, inv_inv]
    exact mul_mem (mul_mem (mul_mem (coset _ _) (inv_mem (coset _ _))) (inv_mem (coset _ _))) (coset _ _)
  · rw [val_commutator_of_mul_eq_zero (form _) (form _) ((mul (sink b) (source a) nofun).trans (by simp [pattern, ne.symm])),
      mul (source a) (sink b) nofun]
    simp [pattern]

end OneWayActions.LinearGroups
