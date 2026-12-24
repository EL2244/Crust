import EKEX.Basic
import Shared.Algebra.Codes.Dual

/-! # Undoing isotropic reductions

On each of the pairs `G` of coordinates we use the basis l = (1, ι), l' = (1, -ι) / 2. A self-orthogonal code that takes
all values along the l' is determined by its isotropic reduction `Z` at these pairs and two matrices `y` and `x`. The paper
uses this twice: to run a reduction backwards, and to encode a code by a header and a body. -/

noncomputable section
namespace EKEX.Run
open Matrix
variable {p : ℕ} [Modulus p] {R G : Type}

/-- The vector `u + ∑ a k • l k + ∑ a' k • l' k`. -/
def vec (u : R → ZMod p) (a a' : G → ZMod p) : (G × Bool) ⊕ R → ZMod p :=
  Sum.elim (fun k => if k.2 then ι * (a k.1 - a' k.1 / 2) else a k.1 + a' k.1 / 2) u

/-- The coefficients of the l'. They are the dot products with the l. -/
def across (v : (G × Bool) ⊕ R → ZMod p) (k : G) : ZMod p := v (.inl (k, false)) + ι * v (.inl (k, true))

variable {u v : R → ZMod p} {a a' b b' : G → ZMod p}

theorem vec_add : vec u a a' + vec v b b' = vec (u + v) (a + b) (a' + b') := by
  ext (⟨k, _ | _⟩ | i) <;> simp [vec] <;> ring

theorem vec_smul (c : ZMod p) : c • vec u a a' = vec (c • u) (c • a) (c • a') := by
  ext (⟨k, _ | _⟩ | i) <;> simp [vec] <;> ring

theorem vec_sub : vec u a a' - vec v b b' = vec (u - v) (a - b) (a' - b') := by
  rw [sub_eq_iff_eq_add, vec_add]; simp

@[simp] theorem vec_zero : vec (0 : R → ZMod p) (0 : G → ZMod p) 0 = 0 := by ext (k | i) <;> simp [vec]

@[simp] theorem across_vec : across (vec u a a') = a' := by
  ext k
  have := mul_inv_cancel₀ (two_ne_zero (α := ZMod p))
  simp only [across, vec, Sum.elim_inl, Bool.false_eq_true, ite_false, ite_true]
  linear_combination (a k - a' k / 2) * Modulus.ι_mul_ι (p := p) + a' k * this

theorem exists_vec (z : (G × Bool) ⊕ R → ZMod p) : ∃ u a a', z = vec u a a' := by
  refine ⟨z ∘ Sum.inr, fun k => z (.inl (k, false)) - across z k / 2, across z, ?_⟩
  have := mul_inv_cancel₀ (two_ne_zero (α := ZMod p))
  ext (⟨k, _ | _⟩ | i)
  · simp [vec]
  · simp only [vec, across, Sum.elim_inl, ite_true]
    linear_combination z (.inl (k, true)) * Modulus.ι_mul_ι (p := p) +
      ι * (z (.inl (k, false)) + ι * z (.inl (k, true))) * this
  · rfl

/-- The isotropic reduction at all the pairs. -/
def reduce (Y : Code p ((G × Bool) ⊕ R)) : Code p R where
  carrier := {u | ∃ a, vec u a 0 ∈ Y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simpa [vec_add] using Y.add_mem ha hb⟩
  smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c • a, by simpa [vec_smul] using Y.smul_mem c ha⟩

theorem mem_reduce {Y : Code p ((G × Bool) ⊕ R)} : u ∈ reduce Y ↔ ∃ a, vec u a 0 ∈ Y := Iff.rfl

variable [Fintype R] [Fintype G]

theorem vec_dot (z : (G × Bool) ⊕ R → ZMod p) : vec u a 0 ⬝ᵥ z = a ⬝ᵥ across z + u ⬝ᵥ z ∘ Sum.inr := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact congrArg₂ _ (Finset.sum_congr rfl fun k _ => by simp [vec, across]; ring) rfl

theorem vec_dot_vec : vec u a a' ⬝ᵥ vec v b b' = a ⬝ᵥ b' + a' ⬝ᵥ b + u ⬝ᵥ v := by
  have := mul_inv_cancel₀ (two_ne_zero (α := ZMod p))
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) rfl
  simp only [Fintype.sum_bool, vec, Sum.elim_inl, Bool.false_eq_true, ite_false, ite_true]
  linear_combination (a k - a' k / 2) * (b k - b' k / 2) * Modulus.ι_mul_ι (p := p) + (a k * b' k + a' k * b k) * this

/-- The two matrices `y` and `x`. -/
abbrev Shear (p : ℕ) (R G : Type) : Type := Matrix G R (ZMod p) × Matrix G G (ZMod p)

/-- The condition under which they give a self-orthogonal code. -/
def Skew (t : Shear p R G) : Prop := ∀ i j, t.2 i j + t.2 j i + t.1 i ⬝ᵥ t.1 j = 0

/-- The codeword over `u ∈ Z` with the coefficients `a'` along the l'. -/
def shear (Z : Code p R) (t : Shear p R G) : Z × (G → ZMod p) →ₗ[ZMod p] (G × Bool) ⊕ R → ZMod p where
  toFun w := vec (w.1.1 + w.2 ᵥ* t.1) (w.2 ᵥ* t.2 - t.1 *ᵥ w.1.1) w.2
  map_add' w w' := by
    simp only [vec_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_vecMul, mulVec_add]
    congr 1 <;> abel
  map_smul' c w := by simp [vec_smul, smul_vecMul, mulVec_smul, smul_sub]

def lift (Z : Code p R) (t : Shear p R G) : Code p ((G × Bool) ⊕ R) := LinearMap.range (shear Z t)

variable {Z : Code p R} {t t' : Shear p R G} {Y : Code p ((G × Bool) ⊕ R)}

theorem mem_lift {z} : z ∈ lift Z t ↔ ∃ u ∈ Z, ∃ a', vec (u + a' ᵥ* t.1) (a' ᵥ* t.2 - t.1 *ᵥ u) a' = z :=
  ⟨fun ⟨w, h⟩ => ⟨_, w.1.2, _, h⟩, fun ⟨u, hu, a', h⟩ => ⟨(⟨u, hu⟩, a'), h⟩⟩

theorem lift_mem (hu : u ∈ Z) : vec u (-(t.1 *ᵥ u)) 0 ∈ lift Z t := mem_lift.2 ⟨u, hu, 0, by simp⟩

theorem vec_mem_lift : vec u a 0 ∈ lift Z t ↔ u ∈ Z ∧ a = -(t.1 *ᵥ u) := by
  refine ⟨fun h => ?_, fun h => h.2 ▸ lift_mem h.1⟩
  obtain ⟨v, hv, a', e⟩ := mem_lift.1 h
  obtain rfl : a' = 0 := by simpa using congrArg across e
  obtain rfl : v = u := funext fun i => by simpa [vec] using congrFun e (.inr i)
  exact ⟨hv, funext fun k => by simpa [vec] using (congrFun e (.inl (k, false))).symm⟩

@[simp] theorem reduce_lift : reduce (lift Z t) = Z := by
  ext u; simp [mem_reduce, vec_mem_lift]

theorem selfOrthogonal_lift {k : ℕ} (hZ : SelfOrthogonal k Z) (skew : Skew t) :
    SelfOrthogonal (k + Fintype.card G) (lift Z t) := by
  constructor
  · rintro _ ⟨⟨v, b⟩, rfl⟩ _ ⟨⟨u, a⟩, rfl⟩
    have zero : t.2 + t.2ᵀ + t.1 * t.1ᵀ = 0 := Matrix.ext skew
    have form : a ⬝ᵥ (t.2 + t.2ᵀ + t.1 * t.1ᵀ) *ᵥ b = 0 := by simp [zero]
    simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec, mulVec_transpose] at form
    have swap : t.1 *ᵥ u.1 ⬝ᵥ b = u.1 ⬝ᵥ b ᵥ* t.1 := by rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    show vec _ _ _ ⬝ᵥ vec _ _ _ = 0
    simp only [vec_dot_vec, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, ← dotProduct_mulVec]
    linear_combination form - swap + hZ.1 v.2 u.1 u.2
  · have inj : Function.Injective (shear Z t) := fun w w' (e : vec _ _ _ = vec _ _ _) => by
      have second : w.2 = w'.2 := by simpa using congrArg across e
      have first : w.1.1 + w.2 ᵥ* t.1 = w'.1.1 + w'.2 ᵥ* t.1 := congrArg (· ∘ Sum.inr) e
      exact Prod.ext (Subtype.ext (by simpa [second] using first)) second
    refine (LinearMap.finrank_range_of_inj inj).trans ?_
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← hZ.2]

variable [DecidableEq G]

/-- The rows of `t` give codewords of `Y`: the first part of the systematic basis. -/
def Rows (Y : Code p ((G × Bool) ⊕ R)) (t : Shear p R G) : Prop := ∀ i, vec (t.1 i) (t.2 i) (Pi.single i 1) ∈ Y

theorem rows_lift : Rows (lift Z t) t := fun i =>
  mem_lift.2 ⟨0, Z.zero_mem, Pi.single i 1, by rw [mulVec_zero, sub_zero, zero_add, single_one_vecMul, single_one_vecMul]; rfl⟩

theorem Rows.mem (h : Rows Y t) (a' : G → ZMod p) : vec (a' ᵥ* t.1) (a' ᵥ* t.2) a' ∈ Y := by
  rw [pi_eq_sum_univ' a']
  refine Finset.sum_induction _ (fun a' => vec (a' ᵥ* t.1) (a' ᵥ* t.2) a' ∈ Y) (fun a b ha hb => ?_) (by simp) fun i _ => ?_
  · simpa only [vec_add, add_vecMul] using Y.add_mem ha hb
  · rw [smul_vecMul, smul_vecMul, ← vec_smul, single_one_vecMul, single_one_vecMul]
    exact Y.smul_mem _ (h i)

theorem Rows.skew (h : Rows Y t) (so : Y ≤ Y.dual) : Skew t := fun i j => by
  simpa [vec_dot_vec] using so (h j) _ (h i)

/-- Over a codeword of the reduction there is only one codeword with no part along the l'. -/
theorem Rows.along (h : Rows Y t) (so : Y ≤ Y.dual) (mem : vec u a 0 ∈ Y) : a = -(t.1 *ᵥ u) := by
  ext i
  exact eq_neg_of_add_eq_zero_left (by simpa [vec_dot_vec, mulVec] using so mem _ (h i))

theorem Rows.lift_le (h : Rows Y t) (low : ∀ u ∈ Z, vec u (-(t.1 *ᵥ u)) 0 ∈ Y) : lift Z t ≤ Y := by
  intro z hz
  obtain ⟨u, hu, a', rfl⟩ := mem_lift.1 hz
  simpa [vec_add, neg_add_eq_sub] using Y.add_mem (low u hu) (h.mem a')

theorem Rows.lift_eq (h : Rows Y t) (so : Y ≤ Y.dual) : lift (reduce Y) t = Y := by
  refine le_antisymm (h.lift_le fun u ⟨a, mem⟩ => h.along so mem ▸ mem) fun z hz => ?_
  obtain ⟨u, a, a', rfl⟩ := exists_vec z
  have mem := Y.sub_mem hz (h.mem a')
  rw [vec_sub, sub_self] at mem
  refine mem_lift.2 ⟨_, ⟨_, mem⟩, a', ?_⟩
  rw [sub_add_cancel, sub_eq_add_neg, ← h.along so mem, add_sub_cancel]

theorem Rows.sub_mem (h : Rows Y t) (h' : Rows Y t') (i : G) : vec (t.1 i - t'.1 i) (t.2 i - t'.2 i) 0 ∈ Y := by
  simpa [vec_sub] using Y.sub_mem (h i) (h' i)

/-- A code has such rows unless its dual contains a combination of the l. -/
theorem exists_rows (general : ∀ a, vec 0 a 0 ∈ Y.dual → a = 0) : ∃ t, Rows Y t := by
  let f : ((G × Bool) ⊕ R → ZMod p) →ₗ[ZMod p] G → ZMod p :=
    ⟨⟨across, fun _ _ => by ext; simp [across]; ring⟩, fun _ _ => by ext; simp [across]; ring⟩
  have (i : G) : ∃ u a, vec u a (Pi.single i 1) ∈ Y := by
    obtain ⟨z, hz, e⟩ : Pi.single i 1 ∈ Y.map f := LinearCode.mem_iff_forall_dual.2 fun a ha => by
      rw [general a fun z hz => ?_, zero_dotProduct]
      rw [dotProduct_comm, vec_dot, zero_dotProduct, add_zero, dotProduct_comm]
      exact ha _ ⟨z, hz, rfl⟩
    obtain ⟨u, a, a', rfl⟩ := exists_vec z
    exact ⟨u, a, by rwa [← across_vec.symm.trans e]⟩
  choose y x h using this
  exact ⟨(y, x), h⟩

end EKEX.Run
