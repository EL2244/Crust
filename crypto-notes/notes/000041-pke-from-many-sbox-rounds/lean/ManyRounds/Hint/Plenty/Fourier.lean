import Foundations.Prob.Moments
import ManyRounds.Hint.Plaintexts

/-! # Equidistribution from small Fourier coefficients

A set of states is equidistributed if a few halves from each ordinary column take all values about equally often. By
Fourier inversion this is so if the characters that involve only such halves have a small total bias. -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

variable {D u k : ℕ} {K : BinaryField u} {α : Type}

/-- The half s of the cell β. It comes from the column `β s` of the previous round. -/
abbrev Half (D : ℕ) : Type := Cell D × Fin 2

/-- The items whose state agrees with z on the halves Y. -/
def agreeing (X : Finset α) (x : α → State D K) (Y : Finset (Half D)) (z : State D K) : Finset α :=
  X.filter fun a => ∀ y ∈ Y, x a y.1 y.2 = z y.1 y.2

theorem mem_agreeing {X : Finset α} {x : α → State D K} {Y : Finset (Half D)} {z : State D K} {a : α} :
    a ∈ agreeing X x Y z ↔ a ∈ X ∧ ∀ y ∈ Y, x a y.1 y.2 = z y.1 y.2 := mem_filter

/-- Y has no half from a special column, and at most k from any half-column. -/
structure Light (k : ℕ) (Y : Finset (Half D)) : Prop where
  free : ∀ y ∈ Y, ¬Special (y.1 y.2)
  few : ∀ c s, #(univ.filter fun ν => (Cell.fedBy s c ν, s) ∈ Y) ≤ k

theorem Light.mono {Y Y' : Finset (Half D)} {k' : ℕ} (h : Light k Y) (sub : Y' ⊆ Y) (le : k ≤ k') : Light k' Y' :=
  ⟨fun y hy => h.free y (sub hy), fun c s =>
    le_trans (card_le_card fun _ hν => mem_filter.2 ⟨mem_univ _, sub (mem_filter.1 hν).2⟩) ((h.few c s).trans le)⟩

/-- On a light set of halves, every value has its fair share of X, up to a factor 2. -/
def Equidistributed (k : ℕ) (X : Finset α) (x : α → State D K) : Prop := ∀ Y, Light k Y → ∀ z,
  #X ≤ 2 * (#(agreeing X x Y z) * (2 ^ u) ^ #Y) ∧ #(agreeing X x Y z) * (2 ^ u) ^ #Y ≤ 2 * #X

/-! ## Characters -/

/-- A nontrivial additive character of the field. -/
def ψ : AddChar K ℝ where
  toFun v := F2.sign (bit K.exists_bit_one.choose v)
  map_zero_eq_one' := by rw [bit_zero, F2.sign_zero]
  map_add_eq_mul' v w := by rw [LinearBits.bit_add, F2.sign_add]

theorem ψ_one : ψ (1 : K) = -1 := by rw [ψ, AddChar.coe_mk, K.exists_bit_one.choose_spec, F2.sign_one]

theorem isPrimitive_ψ : (ψ : AddChar K ℝ).IsPrimitive := .of_ne_one (AddChar.ne_one_iff.2 ⟨1, by norm_num [ψ_one]⟩)

theorem abs_ψ (v : K) : |ψ v| = 1 := F2.abs_sign _

theorem ψ_sum {ι : Type} (s : Finset ι) (f : ι → K) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) :=
  map_prod (ψ : AddChar K ℝ).toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

/-- A character sum vanishes if some translation of its range adds 1 to the argument. -/
theorem sum_ψ_eq_zero {G : Type} [AddCommGroup G] (X : Finset G) (f : G → K) (d : G) (closed : ∀ a, a ∈ X ↔ a + d ∈ X)
    (flips : ∀ a, f (a + d) = f a + 1) : ∑ a ∈ X, ψ (f a) = 0 := by
  have : ∑ a ∈ X, -ψ (f a) = ∑ a ∈ X, ψ (f a) := sum_equiv (Equiv.addRight d) closed fun a _ => by
    show _ = ψ (f (a + d))
    rw [flips, AddChar.map_add_eq_mul, ψ_one, mul_neg, mul_one]
  rw [sum_neg_distrib] at this
  linarith

def character (ξ : Half D → K) (x : State D K) : ℝ := ψ (∑ y, ξ y * x y.1 y.2)

def active (ξ : Half D → K) : Finset (Half D) := univ.filter fun y => ξ y ≠ 0

theorem mem_active {ξ : Half D → K} {y : Half D} : y ∈ active ξ ↔ ξ y ≠ 0 := by
  simp only [active, mem_filter, mem_univ, true_and]

def bias (X : Finset α) (x : α → State D K) (ξ : Half D → K) : ℝ := ∑ a ∈ X, character ξ (x a)

/-! ## Fourier inversion -/

theorem orthogonality (Y : Finset (Half D)) (x z : State D K) :
    ∑ ξ : Half D → K with active ξ ⊆ Y, character ξ z * character ξ x =
      (if ∀ y ∈ Y, x y.1 y.2 = z y.1 y.2 then 1 else 0) * (2 ^ u) ^ #Y := by
  have field (v w : K) : ∑ t, ψ (t * (v + w)) = (if w = v then 1 else 0) * 2 ^ u := by
    simp [AddChar.sum_mulShift _ isPrimitive_ψ, CharTwo.add_eq_zero, eq_comm (a := v), K.card]
  calc _ = ∑ ξ : Half D → K, ∏ y, (if ξ y ≠ 0 → y ∈ Y then 1 else 0) * ψ (ξ y * (z y.1 y.2 + x y.1 y.2)) := by
        rw [sum_filter]
        refine sum_congr rfl fun ξ _ => ?_
        rw [prod_mul_distrib, prod_boole, ← ψ_sum, character, character, ← AddChar.map_add_eq_mul, ← sum_add_distrib,
          ite_mul, one_mul, zero_mul]
        simp only [mul_add, subset_iff, mem_active, mem_univ, forall_const]
    _ = ∏ y, ∑ t : K, (if t ≠ 0 → y ∈ Y then 1 else 0) * ψ (t * (z y.1 y.2 + x y.1 y.2)) :=
        (Fintype.prod_sum fun (y : Half D) (t : K) =>
          (if t ≠ 0 → y ∈ Y then 1 else 0) * ψ (t * (z y.1 y.2 + x y.1 y.2))).symm
    _ = ∏ y, if y ∈ Y then (if x y.1 y.2 = z y.1 y.2 then 1 else 0) * 2 ^ u else 1 := by
        refine prod_congr rfl fun y _ => ?_
        by_cases h : y ∈ Y
        · simp only [h, implies_true, ite_true, one_mul, field]
        · simp [h]
    _ = _ := by
        rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_boole, prod_const]
        congr!

/-- A value deviates from its fair share by at most the total bias of the nontrivial characters of Y. -/
theorem deviation_le (X : Finset α) (x : α → State D K) (Y : Finset (Half D)) (z : State D K) :
    |(#(agreeing X x Y z) * (2 ^ u) ^ #Y - #X : ℝ)| ≤ ∑ ξ : Half D → K with ξ ≠ 0 ∧ active ξ ⊆ Y, |bias X x ξ| := by
  have inversion : (#(agreeing X x Y z) * (2 ^ u) ^ #Y : ℝ) =
      ∑ ξ : Half D → K with active ξ ⊆ Y, character ξ z * bias X x ξ := by
    simp only [bias, mul_sum]
    rw [sum_comm, agreeing, natCast_card_filter, sum_mul]
    exact sum_congr rfl fun a _ => (orthogonality Y (x a) z).symm
  have split : (univ.filter fun ξ : Half D → K => active ξ ⊆ Y) = insert 0 (univ.filter fun ξ => ξ ≠ 0 ∧ active ξ ⊆ Y) := by
    ext ξ
    by_cases h : ξ = 0 <;> simp [h, subset_iff, mem_active]
  have trivial : character 0 z * bias X x 0 = #X := by simp [bias, character]
  rw [inversion, split, sum_insert (by simp), trivial, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ξ _ => ?_)
  rw [abs_mul, character, abs_ψ, one_mul]

theorem equidistributed_of_small_bias {X : Finset α} {x : α → State D K}
    (small : ∑ ξ : Half D → K with ξ ≠ 0 ∧ Light k (active ξ), |bias X x ξ| ≤ #X / 2) : Equidistributed k X x := by
  intro Y light z
  have := abs_le.1 ((deviation_le X x Y z).trans (le_trans (sum_le_sum_of_subset_of_nonneg
    (fun ξ h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.imp_right (light.mono · le_rfl)⟩)
    fun _ _ _ => abs_nonneg _) small))
  have nonneg := Nat.cast_nonneg (α := ℝ) #X
  constructor <;> refine Nat.cast_le (α := ℝ).1 ?_ <;> push_cast <;> linarith [this.1, this.2]

/-- A set of states in which the halves Y can be changed freely is exactly uniform on them. -/
theorem card_agreeing_of_free {X : Finset (State D K)} {Y : Finset (Half D)}
    (free : ∀ x x' : State D K, (∀ y ∉ Y, x y.1 y.2 = x' y.1 y.2) → x ∈ X → x' ∈ X) (z : State D K) :
    #(agreeing X (fun x => x) Y z) * (2 ^ u) ^ #Y = #X := by
  have := (deviation_le X (fun x => x) Y z).trans_eq <| sum_eq_zero fun ξ h => by
    obtain ⟨nonzero, sub⟩ := (mem_filter.1 h).2
    obtain ⟨y, hy⟩ : ∃ y, ξ y ≠ 0 := ne_iff.1 nonzero
    let d : State D K := fun β s => if (β, s) = y then (ξ y)⁻¹ else 0
    have shifted (x : State D K) (y' : Half D) : (x + d) y'.1 y'.2 = x y'.1 y'.2 + if y' = y then (ξ y)⁻¹ else 0 := rfl
    have same (x : State D K) (y') (outside : y' ∉ Y) : (x + d) y'.1 y'.2 = x y'.1 y'.2 := by
      rw [shifted, ite_eq_right fun e : y' = y => outside (e ▸ sub (mem_active.2 hy)), add_zero]
    refine abs_eq_zero.2 (sum_ψ_eq_zero X _ d (fun x => ⟨free _ _ fun y h => (same x y h).symm, free _ _ (same x)⟩)
      fun x => ?_)
    simp only [shifted, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_inv_cancel₀ hy]
  exact_mod_cast sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

end ManyRounds.Plenty
