import OptimalRounds.LowMC.Cells
import OptimalRounds.LowMC.Gates

/-!
# A part of the block

The proof splits the block in two. Each part consists of some of the S-boxes and some of the bits of the identity part.
This file computes how likely the outputs of a part are to pass a test `W`, when its inputs are independent and uniform
in a space of functions.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Equiv Finset

/-- The bit positions of a layer with `g` S-boxes and an identity part of `rest` bits. -/
abbrev Position (g rest : ℕ) := Fin g × Fin 3 ⊕ Fin rest

/-- Some of the S-boxes and some of the bits of the identity part. -/
structure Part (g rest : ℕ) where
  boxes : Finset (Fin g)
  plain : Finset (Fin rest)

variable {g rest : ℕ} (π : Perm (Word 3))

/-! ## The cells of the layer -/

/-- A cell is an S-box or a single bit of the identity part. -/
def cellOf : Position g rest → Fin g ⊕ Fin rest := Sum.map Prod.fst id

theorem cellwise_boxLayer (π : Fin g → Perm (Word 3)) : Cellwise (boxLayer (rest := rest) π) cellOf
  | .inl (k, j) => fun x x' same => by simp only [boxLayer_inl, fun i => same (.inl (k, i)) rfl]
  | .inr i => fun _ _ same => same _ rfl

variable {Ω : Type} [Finite Ω] {C : Space Ω} {W : Functional Ω}

theorem pr_box (k : Fin g) : ((unif (Position g rest → C)).pr fun a =>
    ∀ i, cellOf i = .inl k → W (output (boxLayer fun _ => π) (fun j => a j) i) = 0) =
      (unif (Fin 3 → C)).pr (PassesBox W π) := by
  have inputs := Law.pi_map_comp (fun _ : Position g rest => unif C) (e := fun j : Fin 3 => .inl (k, j))
    fun _ _ same => by simpa using same
  rw [unif_fun, unif_fun, Law.iid, Law.iid, ← inputs, Law.pr_map]
  refine Law.pr_congr _ fun a => ⟨fun all j => all (.inl (k, j)) rfl, ?_⟩
  rintro passes (⟨_, j⟩ | _) ⟨⟩
  exact passes j

theorem pr_plain (k : Fin rest) (h : ¬Annihilates W C) : ((unif (Position g rest → C)).pr fun a =>
    ∀ i, cellOf i = .inr k → W (output (boxLayer fun _ => π) (fun j => a j) i) = 0) = 1 / 2 := by
  rw [← pr_apply_eq h 0, ← Law.pr_pi_apply (fun _ : Position g rest => unif C) (.inr k), unif_fun]
  refine Law.pr_congr _ fun a => ⟨fun all => all (.inr k) rfl, ?_⟩
  rintro passes (_ | _) ⟨⟩
  exact passes

theorem pr_cell (h : ¬Annihilates W C) (k : Fin g ⊕ Fin rest) : ((unif (Position g rest → C)).pr fun a =>
    ∀ i, cellOf i = k → W (output (boxLayer fun _ => π) (fun j => a j) i) = 0) =
      k.elim (fun _ => 1 / 8) fun _ => 1 / 2 :=
  match k with
  | .inl k => (pr_box π k).trans (pr_passesBox_of_linear π h)
  | .inr k => pr_plain π k h

namespace Part

variable (y : Part g rest)

/-! ## The bits and the S-boxes of a part -/

/-- The bit positions of the part. -/
def bits : Finset (Position g rest) := (y.boxes ×ˢ univ).disjSum y.plain

@[simp] theorem inl_mem_bits {i : Fin g × Fin 3} : .inl i ∈ y.bits ↔ i.1 ∈ y.boxes := by simp [bits]

@[simp] theorem inr_mem_bits {i : Fin rest} : .inr i ∈ y.bits ↔ i ∈ y.plain := by simp [bits]

theorem cellOf_mem {i : Position g rest} : cellOf i ∈ y.boxes.disjSum y.plain ↔ i ∈ y.bits := by
  cases i <;> simp [cellOf]

theorem card_bits : #y.bits = 3 * #y.boxes + #y.plain := by simp [bits, mul_comm]

/-- The rest of the block. -/
@[simps] def other : Part g rest := ⟨y.boxesᶜ, y.plainᶜ⟩

theorem bits_other : y.other.bits = y.bitsᶜ := by ext (i | i) <;> simp

/-- The paper's `S_y`: the S-boxes of the part, in both copies. -/
def layer : Perm (Word 3) →* Pair (Position g rest) :=
  (boxLayer.prod boxLayer).comp <| .mk' (fun π k => if k ∈ y.boxes then π else 1) fun _ _ =>
    funext fun k => by by_cases hk : k ∈ y.boxes <;> simp [hk]

theorem layer_eq :
    y.layer π = (boxLayer fun k => if k ∈ y.boxes then π else 1, boxLayer fun k => if k ∈ y.boxes then π else 1) := rfl

theorem copy_layer (ς : ZMod 2) (v : Position g rest → ZMod 2) (i : Position g rest) :
    copy (y.layer π) ς v i = if i ∈ y.bits then boxLayer (fun _ => π) v i else v i := by
  rcases i with ⟨k, j⟩ | i
  · by_cases hk : k ∈ y.boxes <;> simp [layer_eq, hk]
  · simp [layer_eq]

theorem actsOn_layer : ActsOn y.bits (y.layer π) where
  outside ς v i hi := by rw [copy_layer, ite_eq_right hi]
  inside ς i hi v v' agree := by
    simp only [copy_layer, ite_eq_left hi]
    exact cellwise_boxLayer _ i fun j (same : _ = _) => agree j (y.cellOf_mem.1 (same ▸ y.cellOf_mem.2 hi))

/-- `S = S_x S_y`. -/
theorem other_layer_mul_layer : y.other.layer π * y.layer π = (boxLayer fun _ => π, boxLayer fun _ => π) := by
  have split : ((fun k => if k ∈ y.other.boxes then π else 1) * fun k => if k ∈ y.boxes then π else 1) = fun _ => π :=
    funext fun k => by by_cases hk : k ∈ y.boxes <;> simp [hk]
  rw [layer_eq, layer_eq, Prod.mk_mul_mk, ← map_mul, split]

/-! ## The three probabilities -/

theorem prod_cells :
    ∏ k ∈ y.boxes.disjSum y.plain, k.elim (fun _ => (1 / 8 : ℝ)) (fun _ => 1 / 2) = (1 / 2) ^ #y.bits := by
  simp only [prod_disjSum, Sum.elim_inl, Sum.elim_inr, prod_const, card_bits, pow_add, pow_mul]
  norm_num

/-- If `W` sees some input, then each output bit passes with probability one half. -/
theorem pr_outputs_of_linear (h : ¬Annihilates W C) : ((unif (Position g rest → C)).pr fun a =>
    ∀ i ∈ y.bits, W (output (boxLayer fun _ => π) (fun j => a j) i) = 0) ≤ (1 / 2) ^ #y.bits := by
  simpa only [cellOf_mem, prod_cells] using
    (cellwise_boxLayer _).pr_outputs_le (fun k => (pr_cell π h k).le) (y.boxes.disjSum y.plain)

/-- If `W` sees only a product of inputs, then each S-box passes with probability at most `β`. -/
theorem pr_outputs_of_quadratic (linear : Annihilates W C) (quadratic : ¬Annihilates W (square C)) :
    ((unif (Position g rest → C)).pr fun a =>
      ∀ i ∈ y.bits, W (output (boxLayer fun _ => π) (fun j => a j) i) = 0) ≤ passRate π ^ #y.boxes := by
  have cells := (cellwise_boxLayer fun _ => π).pr_outputs_le (C := C) (W := W)
    (q := Sum.elim (fun _ => passRate π) fun _ => 1)
    (Sum.rec (fun k => (pr_box π k).trans_le (pr_passesBox_of_quadratic π linear quadratic)) fun _ => Law.pr_le_one _ _)
    (y.boxes.disjSum y.plain)
  simpa only [cellOf_mem, prod_disjSum, Sum.elim_inl, Sum.elim_inr, prod_const, one_pow, mul_one] using cells

/-- If `W` sees a product of inputs, then it almost certainly sees a product of outputs. -/
theorem pr_products (quadratic : ¬Annihilates W (square C)) :
    ((unif (Position g rest → C)).pr fun a => ∀ i i', i ∈ y.bits → i' ∈ y.bits →
      W (output (boxLayer fun _ => π) (fun j => a j) i * output (boxLayer fun _ => π) (fun j => a j) i') = 0) ≤
      (1 + 7 / 3 * #y.bits) * (1 / 2) ^ #y.bits := by
  have cells := (cellwise_boxLayer fun _ => π).pr_products_le (by rintro (_ | _) <;> simp)
    (fun _ h => pr_cell π h) quadratic (y.boxes.disjSum y.plain)
  simp only [cellOf_mem, prod_cells] at cells
  refine cells.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_const, card_bits]
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) #y.plain]

end Part

end OptimalRounds.LowMC
