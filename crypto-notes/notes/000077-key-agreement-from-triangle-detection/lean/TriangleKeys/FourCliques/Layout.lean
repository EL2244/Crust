import TriangleKeys.Layouts.Cliques

/-!
# The layout for cliques of four vertices (Section 10)

One table holds the triangles among the classes 1, 2 and 3, and three matrices hold their edges to the fourth class, which
has the number 0 here. The fourth class is a single block.

Every class has `n` vertices. As in the proof of Theorem 10.1, the other dimensions are powers of `D = n ^ (1 / 1.06)`:
each of the first three classes has `D ^ 0.41` blocks of `D ^ 0.65` vertices.
-/

noncomputable section
namespace TriangleKeys.Four
open Finset Function Complexity

abbrev pattern : Pattern := ⟨4, 3, fun f => if f = 0 then {1, 2, 3} else {f, 0}, by decide⟩

theorem isComplete : pattern.IsComplete := by unfold Pattern.IsComplete; decide

/-- The number of bits of a variable that takes `D ^ a` values. -/
def bits (n : ℕ) (a : ℚ) : ℕ := bitsFor (a / 1.06) n

/-- The position in class 2 is split as `(y, z)`, and the index is `(x₁, y)`. -/
def layout (n : ℕ) : Layout pattern where
  blockBits p := if p = 0 then 0 else bits n 0.41
  positionBits p := if p = 0 then bits n 1.06 else bits n 0.57 + bits n 0.08
  indexBits := (bits n 0.57 + bits n 0.08) + bits n 0.57
  selected := Fin.append (fun j => ⟨1, j⟩) fun j => ⟨2, j.castAdd (bits n 0.08)⟩
  selected_injective i j := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp +contextual [Fin.castAdd_inj]
  selected_mem j := by induction j using Fin.addCases <;> simp

abbrev Block (n : ℕ) (p : Fin 4) : Type := (layout n).Block p
abbrev Position (n : ℕ) (p : Fin 4) : Type := (layout n).Position p
abbrev Vertex (n : ℕ) (p : Fin 4) : Type := (layout n).Vertex p
abbrev Blocks (n : ℕ) : Type := ∀ p, (layout n).Block p
abbrev Y (n : ℕ) : Type := Str (bits n 0.57)
abbrev Z (n : ℕ) : Type := Str (bits n 0.08)

/-! ## Dimensions -/

private theorem width (a : ℚ) {b : ℝ} (h : 0 ≤ a ∧ (a / 1.06 : ℚ) = b := by norm_num) : Width (bits · a) b :=
  h.2 ▸ width_bitsFor (div_nonneg h.1 (by norm_num))

instance : Width (bits · 0.57) (0.57 / 1.06) := width _
instance : Width (bits · 0.08) (0.08 / 1.06) := width _

private theorem width_block : ∀ p, Width (fun n => (layout n).blockBits p) (if p = 0 then 0 else 0.41 / 1.06)
  | 0 => .const 0
  | 1 | 2 | 3 => (width 0.41 : Width _ (0.41 / 1.06))

private theorem width_position : ∀ p, Width (fun n => (layout n).positionBits p) (if p = 0 then 1 else 0.65 / 1.06)
  | 0 => (width 1.06 : Width _ 1)
  | 1 | 2 | 3 => (Width.add (ℓ := (bits · 0.57)) (ℓ' := (bits · 0.08))).mono (b := 0.65 / 1.06) (by norm_num)

/-- `Q = O(D ^ 1.23)` and `B = O(D ^ 1.95)`, so that `QB = O(n ^ 3)`. -/
instance dimensions : Dimensions layout (1.23 / 1.06) (1.95 / 1.06) := by
  have y := (inferInstance : Width (bits · 0.57) (0.57 / 1.06)).polyTime
  have z := (inferInstance : Width (bits · 0.08) (0.08 / 1.06)).polyTime
  refine .of_widths width_block width_position ?_ ?_ fun f => ?_
  · dsimp only [layout]
    exact PTime.polyTime (by polytime)
  · simp only [Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false]
    norm_num
  · fin_cases f <;> simp <;> norm_num

scoped instance : NeZero (2 : Fin 4) := ⟨by decide⟩
scoped instance : NeZero (3 : Fin 4) := ⟨by decide⟩

instance (p : Fin 4) [NeZero p] : Width (fun n => (layout n).blockBits p) (0.41 / 1.06) :=
  (width_block p).mono (ite_eq_right (NeZero.ne p)).le

instance (p : Fin 4) [NeZero p] : Width (fun n => (layout n).positionBits p) (0.65 / 1.06) :=
  (width_position p).mono (ite_eq_right (NeZero.ne p)).le

instance : Width (fun n => (layout n).positionBits 0) 1 := width_position 0

instance : Width (fun n => (layout n).indexBits) (1.22 / 1.06) :=
  (Width.add (ℓ := fun n => (layout n).positionBits 1) (ℓ' := (bits · 0.57))).mono (by norm_num)

private theorem rpow_le (n : ℕ) (a : ℚ) {b : ℝ} (h : (a / 1.06 : ℚ) = b := by norm_num) : (n : ℝ) ^ b ≤ 2 ^ bits n a :=
  h ▸ rpow_le_two_pow_bitsFor ..

theorem many_indices (n : ℕ) : (n : ℝ) ^ (0.57 / 1.06 : ℝ) ≤ 2 ^ (layout n).indexBits :=
  (rpow_le n 0.57).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))

/-- Every class has room for the vertices of the graph. -/
theorem room (n : ℕ) : ∀ p, n ≤ Nat.card (Vertex n p)
  | 0 => le_card_vertices (blockBits := 0) (b := 0) (by simp) (rpow_le n 1.06)
  | 1 | 2 | 3 => le_card_vertices (positionBits := bits n 0.57 + bits n 0.08) (b := 0.41 / 1.06) (rpow_le n 0.41) <| by
    rw [show (1 - 0.41 / 1.06 : ℝ) = 0.57 / 1.06 + 0.08 / 1.06 by norm_num, Real.rpow_add' n.cast_nonneg (by norm_num),
      pow_add]
    exact mul_le_mul (rpow_le n 0.57) (rpow_le n 0.08) (by positivity) (by positivity)

/-! ## The positions that have a given index -/

variable {n : ℕ}

/-- The two parts `(x₁, y)` of an index. -/
def split (i : Str (layout n).indexBits) : Position n 1 × Y n :=
  (fun j => i (j.castAdd (bits n 0.57)), fun j => i (j.natAdd ((layout n).positionBits 1)))

/-- The position `x₂ = (y, z)`. -/
def join (y : Y n) (z : Z n) : Position n 2 := Fin.append y z

/-- The positions `x₁`, `x₂ = (y, z)` and `x₃`, where `i = (x₁, y)`. The position in the fourth class is left at 0. -/
def triple (i : Position n 1 × Y n) (z : Z n) (x₃ : Position n 3) : ∀ p, Position n p
  | 0 => 0
  | 1 => i.1
  | 2 => join i.2 z
  | 3 => x₃

/-- The sum in a value or in a cross term runs over `z`, `x₃` and `v₄`. -/
theorem sum_index {R : Type} [AddCommMonoid R] (F : (∀ p, Position n p) → R) (i : Str (layout n).indexBits) :
    ∑ x with (layout n).index x = i, F x = ∑ z, ∑ x₃, ∑ v₄, F (update (triple (split i) z x₃) 0 v₄) := by
  have index (x : ∀ p, Position n p) : (layout n).index x = i ↔ (x 1, fun j => x 2 (j.castAdd (bits n 0.08))) = split i := by
    simp only [split, Prod.mk.injEq, funext_iff]
    refine Fin.forall_fin_add _ |>.trans (and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_))
    · exact (congrArg (fun t : Σ p, Fin _ => x t.1 t.2) (Fin.append_left ..)).congr_left
    · exact (congrArg (fun t : Σ p, Fin _ => x t.1 t.2) (Fin.append_right ..)).congr_left
  simp only [← Fintype.sum_prod_type']
  symm
  refine sum_bij' (fun w _ => update (triple (split i) w.1 w.2.1) 0 w.2.2)
    (fun x _ => (fun j => x 2 (j.natAdd (bits n 0.57)), x 3, x 0)) (fun w _ => ?_) (by simp) (fun w _ => ?_)
    (fun x mem => ?_) fun _ _ => rfl
  · exact mem_filter.2 ⟨mem_univ _, (index _).2 (Prod.ext rfl (funext (Fin.append_left (split i).2 w.1)))⟩
  · exact Prod.ext (funext (Fin.append_right (split i).2 w.1)) rfl
  · rw [← (index x).1 (mem_filter.1 mem).2]
    exact funext fun | 0 | 1 | 3 => rfl | 2 => Fin.append_castAdd_natAdd (f := x 2)

variable {X : ℕ → Type} [∀ n, Written (X n)] {b : ℝ} {z : ∀ n, X n → Z n}

@[locality] theorem local_split {i : ∀ n, X n → Str (layout n).indexBits} (h : Local b i) :
    Local b fun n x => split (i n x) :=
  h.of_write fun n x => by
    rw [split, write_pair, write_str, write_str, write_str, ← List.ofFn_fin_append]
    exact congrArg List.ofFn (Fin.append_castAdd_natAdd (f := i n x))

@[locality] theorem local_join {y : ∀ n, X n → Y n} (hy : Local b y) (hz : Local b z) :
    Local b fun n x => join (y n x) (z n x) :=
  hy.append hz

@[locality] theorem local_triple {i : ∀ n, X n → Position n 1 × Y n} {x₃ : ∀ n, X n → Position n 3} (hi : Local b i)
    (hz : Local b z) (h₃ : Local b x₃) : Local b fun n x => triple (i n x) (z n x) (x₃ n x) :=
  .tuple fun
    | 0 => Local.zero (Y := (Position · 0))
    | 1 => hi.fst
    | 2 => local_join hi.snd hz
    | 3 => h₃

end TriangleKeys.Four
