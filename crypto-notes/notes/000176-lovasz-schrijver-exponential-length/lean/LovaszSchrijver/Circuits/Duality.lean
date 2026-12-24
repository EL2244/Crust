import Shared.Probability.Duality.Farkas
import LovaszSchrijver.Definitions.Circuits
import LovaszSchrijver.Nodes

/-!
# Weak duality is a conical identity (Section 7.2)

Suppose that the row has a feasible point of a linear program, and that the column has an upper bound on the optimum. By
Farkas' lemma the column also has a dual solution that proves its bound. The usual proof of weak duality then writes the
difference of the two values as a combination of the slacks of the inputs, with nonnegative coefficients. So the
comparison of the two values is a conical node. All numbers in this file are finite.
-/

noncomputable section

namespace LSLowerBound
open Finset Matrix
variable {V X Y : Type}

/-- The functions of the row that, in the column `y`, are nonnegative combinations of the products `α x * p.slack x y`,
for `(α, p)` in the list. -/
def cone (products : List ((X → ℝ) × Node X Y)) (y : Y) : PointedCone ℝ (X → ℝ) :=
  PointedCone.hull ℝ ((fun j x => j.1 x * j.2.slack x y) '' {j | j ∈ products})

section
variable {products : List ((X → ℝ) × Node X Y)} {y : Y} {α : X → ℝ}

theorem mul_slack_mem_cone {p : Node X Y} (h : (α, p) ∈ products) : (fun x => α x * p.slack x y) ∈ cone products y :=
  PointedCone.subset_hull ⟨_, h, rfl⟩

theorem mem_cone (h : (α, Node.one) ∈ products) : α ∈ cone products y := by
  simpa [Node.slack, Node.one] using mul_slack_mem_cone (y := y) h

theorem dotProduct_mem_cone {n : ℕ} {c : Fin n → ℝ} {f : X → Fin n → ℝ} (hc : 0 ≤ c) (h : ∀ i, (f · i) ∈ cone products y) :
    (fun x => c ⬝ᵥ f x) ∈ cone products y := by
  simpa [sum_fn, dotProduct] using sum_mem (t := univ) fun i _ => PointedCone.smul_mem _ (hc i) (h i)

end

/-- A node is conical if, in each column, its slack is a nonnegative combination of the same few products. -/
theorem Node.Infers.of_combines {violates : V → X → Y → Prop} {m : ℕ} {premises : List (Node X Y)} {g : Node X Y}
    (products : List ((X → ℝ) × Node X Y)) (short : products.length ≤ m)
    (uses : ∀ j ∈ products, j.2 ∈ Node.one :: premises ∧ ∀ x y, g.Fails x y → 0 ≤ j.1 x)
    (combines : ∀ y, ∃ f ∈ cone products y, ∀ x, g.Fails x y → g.slack x y = f x) :
    Node.Infers violates m premises g := by
  classical
  choose f hf slack using combines
  simp only [cone, ← List.coe_toFinset, Submodule.mem_span_image_finset_iff_exists_fun'] at hf
  choose β hβ using hf
  refine .conical (products.toFinset.toList.map fun j =>
    ⟨fun x => |j.1 x|, (β · j), fun _ => abs_nonneg _, fun y => (β y j).2, j.2, .one, .one⟩) ?_ ?_ fun x y fails => ?_
  · simpa using (List.toFinset_card_le products).trans short
  · exact List.forall_mem_map.2 fun j hj => ⟨(uses j (by simpa using hj)).1, List.mem_cons_self⟩
  · rw [slack y x fails, ← hβ, Finset.sum_apply, List.map_map, sum_map_toList]
    refine sum_congr rfl fun j hj => ?_
    simp only [Function.comp, Summand.value, abs_of_nonneg ((uses j (by simpa using hj)).2 x y fails), Node.slack, Node.one,
      Pi.smul_apply, ← Nonneg.coe_smul, smul_eq_mul]
    ring

namespace Program
variable {k : ℕ} (P : Program k)

/-- The point `p` is feasible when the inputs are `w`. -/
def Feasible (w : Fin k → ℝ) (p : Fin P.unknowns → ℝ) : Prop := 0 ≤ p ∧ P.A *ᵥ p ≤ P.b + P.B *ᵥ w

def objective (w : Fin k → ℝ) (p : Fin P.unknowns → ℝ) : ℝ := (P.c + P.C *ᵥ w) ⬝ᵥ p

variable (input : Fin k → Node X Y) (p : X → Fin P.unknowns → ℝ) (lo hi : ℝ)

/-- The products in the proof of weak duality, when the row `x` has the feasible point `p x`. The degenerate cases also
use that the inputs of the row are at least `lo` and that its objective is at most `hi`. -/
def products : List ((X → ℝ) × Node X Y) :=
  [(fun _ => 1, .one), (fun x => hi - P.objective (fun l => (input l).a x) (p x), .one)] ++
    (List.ofFn fun j => (fun x => p x j, .one)) ++
    (List.ofFn fun i => (fun x => (P.b + P.B *ᵥ (fun l => (input l).a x) - P.A *ᵥ p x) i, .one)) ++
    (List.ofFn fun l => (fun x => (input l).a x - lo, .one)) ++
    (List.ofFn fun l => (fun _ => 1, input l)) ++
    List.ofFn fun l => (fun x => (p x ᵥ* P.C) l, input l)

/-- **Weak duality.** Suppose that the optimum in the column `y` is at most `d`, or that one of its inputs is below `lo`.
Then `d` minus the objective of the row is a nonnegative combination of the products. -/
theorem weak_duality (y : Y) (d : ℝ)
    (bound : (∀ p', P.Feasible (fun l => (input l).b y) p' → P.objective (fun l => (input l).b y) p' ≤ d) ∨
      ∃ l, (input l).b y < lo) :
    (fun x => d - P.objective (fun l => (input l).a x) (p x)) ∈ cone (P.products input p lo hi) y := by
  generalize hL : P.products input p lo hi = L
  have mem : ∀ j ∈ P.products input p lo hi, j ∈ L := fun _ h => hL ▸ h
  simp only [products, List.forall_mem_append, List.forall_mem_cons, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff] at mem
  obtain ⟨⟨⟨⟨⟨⟨one, room, -⟩, point⟩, constraint⟩, above⟩, slack⟩, weighted⟩ := mem
  set w : Fin k → ℝ := fun l => (input l).b y
  have congr {f g : X → ℝ} (hf : f ∈ cone L y) (h : ∀ x, f x = g x) : g ∈ cone L y := funext h ▸ hf
  have const {c : ℝ} (hc : 0 ≤ c) : (fun _ => c) ∈ cone L y :=
    congr ((cone L y).smul_mem hc (mem_cone one)) fun _ => mul_one c
  replace slack (l) : (fun x => w l - (input l).a x) ∈ cone L y := congr (mul_slack_mem_cone (slack l)) fun _ => one_mul _
  -- A dual solution `q` for the objective `c` bounds the value of `c` at the point of the row.
  have dual {q c} (hq : 0 ≤ q) (hc : c ≤ q ᵥ* P.A) : (fun x => q ⬝ᵥ (P.b + P.B *ᵥ w) - c ⬝ᵥ p x) ∈ cone L y := by
    have h₁ : (fun x => (q ᵥ* P.A - c) ⬝ᵥ p x) ∈ cone L y :=
      dotProduct_mem_cone (sub_nonneg.2 hc) fun j => mem_cone (point j)
    have h₂ : (fun x => q ⬝ᵥ (P.b + P.B *ᵥ (fun l => (input l).a x) - P.A *ᵥ p x)) ∈ cone L y :=
      dotProduct_mem_cone hq fun i => mem_cone (constraint i)
    have h₃ : (fun x => (q ᵥ* P.B) ⬝ᵥ (w - fun l => (input l).a x)) ∈ cone L y :=
      dotProduct_mem_cone (fun l => dotProduct_nonneg_of_nonneg hq (P.B_nonneg · l)) slack
    refine congr (add_mem (add_mem h₁ h₂) h₃) fun x => ?_
    simp only [Pi.add_apply, sub_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_mulVec]
    ring
  -- If a negative constant is a combination, then so is every constant, and the claim is trivial.
  have degenerate {c : ℝ} (hc : c < 0) (h : (fun _ => c) ∈ cone L y) :
      (fun x => d - P.objective (fun l => (input l).a x) (p x)) ∈ cone L y := by
    refine congr (add_mem (add_mem (mem_cone room) (const (sub_nonneg.2 (le_abs_self (hi - d)))))
      ((cone L y).smul_mem (div_nonneg (abs_nonneg (hi - d)) (neg_nonneg.2 hc.le)) h)) fun x => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ hc.ne]
    ring
  rcases bound with bound | ⟨l, low⟩
  · rcases farkas_le_nonneg P.A (P.b + P.B *ᵥ w) with feasible | ⟨q, hq, hA, negative⟩
    · obtain ⟨q, hq, hc, hd⟩ := farkas_implied_nonneg P.A _ (P.c + P.C *ᵥ w) d feasible fun p' h h' => bound p' ⟨h, h'⟩
      have h : (fun x => (p x ᵥ* P.C) ⬝ᵥ (w - fun l => (input l).a x)) ∈ cone L y :=
        congr (sum_mem (t := univ) fun l _ => mul_slack_mem_cone (weighted l)) fun x => Finset.sum_apply ..
      refine congr (add_mem (add_mem (dual hq hc) (const (sub_nonneg.2 hd))) h) fun x => ?_
      simp only [Pi.add_apply, objective, dotProduct_comm _ (p x), dotProduct_sub, dotProduct_add, dotProduct_mulVec]
      ring
    · exact degenerate negative (by simpa using dual hq hA)
  · exact degenerate (sub_neg.2 low) (congr (add_mem (slack l) (mem_cone (above l))) fun x => sub_add_sub_cancel ..)

/-- A node that compares the objective of a feasible point of the row with a bound on the optimum of the column is
conical. The bound is not needed in a column with an input below those of all the rows. -/
theorem conical [Finite X] {violates : V → X → Y → Prop} {m : ℕ} {premises : List (Node X Y)} {g : Node X Y}
    (size : 3 * (1 + k + P.constraints + P.unknowns) ≤ m) (inputs : ∀ l, input l ∈ premises)
    (row : ∀ x y, g.Fails x y → P.Feasible (fun l => (input l).a x) (p x) ∧ (∀ l, lo ≤ (input l).a x) ∧
      g.a x = P.objective (fun l => (input l).a x) (p x))
    (column : ∀ x y, g.Fails x y →
      (∀ p', P.Feasible (fun l => (input l).b y) p' → P.objective (fun l => (input l).b y) p' ≤ g.b y) ∨
        ∃ l, (input l).b y < lo) :
    Node.Infers violates m premises g := by
  obtain ⟨hi, le_hi⟩ := Finite.exists_le g.a
  refine .of_combines (P.products input p lo hi) (by simp [products]; omega) ?_ fun y => ?_
  · simp only [products, List.forall_mem_append, List.forall_mem_cons, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff]
    have one : Node.one ∈ Node.one :: premises := List.mem_cons_self
    exact ⟨⟨⟨⟨⟨⟨⟨one, fun _ _ _ => zero_le_one⟩, ⟨one, fun x y h => sub_nonneg.2 ((row x y h).2.2 ▸ le_hi x)⟩, by simp⟩,
      fun j => ⟨one, fun x y h => (row x y h).1.1 j⟩⟩,
      fun i => ⟨one, fun x y h => sub_nonneg.2 ((row x y h).1.2 i)⟩⟩,
      fun l => ⟨one, fun x y h => sub_nonneg.2 ((row x y h).2.1 l)⟩⟩,
      fun l => ⟨.tail _ (inputs l), fun _ _ _ => zero_le_one⟩⟩,
      fun l => ⟨.tail _ (inputs l), fun x y h => dotProduct_nonneg_of_nonneg (row x y h).1.1 (P.C_nonneg · l)⟩⟩
  · by_cases h : ∃ x, g.Fails x y
    · exact ⟨_, P.weak_duality input p lo hi y (g.b y) (column _ y h.choose_spec), fun x h => congrArg _ (row x y h).2.2⟩
    · exact ⟨0, zero_mem _, fun x fails => (h ⟨x, fails⟩).elim⟩

end Program
end LSLowerBound
