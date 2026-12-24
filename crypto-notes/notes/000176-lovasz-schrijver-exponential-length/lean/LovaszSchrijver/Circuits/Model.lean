import LovaszSchrijver.Circuits.ToNodes

/-!
# The circuits compute what they should

The lower bound does not use this file, which tests the definitions. On finite inputs a gate outputs the optimum of its
program. Circuits separate only monotone functions, and they separate every one of them, with a single gate.
-/

noncomputable section

namespace LSLowerBound
open Finset Matrix
variable {ι : Type} {k s : ℕ}

/-- On finite inputs, a gate that maximizes outputs the optimum of the program (7.1). -/
theorem Program.maximum_finite (P : Program k) (w : Fin k → ℝ) : P.maximum (fun l => w l) =
    sSup {v : EReal | ∃ p, 0 ≤ p ∧ P.A *ᵥ p ≤ P.b + P.B *ᵥ w ∧ v = ((P.c + P.C *ᵥ w) ⬝ᵥ p : ℝ)} := by
  refine le_antisymm (sSup_le ?_) (sSup_le_sSup fun _ ⟨p, h⟩ => ⟨w, p, fun _ => le_rfl, h⟩)
  rintro _ ⟨w', p, below, nonneg, feasible, rfl⟩
  have le : w' ≤ w := fun l => EReal.coe_le_coe_iff.1 (below l)
  exact (EReal.coe_le_coe_iff.2 (P.objective_mono nonneg le)).trans
    (le_sSup ⟨p, nonneg, (P.feasible_mono ⟨nonneg, feasible⟩ le).2, rfl⟩)

/-- On finite inputs, a gate that minimizes outputs the optimum of the program (7.2). -/
theorem Program.minimum_finite (P : Program k) (w : Fin k → ℝ) : P.minimum (fun l => w l) =
    sInf {v : EReal | ∃ q, 0 ≤ q ∧ P.c + P.C *ᵥ w ≤ P.Aᵀ *ᵥ q ∧ v = ((P.b + P.B *ᵥ w) ⬝ᵥ q : ℝ)} := by
  refine le_antisymm (sInf_le_sInf fun _ ⟨q, h⟩ => ⟨w, q, fun _ => le_rfl, h⟩) (le_sInf ?_)
  rintro _ ⟨w', q, above, nonneg, feasible, rfl⟩
  have le : w ≤ w' := fun l => EReal.coe_le_coe_iff.1 (above l)
  exact le_trans (sInf_le ⟨q, nonneg, (add_mulVec_mono P.c P.C_nonneg le).trans feasible, rfl⟩)
    (EReal.coe_le_coe_iff.2 (dotProduct_le_dotProduct_of_nonneg_right (add_mulVec_mono P.b P.B_nonneg le) nonneg))

/-- The program "maximize `w₀ p` subject to `0 ≤ p ≤ w₁`", whose inputs enter both the objective and the right-hand side. -/
def Program.product : Program 2 :=
  ⟨1, 1, 1, 0, 0, !![0, 1], !![1, 0], fun i j => by fin_cases i; fin_cases j <;> simp,
    fun i j => by fin_cases i; fin_cases j <;> simp⟩

/-- This gate multiplies nonnegative numbers, and it is infeasible if the second is negative. -/
theorem Program.maximum_product (a b : ℝ) (ha : 0 ≤ a) :
    product.maximum (fun l => (![a, b] l : ℝ)) = if 0 ≤ b then ((a * b : ℝ) : EReal) else ⊥ := by
  have feasible (p : Fin 1 → ℝ) : product.A *ᵥ p ≤ product.b + product.B *ᵥ ![a, b] ↔ p 0 ≤ b := by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ p ≤ 0 + !![0, 1] *ᵥ ![a, b] ↔ _
    simp [Pi.le_def, vecHead, vecTail]
  have objective (p : Fin 1 → ℝ) : (product.c + product.C *ᵥ ![a, b]) ⬝ᵥ p = a * p 0 := by
    change ((0 : Fin 1 → ℝ) + !![1, 0] *ᵥ ![a, b]) ⬝ᵥ p = _
    simp [dotProduct, vecHead, vecTail]
  rw [maximum_finite]
  split_ifs with hb
  · refine le_antisymm (sSup_le ?_) (le_sSup ⟨fun _ => b, fun _ => hb, (feasible _).2 le_rfl, congrArg _ (objective fun _ => b).symm⟩)
    rintro _ ⟨p, -, le, rfl⟩
    exact EReal.coe_le_coe_iff.2 ((objective p).trans_le (mul_le_mul_of_nonneg_left ((feasible p).1 le) ha))
  · refine sSup_eq_bot.2 ?_
    rintro _ ⟨p, nonneg, le, rfl⟩
    exact (hb ((nonneg (0 : Fin 1)).trans ((feasible p).1 le))).elim

/-- Every nondecreasing function of two real numbers extends to infinite values, and so is a monotone real gate. -/
theorem exists_real_gate {f : ℝ × ℝ → ℝ} (monotone : Monotone f) :
    ∃ F : EReal × EReal → EReal, Monotone F ∧ ∀ a b : ℝ, F (a, b) = f (a, b) :=
  ⟨fun u => ⨆ (r : ℝ × ℝ) (_ : (↑r.1, ↑r.2) ≤ u), f r, fun _ _ le => biSup_mono fun _ h => h.trans le,
    fun a b => le_antisymm (iSup₂_le fun r h => EReal.coe_le_coe (monotone (by simpa [Prod.le_def] using h)))
      (le_iSup₂_of_le (a, b) le_rfl le_rfl)⟩

/-- A circuit whose output is `f` separates `f`. -/
theorem Circuit.separates_of_computes {C : Circuit ι (s + 1)} {f : (ι → Bool) → Bool}
    (h : ∀ x, C.eval x (Fin.last s) = if f x then 1 else 0) : C.Separates f :=
  fun x y accepted rejected => by simp [h, accepted, rejected]

theorem Gate.eval_mono (gate : Gate ι s) {x y : ι → Bool} {u v : Fin s → EReal} (inputs : x ≤ y) (earlier : u ≤ v) :
    gate.eval x u ≤ gate.eval y v := by
  cases gate with
  | input i =>
    have : x i = true → y i = true := inputs i
    simp only [Gate.eval]
    split_ifs with hx hy
    exacts [le_rfl, (hy (this hx)).elim, zero_le_one, le_rfl]
  | const _ => exact le_rfl
  | real f monotone left right => exact monotone ⟨earlier left, earlier right⟩
  | maximize P wires => exact sSup_le_sSup fun _ ⟨w, p, below, h⟩ => ⟨w, p, fun l => (below l).trans (earlier _), h⟩
  | minimize P wires => exact sInf_le_sInf fun _ ⟨w, q, above, h⟩ => ⟨w, q, fun l => (earlier _).trans (above l), h⟩

theorem Circuit.eval_mono (C : Circuit ι s) {x y : ι → Bool} (inputs : x ≤ y) : C.eval x ≤ C.eval y := by
  induction C with
  | nil => exact le_rfl
  | snoc C gate ih =>
    refine Fin.lastCases ?_ fun i => ?_
    · simpa [Circuit.eval] using gate.eval_mono inputs ih
    · simpa [Circuit.eval] using ih i

/-- Only a monotone function has a circuit. -/
theorem Circuit.Separates.monotone {C : Circuit ι (s + 1)} {f : (ι → Bool) → Bool} (h : C.Separates f) : Monotone f :=
  fun x y le accepted => by_contra fun rejected => (h x y accepted (by simpa using rejected)).not_ge (C.eval_mono le _)

/-- The circuit that reads the given inputs. -/
def Circuit.reading : ∀ {k}, (Fin k → ι) → Circuit ι k
  | 0, _ => .nil
  | k + 1, name => (reading fun l => name l.castSucc).snoc (.input (name (Fin.last k)))

theorem Circuit.eval_reading (name : Fin k → ι) (x : ι → Bool) (l : Fin k) :
    (reading name).eval x l = if x (name l) then 1 else 0 := by
  induction k with
  | zero => exact l.elim0
  | succ k ih => induction l using Fin.lastCases <;> simp [reading, Circuit.eval, Gate.eval, ih]

/-- Every monotone function has a circuit. Its one gate packs as many accepted points as it can below the input. -/
theorem exists_circuit_of_monotone [Fintype ι] {f : (ι → Bool) → Bool} (monotone : Monotone f) :
    ∃ (s : ℕ) (C : Circuit ι (s + 1)), C.Separates f := by
  classical
  let name := (Fintype.equivFin ι).symm
  let point := (Fintype.equivFin {x // f x = true}).symm
  let A : Matrix _ _ ℝ := .of fun l j => if (point j).1 (name l) then 1 else 0
  let P : Program (Fintype.card ι) :=
    ⟨_, _, A, 0, 1, 1, 0, fun _ _ => by rw [Matrix.one_apply]; positivity, fun _ _ => le_rfl⟩
  refine ⟨_, (Circuit.reading name).snoc (.maximize P id), fun x y accepted rejected => ?_⟩
  simp only [Circuit.eval, Fin.snoc_last, Gate.eval, Function.comp_id]
  refine lt_of_le_of_lt (sSup_le ?_) (zero_lt_one.trans_le (le_sSup ?_))
  · rintro _ ⟨w, p, below, nonneg, feasible, rfl⟩
    refine EReal.coe_nonpos.2 (sum_nonpos (s := univ) fun j _ => ?_)
    obtain ⟨i, hi, hy⟩ : ∃ i, (point j).1 i = true ∧ ¬y i = true := by
      by_contra! le
      simpa [rejected] using monotone (show (point j).1 ≤ y from le) (point j).2
    have used : A (name.symm i) j * p j ≤ (A *ᵥ p) (name.symm i) :=
      single_le_sum (f := fun j => A (name.symm i) j * p j)
        (fun j _ => mul_nonneg (by simp only [A, of_apply]; positivity) (nonneg j)) (mem_univ j)
    have empty : w (name.symm i) ≤ 0 := by simpa [Circuit.eval_reading, hy] using below (name.symm i)
    have : p j ≤ w (name.symm i) := by simpa [P, A, hi] using used.trans (feasible _)
    simpa [P] using this.trans empty
  · refine ⟨fun l => if x (name l) then 1 else 0, fun j => if j = point.symm ⟨x, accepted⟩ then 1 else 0,
      fun l => by simp [Circuit.eval_reading, apply_ite Real.toEReal], fun j => by dsimp; positivity, fun l => ?_, ?_⟩
    · simp only [P, one_mulVec, zero_add]
      simp [A, mulVec, dotProduct]
    · simp [P, dotProduct]

/-- The functions that have circuits are exactly the monotone ones. -/
theorem exists_circuit_iff_monotone [Fintype ι] {f : (ι → Bool) → Bool} :
    (∃ (s : ℕ) (C : Circuit ι (s + 1)), C.Separates f) ↔ Monotone f :=
  ⟨fun ⟨_, _, h⟩ => h.monotone, exists_circuit_of_monotone⟩

/-- The hard function is monotone. -/
theorem monotone_unsolvable {V E : Type} [Fintype E] (G : Multigraph V E) (t : ℕ) : Monotone (unsolvable G t) := by
  intro x x' le
  change _ = true → _ = true
  simp only [unsolvable, decide_eq_true_eq]
  exact mt fun ⟨y, solves⟩ => ⟨y, fun q hq => solves q (le q hq)⟩

/-- So it does have circuits. -/
theorem exists_circuit_unsolvable {V E : Type} [Finite V] [Fintype E] (G : Multigraph V E) (t : ℕ) :
    ∃ (s : ℕ) (C : Circuit (VertexEquation G t) (s + 1)), C.Separates (unsolvable G t) := by
  have : Finite (VertexEquation G t) := .of_surjective
    (fun q : Σ u, (G.cut {u} → Address t) × ZMod 2 => ⟨q.1, q.2.1, q.2.2⟩) fun q => ⟨⟨q.1, q.2, q.3⟩, rfl⟩
  have := Fintype.ofFinite (VertexEquation G t)
  exact exists_circuit_of_monotone (monotone_unsolvable G t)

end LSLowerBound
