import Toolkit.Background.Matrices.LocalRings
import Toolkit.Background.Programs.Tactics
/-! Gaussian elimination over a local ring, as a program. -/
namespace Toolkit
noncomputable section
open Classical Law Matrix
open Fintype (card)
variable {B : Operations} {R k n : Type} [CommRing R] [Finite R] [Fintype k] [Fintype n] {q c : ℕ}

/-- Gaussian elimination on a square matrix: whether it is invertible, and its inverse (zero if it has none). -/
def invert [DecidableEq n] (M : Matrix n n R) : Bool × Matrix n n R := (decide (IsUnit M.det), M⁻¹)

/-- `pick` finds `n` rows that form an invertible matrix whenever there are such rows. -/
def FindsPivots [DecidableEq n] (pick : Matrix k n R → n → k) : Prop :=
  ∀ A, HasPivots A → IsUnit (A.submatrix (pick A) id).det

variable [DecidableEq n]

/-- Rows read at computed indices. -/
theorem rows_program {l m : Type} [Fintype l] [Fintype m] :
    Computes B (fun p : Matrix k l R × (m → k) => p.1.submatrix p.2 id)
    (card l * (card k + 1) + card m * (3 * card l + 1)) :=
  (Computes.gather (f := fun p : Matrix k l R × (m → k) => p.1) (g := fun p => p.2) Computes.id.fst Computes.id.snd).le
    (by cost)

theorem exists_unit (h : LocalWithResidue R q) {z w : k → R} (e : z ⬝ᵥ w = 1) : ∃ i, IsUnit (w i) := by
  obtain ⟨_, -⟩ := h
  obtain ⟨i, -, unit⟩ := IsLocalRing.exists_of_isUnit_sum (e ▸ isUnit_one : IsUnit (z ⬝ᵥ w))
  exact ⟨i, isUnit_of_mul_isUnit_right unit⟩

variable [Arith B R] (hc : Inverts B R c)
include hc

/-- A program finds a unit among the entries in `S`, if there is one. -/
theorem find_program [Nonempty k] (S : Finset k) : ∃ f : (k → R) → k, Computes B f (S.card * (c + 8) + 1) ∧
    ∀ w : k → R, (∃ i ∈ S, IsUnit (w i)) → IsUnit (w (f w)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary k, Computes.const.le (by simp), by simp⟩
  | insert a S ha ih =>
    obtain ⟨f, hf, ok⟩ := ih
    refine ⟨fun w => if w a * Ring.inverse (w a) = 1 then a else f w, ?_, fun w ⟨i, hi, u⟩ => ?_⟩
    · rw [Finset.card_insert_of_notMem ha]; prog [hc]; cost
    · dsimp only; split_ifs with h
      · exact isUnit_of_mul_isUnit_left (h ▸ isUnit_one)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        exacts [absurd (Ring.mul_inverse_cancel _ u) h, ok w ⟨i, hi, u⟩]

omit hc in
/-- Clear column `j`. The state is the pivots found so far and the product `V` of the column operations. -/
def gaussStep (f : (k → R) → k) (j : n) (x : Matrix k n R × (n → k) × Matrix n n R) : Law ((n → k) × Matrix n n R) := do
  let i ← pure (f (x.1 *ᵥ fun l => x.2.2 l j))
  let u ← pure (x.1 i ᵥ* x.2.2)
  let v ← pure (Ring.inverse (u j) • (u - (1 : Matrix n n R) j))
  pure (fun l => if l = j then i else x.2.1 l, of fun a b => x.2.2 a b - x.2.2 a j * v b)

/-- Elimination of the columns in `S`, by column operations. -/
theorem gauss_program (h : LocalWithResidue R q) [Nonempty k] (S : Finset n) : ∃ g : Matrix k n R → (n → k) × Matrix n n R,
    Computes B g (S.card * ((card k + 1) * (3 * card n + c + 10) + 5 * card n ^ 2 + 10 * card n) + (card n + card n ^ 2)) ∧
    ∀ A, HasPivots A → ∀ j l, (if j ∈ S then (A * (g A).2) ((g A).1 j) l else (g A).2 j l) = (1 : Matrix n n R) j l := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => (fun _ => Classical.arbitrary k, 1), Computes.const.le (by simp [sq]), by simp⟩
  | insert j S hj ih =>
    obtain ⟨g, hg, inv⟩ := ih
    obtain ⟨f, hf, unit⟩ := find_program (k := k) hc Finset.univ
    have row : Computes B (fun p : Matrix k n R × k => p.1 p.2) (card k * card n + 2) :=
      (Computes.lookupWide (Y := n → R) (f := fun p : Matrix k n R × k => p.1) Computes.id.fst Computes.id.snd).le (by cost)
    have step : Program B (gaussStep f j) ((card k + 1) * (3 * card n + c + 10) + 5 * card n ^ 2 + 10 * card n) := by
      unfold gaussStep
      apply Program.le
      · refine Program.bind (Program.call hf (Computes.id.fst.mulVec (Computes.array fun _ => Computes.id.snd.snd.entry))) <|
          Program.bind (Computes.vecMul (Program.call₂ row Computes.id.fst.fst Computes.id.snd) Computes.id.fst.snd.snd) <|
          Program.bind (Computes.smulVec (Program.call hc (Computes.get (i := j) Computes.id.snd))
            (Computes.id.snd.subVec Computes.const)) <|
          Computes.pair (Computes.array fun _ =>
            Computes.iteStatic Computes.id.fst.fst.snd Computes.id.fst.fst.fst.snd.fst.get) <|
          Computes.of (Computes.array fun _ => Computes.array fun _ =>
            Computes.id.fst.fst.fst.snd.snd.entry.sub (Computes.id.fst.fst.fst.snd.snd.entry.mul Computes.id.snd.get))
      · simp only [max_self]; cost
    have whole := Program.call step (Computes.id.pair hg)
    simp only [gaussStep, pure_bind] at whole
    refine ⟨_, whole.le (by rw [Finset.card_insert_of_notMem hj]; cost), fun A hA a b => ?_⟩
    replace inv := inv A hA
    dsimp only
    generalize (g A).1 = p, (g A).2 = V at inv ⊢
    have hu : IsUnit ((A * V) (f (A *ᵥ fun l => V l j)) j) := by
      obtain ⟨π, hπ⟩ := hA
      have e : (((A.submatrix π id)⁻¹ * (A.submatrix π id * V)) : Matrix n n R) j j = 1 := by
        rw [nonsing_inv_mul_cancel_left _ _ hπ]; simpa [hj] using inv j j
      obtain ⟨i, hi⟩ := exists_unit h (w := fun i => (A * V) (π i) j) e
      exact unit (A *ᵥ fun l => V l j) ⟨π i, Finset.mem_univ _, hi⟩
    generalize f (A *ᵥ fun l => V l j) = i at hu ⊢
    have mul : ∀ (v : n → R) x, (A * of fun a b => V a b - V a j * v b) x b = (A * V) x b - (A * V) x j * v b :=
      fun v x => by simp [Matrix.mul_apply, mul_sub, Finset.sum_mul, mul_assoc]
    rw [mul, show A i ᵥ* V = (A * V) i from rfl]
    by_cases e : a = j
    · subst e; simp [← mul_assoc, Ring.mul_inverse_cancel _ hu]
    · have h1 := inv a b
      have h2 := inv a j
      rw [one_apply_ne e] at h2
      by_cases s : a ∈ S <;> simp only [s, ite_true, ite_false] at h1 h2 <;> simp [e, s, h1, h2]

omit hc in
/-- The cost of elimination on a `k × n` matrix, a scalar inverse costing `c`. -/
def gaussCost (k n c : ℕ) : ℕ := (n + 1) * (k + n + 1) * (6 * n + c + 30)

theorem gauss_spec (h : LocalWithResidue R q) [Nonempty k] : ∃ g : Matrix k n R → (n → k) × Matrix n n R,
    Computes B g (card n * ((card k + 1) * (3 * card n + c + 10) + 5 * card n ^ 2 + 10 * card n) + (card n + card n ^ 2)) ∧
    ∀ A, HasPivots A → A.submatrix (g A).1 id * (g A).2 = 1 := by
  obtain ⟨g, hg, inv⟩ := gauss_program (k := k) (n := n) hc h Finset.univ
  exact ⟨g, hg, fun A hA => by ext j l; rw [← inv A hA, ite_eq_left (Finset.mem_univ j)]; rfl⟩

/-- Pivot rows are found by a program. -/
theorem pivots_program (h : LocalWithResidue R q) [Nonempty k] :
    ∃ pick : Matrix k n R → n → k, FindsPivots pick ∧ Computes B pick (gaussCost (card k) (card n) c) := by
  obtain ⟨g, hg, inv⟩ := gauss_spec (k := k) (n := n) hc h
  exact ⟨fun A => (g A).1, fun A hA => isUnit_det_of_right_inverse (inv A hA), hg.fst.le (by unfold gaussCost; cost)⟩

/-- A square matrix is tested and inverted by a program. -/
theorem invert_program (h : LocalWithResidue R q) [Nonempty n] :
    Computes B (invert : Matrix n n R → _) (gaussCost (card n) (card n) c) := by
  obtain ⟨g, hg, inv⟩ := gauss_spec (k := n) (n := n) hc h
  have finish : Computes B (fun s : (n → n) × Matrix n n R => s.2 * (1 : Matrix n n R).submatrix s.1 id) _ :=
    Computes.id.snd.mulMat (Program.call₂ rows_program Computes.const Computes.id.fst)
  have same : Computes B (fun P : Matrix n n R => decide (P = 1)) _ :=
    Computes.congr (Computes.forall_mem (P := fun (P : Matrix n n R) (i : n × n) => P i.1 i.2 = (1 : Matrix n n R) i.1 i.2)
      Finset.univ fun _ => Computes.eq Computes.id.entry Computes.const) fun P => decide_eq_decide.2
        (by simp [← Matrix.ext_iff])
  have check : Computes B (fun p : Matrix n n R × Matrix n n R => if p.2 * p.1 = 1 then (true, p.2) else (false, 0)) _ :=
    Computes.iteWide (Program.call same (Computes.id.snd.mulMat Computes.id.fst))
      (Computes.const.pair Computes.id.snd) Computes.const
  refine Computes.congr ((Program.call₂ check Computes.id (Program.call finish hg)).le (by unfold gaussCost; cost)) fun M =>
    ?_
  dsimp only [invert]
  split_ifs with e
  · simp [isUnit_det_of_left_inverse e, inv_eq_left_inv e]
  · have : ¬ IsUnit M.det := fun u => e (by
      rw [Matrix.mul_assoc, ← submatrix_eq_one_mul]; exact mul_eq_one_comm.1 (inv M ⟨id, u⟩))
    simp [this, nonsing_inv_apply_not_isUnit]

end
end Toolkit
