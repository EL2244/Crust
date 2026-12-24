import RigidMatrices.Checking.Constraints
import RigidMatrices.Checking.Expressions

/-!
# From an expression to a list of constraints

Each subexpression gets a variable. To avoid inventing names, a variable is at first named by the function that it
should hold. Subtraction, division and square roots are then pinned down by inequalities between sums and products.
-/

noncomputable section

namespace RigidMatrices

open Pairing

variable {F G : Environment → ℕ} {φ ψ : Environment → ((Environment → ℕ) → ℕ) → Prop}

/-- Finitely many true constraints between expressions force `φ` on every assignment `y` that satisfies them. -/
def Forced (φ : Environment → ((Environment → ℕ) → ℕ) → Prop) : Prop :=
  ∃ code : List (Constraint (Environment → ℕ)),
    (∀ k ∈ code, (∀ F ∈ [k.result, k.first, k.second], Expression F) ∧ ∀ s, k.Holds s fun F => F s) ∧
    ∀ s y, (∀ k ∈ code, k.Holds s y) → φ s y

namespace Forced

theorem mono (h : Forced φ) (follows : ∀ s y, φ s y → ψ s y) : Forced ψ :=
  h.imp fun _ h => ⟨h.1, fun s y holds => follows s y (h.2 s y holds)⟩

protected theorem and : Forced φ → Forced ψ → Forced fun s y => φ s y ∧ ψ s y := fun ⟨l, valid, h⟩ ⟨l', valid', h'⟩ =>
  ⟨l ++ l', List.forall_mem_append.2 ⟨valid, valid'⟩,
    fun s y holds => (List.forall_mem_append.1 holds).imp (h s y) (h' s y)⟩

theorem operation (op : WordOperation) (hF : Expression F) (hG : Expression G)
    (h : Expression fun s => op.eval s (F s) (G s)) :
    Forced fun s y => (y fun s => op.eval s (F s) (G s)) = op.eval s (y F) (y G) :=
  ⟨[⟨op, fun s => op.eval s (F s) (G s), F, G⟩], by simp [hF, hG, h, Constraint.Holds],
    fun _ _ holds => holds _ List.mem_cons_self⟩

theorem add (hF : Expression F) (hG : Expression G) : Forced fun _ y => (y fun s => F s + G s) = y F + y G :=
  operation .add hF hG (hF.add hG)

theorem mul (hF : Expression F) (hG : Expression G) : Forced fun _ y => (y fun s => F s * G s) = y F * y G :=
  operation .mul hF hG (hF.mul hG)

theorem le (hF : Expression F) (hG : Expression G) (le : ∀ s, F s ≤ G s) : Forced fun _ y => y F ≤ y G :=
  (add hF (hG.sub hF)).mono fun _ y eq => by
    rw [show (fun s => F s + (G s - F s)) = G from funext fun s => Nat.add_sub_cancel' (le s)] at eq
    omega

theorem const : ∀ n : ℕ, Forced fun _ y => (y fun _ => n) = n
  | 0 => operation .zero .index .index (.const 0)
  | n + 1 => (((const n).and (operation .one .index .index (.const 1))).and (add (.const n) (.const 1))).mono
    fun _ _ h => h.2.trans (congrArg₂ (· + ·) h.1.1 h.1.2)

end Forced

/-- The variable of an expression can be forced to hold its value. -/
theorem Expression.forced (h : Expression F) : Forced fun s y => y F = F s := by
  induction h with
  | const n => exact .const n
  | logOrder => exact .operation .logOrder .index .index .logOrder
  | order => exact .operation .order .index .index .order
  | index => exact .operation .index .index .index .index
  | input h ih => exact (ih.and (.operation .input h h h.input)).mono fun s _ h => h.2.trans (congrArg s.input h.1)
  | guess h ih => exact (ih.and (.operation .guess h h h.guess)).mono fun s _ h => h.2.trans (congrArg s.guess h.1)
  | add hF hG ih ih' => exact ((ih.and ih').and (.add hF hG)).mono fun _ _ h => by rw [h.2, h.1.1, h.1.2]
  | mul hF hG ih ih' => exact ((ih.and ih').and (.mul hF hG)).mono fun _ _ h => by rw [h.2, h.1.1, h.1.2]
  | @sub F G hF hG ih ih' =>
    -- `F ≤ G + Z`, with equality unless `Z = 0`.
    have hZ := hF.sub hG
    have tight := Forced.le (hZ.mul (hG.add hZ)) (hZ.mul hF) fun s => by
      rcases Nat.eq_zero_or_pos (F s - G s) with zero | _
      exacts [by simp [zero], Nat.mul_le_mul_left _ (by omega)]
    refine (ih.and <| ih'.and <| (Forced.add hG hZ).and <| (Forced.mul hZ (hG.add hZ)).and <| (Forced.mul hZ hF).and <|
      tight.and <| .le hF (hG.add hZ) fun _ => by omega).mono fun s y ⟨f, g, sum, p, q, upper, lower⟩ => ?_
    rw [p, q] at upper
    have := Nat.le_of_mul_le_mul_left upper
    beta_reduce
    omega
  | @div F G hF hG ih ih' =>
    -- `G Z ≤ F`, and `F < G Z + G` unless `G = 0`, in which case `Z ≤ G Z` gives `Z = 0`.
    have hZ := hF.div hG
    have hP := hG.mul hZ
    have next := Forced.le ((hG.mul hF).add hG) (hG.mul (hP.add hG)) fun s => by
      rcases Nat.eq_zero_or_pos (G s) with zero | positive
      exacts [by simp [zero], Nat.mul_le_mul_left (G s) (Nat.lt_mul_div_succ (F s) positive)]
    have zero := Forced.le hZ hP fun s => by
      rcases Nat.eq_zero_or_pos (G s) with zero | positive
      exacts [by simp [zero], Nat.le_mul_of_pos_left _ positive]
    refine (ih.and <| ih'.and <| (Forced.mul hG hZ).and <| (Forced.mul hG hF).and <| (Forced.add (hG.mul hF) hG).and <|
      (Forced.add hP hG).and <| (Forced.mul hG (hP.add hG)).and <| next.and <| zero.and <|
      .le hP hF fun _ => Nat.mul_div_le _ _).mono fun s y ⟨f, g, e₁, e₂, e₃, e₄, e₅, next, zero, lower⟩ => ?_
    simp only [e₁, e₂, e₃, e₄, e₅, f, g] at next zero lower
    rcases Nat.eq_zero_or_pos (G s) with vanishes | _
    · simpa [vanishes] using zero
    · have : F s < G s * (y fun s => F s / G s) + G s := Nat.lt_of_mul_lt_mul_left (a := G s) (by omega)
      exact (Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])).symm
  | @sqrt F hF ih =>
    -- `Z² ≤ F ≤ Z² + 2 Z`.
    have hZ := hF.sqrt
    have hP := hZ.mul hZ
    refine (ih.and <| (Forced.mul hZ hZ).and <| (Forced.add hP hZ).and <| (Forced.add (hP.add hZ) hZ).and <|
      (Forced.le hP hF fun _ => Nat.sqrt_le _).and <| .le hF ((hP.add hZ).add hZ) fun _ => Nat.sqrt_le_add _).mono
      fun s y ⟨f, square, _, _, lower, upper⟩ => ?_
    rw [square, f] at lower
    obtain ⟨rest, eq⟩ := Nat.exists_eq_add_of_le lower
    beta_reduce
    rw [eq, Nat.sqrt_add_eq _ (by omega)]

/-- An expression vanishes exactly if some constraints have a solution, and then they have one in short words. -/
theorem Expression.constraints (h : Expression F) : ∃ (code : List (Constraint ℕ)) (b : ℕ → ℕ → ℕ), Tame b ∧
    (∀ s y, (∀ k ∈ code, k.Holds s y) → F s = 0) ∧ ∀ s B, (∀ k, s.input k ≤ B) → (∀ k, s.guess k ≤ B) → s.index ≤ B →
      F s = 0 → ∃ y : ℕ → ℕ, (∀ a, y a ≤ b s.logOrder B) ∧ ∀ k ∈ code, k.Holds s y := by
  classical
  obtain ⟨code, valid, forces⟩ := h.forced
  let names := F :: code.flatMap fun k => [k.result, k.first, k.second]
  have expression : ∀ G ∈ names, Expression G :=
    List.forall_mem_cons.2 ⟨h, List.forall_mem_flatMap.2 fun k mem => (valid k mem).1⟩
  obtain ⟨S, hS, le⟩ : ∃ S, Expression S ∧ ∀ G ∈ names, ∀ s, G s ≤ S s := by
    generalize names = l at expression
    induction l with
    | nil => exact ⟨_, .index, by simp⟩
    | cons G l ih =>
      obtain ⟨S, hS, le⟩ := ih (List.forall_mem_cons.1 expression).2
      exact ⟨_, hS.add (expression G List.mem_cons_self), List.forall_mem_cons.2
        ⟨fun _ => Nat.le_add_left _ _, fun G mem s => (le G mem s).trans (Nat.le_add_right _ _)⟩⟩
  obtain ⟨b, hb, bound⟩ := hS.bounded
  refine ⟨⟨.zero, names.idxOf F, 0, 0⟩ :: code.map fun k => ⟨k.operation, names.idxOf k.result, names.idxOf k.first,
    names.idxOf k.second⟩, b, hb, fun s y holds => ?_, fun s B input guess index zero => ?_⟩
  · rw [List.forall_mem_cons, List.forall_mem_map] at holds
    exact (forces s (fun G => y (names.idxOf G)) holds.2).symm.trans holds.1
  · let y (a : ℕ) := if lt : a < names.length then names[a] s else 0
    have value {G} (mem : G ∈ names) : y (names.idxOf G) = G s := by simp [y, List.idxOf_lt_length_iff, mem]
    refine ⟨y, fun a => ?_,
      List.forall_mem_cons.2 ⟨(value List.mem_cons_self).trans zero, List.forall_mem_map.2 fun k mem => ?_⟩⟩
    · simp only [y]
      split_ifs
      exacts [(le _ (List.getElem_mem _) s).trans (bound s B input guess index), Nat.zero_le _]
    · have named (G) (h : G ∈ [k.result, k.first, k.second]) :=
        value (List.mem_cons_of_mem F (List.mem_flatMap.2 ⟨k, mem, h⟩))
      rw [Constraint.Holds, named _ (by simp), named _ (by simp), named _ (by simp)]
      exact (valid k mem).2 s

/-- **Normal form.** Every verifier is given by one list of constraints. -/
theorem Checks.normal_form {T : (Σ _ : ℕ, Table) → ℕ} {P : (Σ _ : ℕ, Table) → Prop} (h : Checks .polylog T P) :
    ∃ code c, ∀ ν input, Verifies code c ν input (T ⟨ν, ⟨input⟩⟩) (P ⟨ν, ⟨input⟩⟩) := by
  obtain ⟨F, b, c, hF, hb, complete, sound⟩ := h
  obtain ⟨code, b', hb', forces, solves⟩ := (hF.subst (input := fun s k => pair s.logOrder (s.input k))
    (guess := fun s => s.guess) (fun _ h => Expression.logOrder.pair h.input) (fun _ h => h.guess) .index).constraints
  -- Bounds on the words of the input, of the guess, and of the variables.
  obtain ⟨a, ha, fits⟩ := (Expression.logOrder.pair .index).bounded
  have words := ha.add .input
  have all := (hb.comp words).add .input
  obtain ⟨d, le⟩ := (all.add (hb'.comp all)).le_pow
  refine ⟨code, c + d, fun ν input => ⟨fun guess holds => sound _ guess fun x hx => ?_, fun B small p => ?_⟩⟩
  · exact (holds x (hx.trans_le (Slack.polylog.mul_pow_le _ ν (Nat.le_add_right c d)))).elim (forces _)
  · have le := (le ν B).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left d c)))
    obtain ⟨guess, short, zero⟩ := complete ⟨ν, ⟨input⟩⟩ (a ν B + B)
      (fun k => (fits ⟨ν, input, input, input k⟩ B small small (small k)).trans (Nat.le_add_right _ _)) p
    replace short (k : ℕ) : guess k ≤ b ν (a ν B + B) + B := (short k).trans (Nat.le_add_right _ _)
    refine ⟨guess, fun k => (short k).trans (le_trans (by omega) le), fun x hx => ?_⟩
    obtain ⟨y, bound, holds⟩ := solves ⟨ν, input, guess, x⟩ _ (fun k => (small k).trans (Nat.le_add_left _ _)) short
      (hx.trans (Nat.le_add_left _ _)) (zero x (by omega))
    exact ⟨y, fun i => (bound i).trans (le_trans (by dsimp only; omega) le), holds⟩

end RigidMatrices
