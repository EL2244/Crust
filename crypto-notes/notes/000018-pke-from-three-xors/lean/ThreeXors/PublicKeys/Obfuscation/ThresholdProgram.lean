import ThreeXors.PublicKeys.PathHiding.SimulationFromSiblings

/-! # Obfuscation, one leaf at a time

The tree program behind Proposition 14.11. It reads an input bit by bit, and runs the description c' on the inputs below
a threshold and the description c on the others. As soon as it knows which of them it will run, it forgets the other one
and the threshold.

If c and c' compute the same function, the states for two consecutive thresholds therefore agree off one path. So 2^t
steps lead from a path-hiding encoding of c to one of c', where t is the number of inputs (`indist_plain`). -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Pke.Path

variable {C Out : Type} {t d : ℕ}

/-- A state of the threshold program: the descriptions c and c', the bits of the threshold that are yet to be compared,
and the input read so far. -/
abbrev Threshold (C : Type) (t : ℕ) : Type := C × C × V t × V t

namespace Threshold
variable [Zero C]

/-- The state that runs `c` at every leaf, after the input bits `p` have been read. -/
def plain (c : C) (p : V t) : Threshold C t := (c, 0, 0, p)

/-- The state with the threshold `θ`. If `θ` is zero, no input is below it, and `c'` is forgotten. -/
def normal (c c' : C) (θ p : V t) : Threshold C t := if θ = 0 then plain c p else (c, c', θ, p)

/-- The threshold program, where `run` evaluates descriptions. While the input follows the threshold, both descriptions
are kept. The first bit at which they differ decides which one stays. -/
def program (run : C → V t → Out) : Program (Threshold C t) Out where
  next a b :=
    if b = first a.2.2.1 then normal a.1 a.2.1 (shiftIn a.2.2.1 0) (shiftIn a.2.2.2 b)
    else plain (if first a.2.2.1 = 1 then a.2.1 else a.1) (shiftIn a.2.2.2 b)
  out a := run a.1 a.2.2.2

variable {run : C → V t → Out} {c c' : C}

private theorem first_zero : first (0 : V t) = 0 := by simp [first]

private theorem shiftIn_zero : shiftIn (0 : V t) 0 = 0 := funext fun i => by simp [shiftIn]

/-- A state with one description only records the bit that it reads. -/
theorem next_plain (p : V t) (b : F2) : (program run).next (plain c p) b = plain c (shiftIn p b) := by
  simp [program, plain, normal, first_zero, shiftIn_zero]

/-- A state with one description computes the function of that description. -/
theorem value_plain (p z : V t) : (program run).value (plain c p) z = run c z := by
  have node (l : List F2) (p : V t) : (program run).node (plain c p) l = plain c (l.foldl shiftIn p) := by
    induction l generalizing p with
    | nil => rfl
    | cons b l ih => exact (congrArg ((program run).node · l) (next_plain p b)).trans (ih _)
  rw [Program.value, node, foldl_shiftIn]
  rfl

/-- Forgetting `c'` at the threshold zero has no effect on the children. -/
private theorem next_normal (θ p : V t) (b : F2) :
    (program run).next (normal c c' θ p) b = (program run).next (c, c', θ, p) b := by
  unfold normal
  split_ifs with h
  · subst h
    rw [next_plain]
    simp [program, normal, first_zero, shiftIn_zero]
  · rfl

/-- The hybrid state with `d` bits left to read. Its threshold is a word of `d` bits, or `none`, which stands for 2^d
and runs `c'` everywhere. -/
private def hybrid (c c' : C) (θ : Option (V d)) (p : V t) : Threshold C t :=
  θ.elim (plain c' p) fun θ => normal c c' (resize d t θ) p

/-- The threshold b·2^d + θ of a node whose child `b` has the threshold `θ`. -/
private def extend (b : F2) (θ : Option (V d)) : Option (V (d + 1)) :=
  θ.elim (if b = 0 then some (Fin.cons 1 0) else none) fun θ => some (Fin.cons b θ)

/-- The child that follows the leading bit `a` of the threshold keeps the rest of it, and the other child keeps one
description. -/
private theorem next_cons (le : d + 1 ≤ t) (a b : F2) (θ : V d) (p : V t) :
    (program run).next (hybrid c c' (some (Fin.cons a θ : V (d + 1))) p) b =
      if b = a then hybrid c c' (some θ) (shiftIn p b) else plain (if a = 1 then c' else c) (shiftIn p b) := by
  have head : first (resize (d + 1) t (Fin.cons a θ)) = a := by
    simp [first, resize_apply, show 0 < t by omega]
  have tail : shiftIn (resize (d + 1) t (Fin.cons a θ)) 0 = resize d t θ := funext fun i => by
    simp only [shiftIn, resize_apply]
    by_cases h : i.1 < d
    · rw [dite_eq_left (by omega), dite_eq_left (by simpa using h), dite_eq_left h]
      rfl
    · simp [h]
  simp only [hybrid, Option.elim_some, next_normal]
  simp only [program, head, tail]

/-- The threshold zero runs `c` everywhere. -/
private theorem hybrid_zero (p : V t) : hybrid c c' (some (0 : V d)) p = plain c p := by simp [hybrid, normal]

/-- Under the threshold b·2^d + θ, the child `b` has the threshold `θ`, and the state of its sibling does not depend on
`θ`. -/
private theorem next_extend (le : d + 1 ≤ t) (b : F2) (θ : Option (V d)) (p : V t) :
    (program run).next (hybrid c c' (extend b θ) p) b = hybrid c c' θ (shiftIn p b) ∧
      (program run).next (hybrid c c' (extend b θ) p) (b + 1) =
        plain (if b = 1 then c' else c) (shiftIn p (b + 1)) := by
  cases θ with
  | some θ => simp [extend, next_cons le]
  | none =>
    rcases F2.eq_zero_or_one b with rfl | rfl
    · simp only [extend, Option.elim_none, ite_true, next_cons le, hybrid_zero]
      simp [hybrid]
    · simp [extend, hybrid, next_plain]

/-- The thresholds from 0 to 2^d are traversed in 2^d steps, each between two states that agree off a path. By
induction, the left half of the tree is traversed first and then the right half. -/
private theorem indist_hybrid {E : Type} [Bits E] {S : ℕ} {ε : ℝ} (same : run c = run c') (le : d ≤ t)
    (X : Option (V d) → Law E)
    (step : ∀ θ θ' (z : V d), (∀ p, (program run).AgreeOff (hybrid c c' θ p) (hybrid c c' θ' p) z) →
      X θ ≈[S, ε] X θ') : X (some 0) ≈[S, 2 ^ d * ε] X none := by
  induction d with
  | zero =>
    -- At a leaf, the two descriptions give the same output.
    refine (step _ _ 0 fun p => ⟨?_, Subsingleton.elim _ _⟩).mono le_rfl (by simp)
    rw [hybrid_zero]
    exact congrFun same p
  | succ d ih =>
    -- A step within the half `b` is a step in the whole tree, because the other half does not change.
    have half (b : F2) := ih (by omega) (fun θ => X (extend b θ)) fun θ θ' z agree =>
      step _ _ (Fin.cons b z) fun p => by
        simp only [Program.AgreeOff, Program.value_cons, Program.leaving_cons, next_extend le]
        exact ⟨(agree _).1, by rw [(agree _).2]⟩
    -- The last threshold of the left half is the first one of the right half.
    have zero : (Fin.cons 0 0 : V (d + 1)) = 0 := funext (Fin.cases rfl fun _ => rfl)
    simpa [extend, zero, pow_succ, mul_two, add_mul] using (half 0).trans (half 1)

/-- **The security claim of Proposition 14.11.** Path-hiding encodings of two descriptions of the same function are
indistinguishable, with a loss 2^t. -/
theorem indist_plain {R E : Type} [Finite R] [Nonempty R] [Bits E] {B : Encoding (Threshold C t) Out R E t} {S : ℕ}
    {ε : ℝ} (h : B.Hiding (program run) S ε) (same : run c = run c') :
    law (B.enc (plain c 0)) ≈[S, 2 ^ t * ε] law (B.enc (plain c' 0)) := by
  have := indist_hybrid same le_rfl (fun θ => law (B.enc (hybrid c c' θ 0))) fun θ θ' z agree => h _ _ z (agree 0)
  rwa [hybrid_zero] at this

/-! ## Sizes -/

variable [Bits C]

/-- Making a state from a description takes no gates. -/
theorem isProj_plain : IsProj fun a : C × V t => plain a.1 a.2 := by
  unfold plain
  fun_prop

/-- One step of the threshold program has a circuit of linear size. -/
theorem hasCirc_next : HasCirc (program run).next (2 * (2 * t + 6 * len (Threshold C t))) := by
  -- Shifting a register and reading its first bit take no gates.
  have shift {α : Type} [Bits α] {v : α → V t} (hv : IsProj v) (b : F2) : IsProj fun a => shiftIn (v a) b :=
    IsProj.pi fun i => by
      unfold shiftIn
      split_ifs <;> fun_prop
  have head : IsProj fun a : Threshold C t => first a.2.2.1 := by
    unfold first
    split_ifs <;> fun_prop
  have word (b : F2) := shift (IsProj.id (α := Threshold C t)).snd.snd.snd b
  have rest := shift (IsProj.id (α := Threshold C t)).snd.snd.fst 0
  -- The three possible next states: with the first description, with the second, or with both.
  have one (b : F2) := (isProj_plain.comp (IsProj.id.fst.prodMk (word b))).hasCirc (s := 0)
  have two (b : F2) := (isProj_plain.comp (IsProj.id.snd.fst.prodMk (word b))).hasCirc (s := 0)
  have both (b : F2) : HasCirc (fun a : Threshold C t =>
      normal a.1 a.2.1 (shiftIn a.2.2.1 0) (shiftIn a.2.2.2 b)) (2 * t + 3 * len (Threshold C t)) :=
    ((((rest.hasCirc (s := 0)).eqTest ((IsProj.const 0).hasCirc (s := 0))).ite (one b)
      ((IsProj.id.fst.prodMk (IsProj.id.snd.fst.prodMk (rest.prodMk (word b)))).hasCirc (s := 0))).congr
        fun a => by simp [normal]).mono (by simp)
  -- For each child, the first bit of the threshold selects one of them.
  refine (HasCirc.pi_const (s := 2 * t + 6 * len (Threshold C t)) fun b => ?_).mono (by simp)
  rcases F2.eq_zero_or_one b with rfl | rfl
  · refine (((head.hasCirc (s := 0)).ite (two 0) (both 0)).congr fun a => ?_).mono (by omega)
    rcases F2.eq_zero_or_one (first a.2.2.1) with h | h <;> simp [program, h]
  · refine (((head.hasCirc (s := 0)).ite (both 1) (one 1)).congr fun a => ?_).mono (by omega)
    rcases F2.eq_zero_or_one (first a.2.2.1) with h | h <;> simp [program, h]

end Threshold

end Pke.Obf
