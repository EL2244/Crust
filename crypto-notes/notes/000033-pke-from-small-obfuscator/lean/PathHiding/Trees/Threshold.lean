import PathHiding.Obfuscators.Descriptions
import PathHiding.Statements.Steps
import PathHiding.Trees.Renaming
import Shared.Cryptography.Efficient

/-!
# Obfuscation for all circuits, at an exponential loss (Proposition 8.6)

A state runs one description on the leaves below a threshold and another on the rest. As soon as all the leaves beneath it
are on one side, it discards the threshold and the other description. So moving the threshold by one leaf changes the tree
along one path. The threshold is kept in a shift register, from which each step removes a bit.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

namespace Threshold
variable {C Out : Type} [Zero C] {t d : ℕ}

/-- Two descriptions, what remains of the threshold, and the word read so far. -/
abbrev State (C : Type) (t : ℕ) : Type := C × C × Str t × Str t

/-- A state with a single description. -/
def plain (c : C) (p : Str t) : State C t := (c, 0, 0, p)

/-- When the threshold is zero, the second description is discarded. -/
def mixed (c c' : C) (θ p : Str t) : State C t := if θ = 0 then plain c p else (c, c', θ, p)

def program (run : C → Str t → Out) : TreeProgram (State C t) Out where
  next := fun (c, c', θ, p) b =>
    if b = front θ then mixed c c' (shiftIn θ 0) (shiftIn p b) else plain (if front θ = 1 then c' else c) (shiftIn p b)
  out := fun (c, _, _, p) => run c p

variable {run : C → Str t → Out} {c c' : C}

private theorem next_zero (p : Str t) (b : F2) : (program run).next (c, c', 0, p) b = plain c (shiftIn p b) := by
  have head : front (0 : Str t) = 0 := by simp [front]
  have tail : shiftIn (0 : Str t) 0 = 0 := funext fun i => by simp [shiftIn]
  simp [program, mixed, head, tail]

theorem next_plain (p : Str t) (b : F2) : (program run).next (plain c p) b = plain c (shiftIn p b) := next_zero p b

theorem value_plain (p z : Str t) : (program run).value (plain c p) z = run c z := by
  have walk (l : List F2) (p : Str t) : (program run).walk (plain c p) l = plain c (l.foldl shiftIn p) :=
    List.foldl_hom (plain c) next_plain
  rw [TreeProgram.value, walk, foldl_shiftIn]
  rfl

private theorem next_mixed (θ p : Str t) (b : F2) :
    (program run).next (mixed c c' θ p) b = (program run).next (c, c', θ, p) b := by
  unfold mixed
  split_ifs with h
  · rw [h, next_plain, next_zero]
  · rfl

/-- A state with `d` bits still to read. Its threshold is a leaf, or `none` for the position after the last leaf. -/
private def hybrid (c c' : C) (θ : Option (Str d)) (p : Str t) : State C t :=
  θ.elim (plain c' p) fun θ => mixed c c' (resize d t θ) p

/-- A threshold in the subtree `b`, as a threshold in the whole tree. -/
private def within (b : F2) (θ : Option (Str d)) : Option (Str (d + 1)) :=
  θ.elim (if b = 0 then some (Fin.cons 1 0) else none) fun θ => some (Fin.cons b θ)

private theorem next_cons (le : d + 1 ≤ t) (a b : F2) (θ : Str d) (p : Str t) :
    (program run).next (hybrid c c' (some (Fin.cons a θ : Str (d + 1))) p) b =
      if b = a then hybrid c c' (some θ) (shiftIn p b) else plain (if a = 1 then c' else c) (shiftIn p b) := by
  have head : front (resize (d + 1) t (Fin.cons a θ)) = a := by simp [front, resize_apply, show 0 < t by omega]
  have tail : shiftIn (resize (d + 1) t (Fin.cons a θ)) 0 = resize d t θ := funext fun i => by
    simp only [shiftIn, resize_apply]
    by_cases h : i.1 < d
    · rw [dite_eq_left (by omega), dite_eq_left (by simpa using h), dite_eq_left h]
      rfl
    · simp [h]
  simp only [hybrid, Option.elim_some, next_mixed]
  simp only [program, head, tail]

private theorem hybrid_zero (p : Str t) : hybrid c c' (some (0 : Str d)) p = plain c p := by simp [hybrid, mixed]

/-- The other subtree does not notice where the threshold is. -/
private theorem next_within (le : d + 1 ≤ t) (b : F2) (θ : Option (Str d)) (p : Str t) :
    (program run).next (hybrid c c' (within b θ) p) b = hybrid c c' θ (shiftIn p b) ∧
      (program run).next (hybrid c c' (within b θ) p) (b + 1) = plain (if b = 1 then c' else c) (shiftIn p (b + 1)) := by
  cases θ with
  | some θ => simp [within, next_cons le]
  | none =>
    rcases F2.eq_zero_or_one b with rfl | rfl
    · simp only [within, Option.elim_none, ite_true, next_cons le, hybrid_zero]
      simp [hybrid]
    · simp [within, hybrid, next_plain]

/-- The threshold crosses a tree of depth `d` in `2 ^ d` steps, each of which changes one path. -/
private theorem sweep {E : Type} [Bits E] {S : ℕ} {ε : ℝ} (same : run c = run c') (le : d ≤ t) (X : Option (Str d) → Law E)
    (step : ∀ θ θ' (z : Str d), (∀ p, (program run).AgreeOff z (hybrid c c' θ p) (hybrid c c' θ' p)) → X θ ≈[S, ε] X θ') :
    X (some 0) ≈[S, 2 ^ d * ε] X none := by
  induction d with
  | zero =>
    refine (step _ _ 0 fun p => ⟨?_, Subsingleton.elim _ _⟩).mono le_rfl (by simp)
    rw [hybrid_zero]
    simpa [TreeProgram.value, hybrid, program, plain] using congrFun same p
  | succ d ih =>
    have half (b : F2) := ih (by omega) (fun θ => X (within b θ)) fun θ θ' z agree =>
      step _ _ (Fin.cons b z) fun p => by
        simp only [TreeProgram.AgreeOff, TreeProgram.value_cons, TreeProgram.coPath_cons, next_within le]
        exact ⟨(agree _).1, by rw [(agree _).2]⟩
    have zero : (Fin.cons 0 0 : Str (d + 1)) = 0 := Matrix.cons_zero_zero
    simpa [within, zero, pow_succ, mul_two, add_mul] using (half 0).trans (half 1)

theorem plain_indist {E : Encoding (State C t) Out t} {S : ℕ} {ε : ℝ} (h : E.HidesPath (program run) S ε)
    (same : run c = run c') : law (E.enc (plain c 0)) ≈[S, 2 ^ t * ε] law (E.enc (plain c' 0)) := by
  have := sweep same le_rfl (fun θ => law (E.enc (hybrid c c' θ 0))) fun θ θ' z agree => h z _ _ (agree 0)
  rwa [hybrid_zero] at this

end Threshold

open Threshold in
/-- **Proposition 8.6.** -/
theorem obfuscation_from_path_hiding : ObfuscationFromPathHiding := by
  have ht : PTime enc fun p : ℕ × ℕ => p.1 := PTime.self.fst
  have hs : PTime enc fun p : ℕ × ℕ => p.2 := PTime.self.snd
  have computed : TreeProgram.Computed enc fun p : ℕ × ℕ => program (Description.run (l := p.1) (s := p.2)) := by
    unfold program mixed plain
    constructor <;> ptime
  obtain ⟨C, φ, hC, hφ, same⟩ := computed.exists_circuits (by ptime) hs (ψ := fun _ => Equiv.refl _) PTime.var (·.1)
  refine ⟨fun t s => C (t, s), fun t s c => φ (t, s) (plain c 0), hC.polyTime, efficient_iff.2 (hφ.ptime ?_),
    fun t s => ((hφ.isRenaming (t, s)).proj.comp (IsProj.id.prodMk (.const _))).hasCirc,
    fun t s c => funext fun z => ?_, fun t s E S ε hides c c' eq => ?_⟩
  · unfold plain
    ptime
  · exact (congrArg (TreeProgram.value · (φ (t, s) (plain c 0)) z) (same (t, s))).trans
      ((TreeProgram.value_rename _ z).trans (value_plain (run := Description.run) 0 z))
  · exact plain_indist (Encoding.HidesPath.pullback (same (t, s) ▸ hides)) eq

end PathHiding
