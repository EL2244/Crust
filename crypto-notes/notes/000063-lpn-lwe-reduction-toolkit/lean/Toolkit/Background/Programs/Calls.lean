import Toolkit.Background.Programs.Tactics
/-! Oracle programs can be run one after another, and a call can be answered by a program or by another oracle program. -/
namespace Toolkit
open Law
variable {B : Operations} {X Y S U V : Type} [Layout X] [Layout Y] [Layout S] [Layout U] [Layout V] {k l c d T : ℕ}

namespace Calls
variable {W W' : (X → Law Y) → S → Law U}

theorem congr (h : Calls B W k c) (same : ∀ D x, W' D x = W D x) : Calls B W' k c :=
  (funext fun D => funext (same D) : W' = W) ▸ h

theorem le (h : Calls B W k c) (hk : k ≤ l) (hc : c ≤ d) : Calls B W l d := by
  induction h generalizing l d with
  | done f => exact .done (f.le hc)
  | @call _ _ _ _ _ _ k c c' ask _ ih =>
    obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ e, d = c + e := ⟨d - c, by omega⟩
    exact .call ask (ih (by omega) (by omega))

theorem of_program {f : S → Law U} (h : Program B f c) : Calls B (fun _ : X → Law Y => f) 0 c := .done h

/-- Run a program first. -/
theorem after (h : Calls B W k c) {f : V → Law S} (hf : Program B f d) : Calls B (fun D x => f x >>= W D) k (d + c) := by
  induction h with
  | done g => exact .done (hf.comp g)
  | call ask rest _ =>
    exact ((Calls.call (hf.comp ask) rest).le le_rfl (by omega)).congr fun D x => by simp only [bind_assoc]

/-- Run an oracle program on a computed argument. -/
theorem on (h : Calls B W k c) {f : V → S} (hf : Computes B f d) : Calls B (fun D x => W D (f x)) k (d + c) :=
  (h.after hf).congr fun D x => by simp only [pure_bind]

/-- Call the solver on the input. -/
theorem solver : Calls B (fun D : X → Law Y => D) 1 0 :=
  (Calls.call (Computes.id.pair Computes.id) (of_program Computes.id.snd)).congr fun D x => by simp

/-- Call the solver on the result of a program. -/
theorem pre {f : S → Law X} (hf : Program B f c) : Calls B (fun (D : X → Law Y) x => f x >>= D) 1 c := solver.after hf

/-- Call the solver on a computed argument. -/
theorem ask {f : S → X} (hf : Computes B f c) : Calls B (fun (D : X → Law Y) x => D (f x)) 1 c := solver.on hf

/-- One oracle program after another. -/
theorem seq {next : (X → Law Y) → U → Law V} (h : Calls B W k c) (h' : Calls B next l d) :
    Calls B (fun D x => W D x >>= next D) (k + l) (c + d) := by
  induction h with
  | done f => exact (h'.after f).le (by omega) le_rfl
  | call ask _ ih => exact ((Calls.call ask ih).le (by omega) (by omega)).congr fun D x => by simp only [bind_assoc]

/-- A stored value is kept across the calls, at no cost. -/
theorem keeping (h : Calls B W k c) : Calls B (fun D (x : V × S) => W D x.2 >>= fun y => pure (x.1, y)) k c := by
  induction h with
  | done f => exact .done ((Program.call f Computes.id.snd).bind (Computes.id.fst.fst.pair Computes.id.snd) |>.le (by omega))
  | @call S S' _ _ question _ _ c _ ask _ ih =>
    have ask' : Program B (fun x : V × S => question x.2 >>= fun y => pure ((x.1, y.1), y.2)) (0 + c + 0) :=
      (Program.call ask Computes.id.snd).bind ((Computes.id.fst.fst.pair Computes.id.snd.fst).pair Computes.id.snd.snd)
    have regroup : Computes B (fun x : (V × S') × Y => (x.1.1, x.1.2, x.2)) 0 :=
      Computes.id.fst.fst.pair (Computes.id.fst.snd.pair Computes.id.snd)
    exact ((Calls.call ask' (ih.on regroup)).le le_rfl (by omega)).congr fun D x => by simp only [bind_assoc, pure_bind]

/-- `let y ← W D x; next D x y`. -/
theorem bind {next : (X → Law Y) → S → U → Law V} (h : Calls B W k c)
    (h' : Calls B (fun D (p : S × U) => next D p.1 p.2) l d) : Calls B (fun D x => W D x >>= next D x) (k + l) (c + d) :=
  (((h.keeping.on (Computes.id.pair Computes.id)).seq h').le le_rfl (by omega)).congr fun D x => by
    simp only [bind_assoc, pure_bind]

/-- If the solver is a program, then so is the whole. -/
theorem program (h : Calls B W k c) {D : X → Law Y} (hD : Program B D T) : Program B (W D) (k * T + c) := by
  induction h with
  | done f => exact f.le (by omega)
  | call ask _ ih =>
    refine ((ask.comp ((Program.fst.pair (Program.call hD Computes.id.snd)).comp ih)).le (le_of_eq (by ring))).congr fun x =>
      ?_
    simp only [bind_assoc, pure_bind]

/-- The calls of one oracle program are answered by another. -/
theorem comp {X₀ Y₀ : Type} [Layout X₀] [Layout Y₀] {inner : (X₀ → Law Y₀) → X → Law Y} (h : Calls B W k c)
    (h' : Calls B inner l d) : Calls B (fun D => W (inner D)) (k * l) (k * d + c) := by
  induction h with
  | done f => exact .done (f.le (by omega))
  | call ask _ ih =>
    refine (((h'.keeping.seq ih).after ask).le (le_of_eq (by ring)) (le_of_eq (by ring))).congr fun D x => ?_
    simp only [bind_assoc, pure_bind]

end Calls

/-- `unfold W; calls! [h₁, ..]; cost` proves `Calls B W k c` for a `do` block `W` that uses the programs `hᵢ`. -/
syntax "calls!" (" [" term,* "]")? : tactic

macro_rules
  | `(tactic| calls!) => `(tactic| calls! [])
  | `(tactic| calls! [$hs,*]) => `(tactic| (
      apply Calls.le
      case' h => repeat' first
        | with_reducible (first | apply Calls.of_program | apply Calls.ask | apply Calls.bind)
        $[| with_reducible_and_instances prog_call $hs]*
        | with_reducible_and_instances prog_step
      case hk => omega))

end Toolkit
