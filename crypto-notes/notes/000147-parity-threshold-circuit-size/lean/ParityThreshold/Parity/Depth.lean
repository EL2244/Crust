import ParityThreshold.Definitions
import Shared.Complexity.Boolean.Compose

/-!
# Depth by paths and depth by levels

The paper measures depth by the longest path from an input bit to the output, and the library by arranging the gates on
levels. The two agree after deleting unused gates and replacing constant gates by their values.
-/

namespace ParityThreshold

open Complexity

variable {ι : Type} {B : GateSet} {C : Circuit ι Unit} {v : Source ι C.size} {d t : ℕ}

/-- A path meets each level at most once. -/
theorem PathTo.le (path : PathTo C v t) (levels : C.DepthAtMost d) : t ≤ d := by
  refine levels.induction (P := fun h v => ∀ t, PathTo C v t → t ≤ h) ?_ ?_ ?_ v t path
  · rintro h i t ⟨⟩; exact Nat.zero_le h
  · rintro h b t ⟨⟩
  · rintro h g ih t (_ | path); exact Nat.succ_le_succ (ih _ _ path)

/-- A gate that no input bit reaches is constant. -/
theorem constant_of_no_path (x y : ι → Bool) : (∀ t, ¬PathTo C v t) → C.wire x v = C.wire y v := by
  refine C.depthAtMost_size.induction (P := fun _ v => (∀ t, ¬PathTo C v t) → C.wire x v = C.wire y v)
    (fun _ i h => absurd (.input i) (h 0)) (fun _ _ _ => rfl) (fun _ g ih h => ?_) v
  show C.value x g = C.value y g
  rw [C.value_eq, C.value_eq]
  exact congrArg _ (funext fun a => ih a fun t path => h _ path.gate)

/-- If the paths to the output are short, then the gates that matter fit on few levels. -/
theorem inSizeDepth_of_paths (hC : C.Over B) (short : ∀ t, PathTo C (C.out ()) t → t ≤ d) :
    InSizeDepth B (fun x => C.eval x ()) C.size d := by
  classical
  refine inSizeDepth_iff_network.2 ⟨Finset.univ.image fun g x => C.value x g, Finset.card_image_le.trans (by simp), ?_⟩
  simp only [Circuit.eval_eq]
  refine C.depthAtMost_size.induction
    (P := fun _ v => ∀ d, (∀ t, PathTo C v t → t ≤ d) → InNetwork B ↑(Finset.univ.image fun g x => C.value x g) d (C.wire · v))
    (fun _ i d _ => .input d i) (fun _ b d _ => .const d b) (fun _ g ih d short => ?_) _ d short
  cases d with
  | zero =>
    have unreached (t) (path : PathTo C (.gate g) t) : False := by have := short t path; cases path; omega
    rw [funext fun x => constant_of_no_path x (fun _ => false) unreached]
    exact .const 0 _
  | succ d =>
    have eq : (C.wire · (.gate g)) = _ := funext fun x => C.value_eq x g
    rw [eq]
    exact .gate (hC g) (fun a => ih a d fun t path => Nat.le_of_succ_le_succ (short _ path.gate))
      (Finset.mem_image.2 ⟨g, Finset.mem_univ g, eq⟩)

/-- The library's "depth at most `d`" is the paper's. -/
theorem inSizeDepth_iff_paths {f : (ι → Bool) → Bool} {s : ℕ} : InSizeDepth B f s d ↔
    ∃ C : Circuit ι Unit, C.Over B ∧ C.size ≤ s ∧ (∀ t, PathTo C (C.out ()) t → t ≤ d) ∧ ∀ x, C.eval x () = f x := by
  constructor
  · rintro ⟨C, hC, size, levels, eval⟩
    exact ⟨C, hC, size, fun t path => path.le levels, fun x => by rw [eval]⟩
  · rintro ⟨C, hC, size, short, eval⟩
    exact ((inSizeDepth_of_paths hC short).mono size le_rfl).congr fun x => (eval x).symm

/-- Every circuit whose output is not constant has a depth. -/
theorem exists_hasDepth {x y : ι → Bool} (ne : C.eval x () ≠ C.eval y ()) : ∃ d, HasDepth C d := by
  rw [C.eval_eq, C.eval_eq] at ne
  exact BddAbove.exists_isGreatest_of_nonempty ⟨C.size, fun t path => PathTo.le path C.depthAtMost_size⟩
    (not_forall_not.1 (mt (constant_of_no_path x y) ne))

/-- A circuit can be made one gate deeper: the new output gate copies the old output. -/
theorem HasDepth.deeper (hC : C.Over .threshold) (depth : HasDepth C d) :
    ∃ C' : Circuit ι Unit, C'.Over .threshold ∧ HasDepth C' (d + 1) ∧ C'.eval = C.eval ∧ C'.size = C.size + 1 := by
  let lift : Source ι C.size → Source ι (C.size + 1)
    | .input i => .input i
    | .const b => .const b
    | .gate g => .gate g.castSucc
  let gate : Option (Fin C.size) → Gate
    | some g => C.gate g
    | none => .threshold ![1] 1
  let arg : ∀ g, Fin (gate g).arity → Source ι C.size
    | some g => C.arg g
    | none => fun _ => C.out ()
  have acyclic (j : Fin (C.size + 1)) (a i) (h : lift (arg (finSuccEquivLast j) a) = .gate i) : i < j := by
    revert a
    induction j using Fin.lastCases with
    | last =>
      intro a h
      generalize arg _ a = v at h
      cases v <;> cases h
      exact Fin.castSucc_lt_last _
    | cast j =>
      rw [finSuccEquivLast_castSucc]
      intro a h
      cases e : arg (some j) a <;> rw [e] at h <;> cases h
      exact C.acyclic j a _ e
  let C' : Circuit ι Unit := ⟨C.size + 1, fun j => gate (finSuccEquivLast j), fun j a => lift (arg _ a),
    fun _ => .gate (.last _), acyclic⟩
  have step (j : Fin (C.size + 1)) (t) :
      PathTo C' (.gate j) (t + 1) ↔ ∃ a, PathTo C' (lift (arg (finSuccEquivLast j) a)) t :=
    ⟨fun | .gate h => ⟨_, h⟩, fun ⟨_, h⟩ => .gate h⟩
  have same (t v) : PathTo C' (lift v) t ↔ PathTo C v t := by
    induction t generalizing v with
    | zero => cases v <;> constructor <;> rintro ⟨⟩ <;> exact .input _
    | succ t ih =>
      cases v with
      | gate g =>
        refine (step g.castSucc t).trans ?_
        rw [finSuccEquivLast_castSucc]
        exact ⟨fun ⟨a, h⟩ => .gate ((ih _).1 h), fun | .gate h => ⟨_, (ih _).2 h⟩⟩
      | _ => constructor <;> rintro ⟨⟩
  have top (t) : PathTo C' (.gate (.last _)) (t + 1) ↔ PathTo C (C.out ()) t := by
    rw [step, finSuccEquivLast_last]
    exact ⟨fun ⟨_, h⟩ => (same _ _).1 h, fun h => ⟨(0 : Fin 1), (same _ _).2 h⟩⟩
  have value (x) : C'.value x = fun j => (finSuccEquivLast j).elim (C.eval x ()) (C.value x) := by
    refine C'.value_unique x fun j => ?_
    have read (v) : (lift v).value x (fun j => (finSuccEquivLast j).elim (C.eval x ()) (C.value x)) = C.wire x v := by
      cases v <;> simp [lift]
    simp only [C', read]
    cases finSuccEquivLast j with
    | some g => exact C.value_eq x g
    | none => cases h : C.eval x () <;> simp [gate, arg, Gate.threshold, ← C.eval_eq, h]
  refine ⟨C', fun j => ?_, ⟨(top d).2 depth.1, ?_⟩, funext fun x => funext fun _ => ?_, rfl⟩
  · simp only [C']
    cases finSuccEquivLast j with
    | some g => exact hC g
    | none => exact ⟨_, _, _, rfl⟩
  · rintro (_ | t) h
    exacts [Nat.zero_le _, Nat.succ_le_succ (depth.2 ((top t).1 h))]
  · show C'.value x (.last _) = _
    simp [value]

end ParityThreshold
