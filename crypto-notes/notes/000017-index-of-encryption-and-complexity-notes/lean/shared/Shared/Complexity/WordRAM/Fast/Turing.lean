import Shared.Complexity.WordRAM.Fast.Lists
import Shared.Complexity.WordRAM.Fast.Int
import Shared.Complexity.Machines.Basic

/-! # A Turing machine on the word RAM, in nearly the same time -/

noncomputable section

namespace Complexity.WordRAM

instance storedTuringConfig {M : TuringMachine} : Stored M.Config := .comap fun c : M.Config => (c.state, c.inputHead, c.tape, c.head, c.output.reverse)

variable {α : Type} [Stored α] {T t : α → ℕ} {M : TuringMachine} {x y : α → List Bool}

theorem FastDec.eqOption {ι : Type} [Scalar ι] {o : α → Option ι} (h : Fast T o) (u : Option ι) : FastDec T fun a => o a = u :=
  (FastDec.eq (h.optionElim (φ := fun _ b => Scalar.toNat b + 1) (.const 0) (by fast)) (.const (u.elim 0 (Scalar.toNat · + 1)))).congr
    fun a => by cases o a <;> cases u <;> simp [Scalar.injective.eq_iff]

theorem Fast.turingStep {c : α → M.Config} (hx : Fast T fun a => ((x a).length, fun i : ℕ => (x a)[i]?)) (hc : Fast T c) :
    Fast T fun a => M.step (x a) (c a) := by
  have parts : Fast T fun a => ((c a).state, (c a).inputHead, (c a).tape, (c a).head, (c a).output.reverse) := hc.same
  have position : Fast T fun a => (c a).inputHead := parts.snd.fst
  have tape (k) : Fast T fun a => (c a).tape k := .app _ _ parts.snd.snd.fst (.const k)
  have head (k) : Fast T fun a => (c a).head k := .app _ _ parts.snd.snd.snd.fst (.const k)
  have out : Fast T fun a => (c a).output.reverse := parts.snd.snd.snd.snd
  have const {ι : Type} [Scalar ι] (u : Option ι) : Fast T fun _ => u := by cases u; exacts [.none, .some (.const _)]
  have cell : Fast T fun a => TuringMachine.inputCell (x a) (c a).inputHead :=
    (Fast.ite (.eq position (.const 0)) .none (.app _ _ hx.snd (position.subNat (.const 1)))).congr
      fun a => by cases (c a).inputHead <;> rfl
  refine (Fast.cases (fun a => ((c a).state, TuringMachine.inputCell (x a) (c a).inputHead, fun k => (c a).tape k ((c a).head k)))
    (fun a u => u.1.elim (c a) fun q => let act := M.action q u.2.1 u.2.2
      ⟨act.next, min ((c a).inputHead + act.inputMove.offset).toNat ((x a).length + 1),
        fun k i => if i = (c a).head k then act.write k else (c a).tape k i, fun k => (c a).head k + (act.move k).offset,
        (c a).output ++ act.print.toList⟩) (fun u => ?_) ?_).congr fun a => by rw [TuringMachine.step]; cases (c a).state <;> rfl
  · exact ((FastDec.eqOption parts.fst u.1).and ((FastDec.eqOption cell u.2.1).and
      (.forallConst (p := fun a k => (c a).tape k ((c a).head k) = u.2.2 k) fun k => .eqOption (.app _ _ (tape k) (head k)) _))).congr
      fun a => by simp only [Prod.ext_iff, funext_iff]
  rintro ⟨_ | q, b, v⟩
  · exact hc
  dsimp only [Option.elim]
  generalize M.action q b v = act
  have tapes : Fast T fun a k i => if i = (c a).head k then act.write k else (c a).tape k i := .lamConst fun k =>
    ((tape k).update (head k) (const (act.write k))).congr fun _ => funext fun _ => (Function.update_apply ..).symm
  have heads : Fast T fun a k => (c a).head k + (act.move k).offset := .lamConst fun k => (head k).addInt (.const _)
  have printed : Fast T fun a => ((c a).output ++ act.print.toList).reverse := by
    cases act.print with
    | none => exact out.congr (by simp)
    | some b => exact ((Fast.const b).cons out).congr (by simp)
  exact ((const act.next).pair (((position.intCast.addInt (.const act.inputMove.offset)).intToNat.minNat (hx.fst.addNat (.const 1))).pair
    (tapes.pair (heads.pair printed)))).same

theorem turing_heads_le (M : TuringMachine) (x : List Bool) (t : ℕ) :
    (M.run x t).inputHead ≤ x.length + 1 ∧ ∀ k, ((M.run x t).head k).natAbs ≤ t := by
  induction t with
  | zero => exact ⟨Nat.le_add_left .., fun _ => le_rfl⟩
  | succ t ih =>
    have move (k) (m : Move) : ((M.run x t).head k + m.offset).natAbs ≤ t + 1 := by
      have := ih.2 k
      cases m <;> simp only [Move.offset] <;> omega
    rw [TuringMachine.run, TuringMachine.step]
    cases (M.run x t).state
    exacts [⟨ih.1, fun k => (ih.2 k).trans t.le_succ⟩, ⟨Nat.min_le_right .., fun k => move k _⟩]

/-- What a Turing machine computes in time `t`, the word RAM computes in time `Õ(t)`. -/
theorem Fast.turing (hx : Fast T x) (ht : Fast T t) (reads : ∀ a, (x a).length ≤ T a) (le : ∀ a, t a ≤ T a)
    (h : ∀ a, M.Outputs (x a) (y a) (t a)) : Fast T y := by
  have core {α : Type} [Stored α] {T t : α → ℕ} {x : α → List Bool} (hx : Fast (fun _ => 0) fun a => ((x a).length, fun i : ℕ => (x a)[i]?))
      (ht : Fast T t) (le : ∀ a, t a ≤ T a) : Fast T fun a => M.run (x a) (t a) := by
    refine Fast.forRange (fun a => M.run (x a)) (fun a _ => M.step (x a)) (fun _ _ => 0) ht ?_
      (((((hx.fst.mono fun _ => Nat.zero_le _).addNat ht).addNat ht).addNat (.const (M.states + 1))).small_one ?_)
      (.turingStep (by fast) (by fast)) (fun _ _ _ => rfl) (Within.self.mono (by simpa using le))
    · have tapes : Fast T fun _ (_ : Fin M.tapes) (_ : ℤ) => (Option.none : Option Bool) := .blank fun _ => isBlank_none.const.const
      have heads : Fast T fun _ (_ : Fin M.tapes) => (0 : ℤ) := .lamConst fun _ => .const 0
      exact ((Fast.const M.start).some.pair ((Fast.const 1).pair (tapes.pair (heads.pair (Fast.nil (β := fun _ => Bool)))))).same
    rintro a B two - (fits : (x a).length + t a + t a + (M.states + 1) ≤ B) _ ⟨i, hi, rfl⟩
    obtain ⟨position, heads⟩ := turing_heads_le M (x a) i
    have bit (b : Bool) : Fits B b := b.toNat_le.trans (by omega)
    exact ⟨fits_option.2 fun q _ => show q.val ≤ B by omega, position.trans (by omega), fun _ _ => fits_option.2 fun b _ => bit b,
      fun k => show Scalar.toNat ((M.run (x a) i).head k) ≤ B by have := heads k; rw [toNat_int]; omega, fun b _ => bit b⟩
  have run : Fast T fun a => M.run (x a) (t a) :=
    (hx.index reads).given (core (Fast.known fun a => ((x a).length, fun i : ℕ => (x a)[i]?)) ht.weaken.restrict fun _ => le _)
  have parts : Fast T fun a => let c := M.run (x a) (t a); (c.state, c.inputHead, c.tape, c.head, c.output.reverse) := run.same
  have out : Fast T fun a => (y a).reverse := parts.snd.snd.snd.snd.congr fun a => congrArg _ (h a).2.symm
  exact (out.reverse fun a => by simpa using (h a).length_le.trans (le a)).congr (by simp)

end Complexity.WordRAM
