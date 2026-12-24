import Bridges.ThreeXors.Probability
import Bridges.StackMachines
import Bridges.Strings

/-! # Polynomial time in Three XORs

Three XORs defines polynomial time by stack machines that read `1ᵗ 0 x`, and it gives lengths by expressions. For maps with
such lengths, this is polynomial time in the shared sense. -/

noncomputable section
namespace Bridges
open Complexity Cryptography Turing

variable {α : Type} {e : α → Complexity.Tree}

/-! ## Lengths and strings -/

theorem ptime_len (l : ThreeXors.Len) {n : α → ℕ} (hn : PTime e n) : PTime e fun a => l.eval (n a) := by
  induction l with
  | const k => exact .const k
  | var => exact hn
  | add _ _ h h' => exact h.addNat h'
  | mul _ _ h h' => exact h.mulNat h'
  | sub _ _ h h' => exact h.subNat h'
  | div _ k h => exact h.divNat (.const k)
  | pow _ k h => exact h.powConst k
  | log2 _ h => exact h.log2
  | pow2above l h =>
    refine (PTime.const 2).powNat h.log2.succ ((((PBound.const 2).mul h.pbound).add (.const 2)).of_le fun a => ?_)
    rcases eq_or_ne (l.eval (n a)) 0 with zero | pos
    · simp [zero]
    · have := Nat.log2_self_le pos
      rw [Nat.pow_succ]
      omega

theorem str_eq {n : ℕ} (x : Str n) : ThreeXors.str (n := n) x = toList x :=
  congrArg List.ofFn (funext fun _ => decide_eq_decide.2 .rfl)

/-! ## Runs of a stack machine -/

theorem after_eq (M : ThreeXors.Machine) [d : DecidableEq M.K] (x : List Bool) (n : ℕ) :
    M.after x n = (next M.prog)^[n] ⟨some M.main, M.init, Function.update (fun _ => []) M.k₀ (x.map M.inp)⟩ := by
  obtain rfl : d = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ThreeXors.Machine.after, ih]; rfl

/-! ## Polynomial time -/

variable {a b : ℕ → ℕ} {f : ∀ t, Str (a t) → Str (b t)} {n : α → ℕ}

theorem ptime_lengths (h : ThreeXors.PolyTime a b f) (hn : PTime e n) :
    (PTime e fun c => a (n c)) ∧ PTime e fun c => b (n c) :=
  let ⟨la, lb, _, _, eq, _⟩ := h
  ⟨(ptime_len la hn).congr fun _ => (eq _).1, (ptime_len lb hn).congr fun _ => (eq _).2⟩

/-- A call to an algorithm of Three XORs. -/
theorem ptime_call (h : ThreeXors.PolyTime a b f) {x : ∀ c, Str (a (n c))} (hn : PTime e n) (hx : PTime e x) :
    PTime e fun c => f (n c) (x c) := by
  classical
  refine (ptime_ofList (y := fun c => toList (f (n c) (x c))) (ptime_lengths h hn).2 ?_).congr fun _ =>
    (ofList_toList _).symm
  obtain ⟨-, -, M, c, -, runs⟩ := h
  have finite {X : Type} (h : ThreeXors.Finite X) : Finite X :=
    let ⟨l, hl⟩ := h
    Finite.of_surjective l.get fun a => List.get_of_mem (hl a)
  have := finite M.finite.1
  have := finite M.finite.2.1
  have := finite M.finite.2.2
  have readable : Function.Injective M.out := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h M.readable, absurd h.symm M.readable, rfl]
  refine ptime_of_stackMachine M.prog M.main M.init M.inp readable
    ((hn.replicate (.const true)).append (.cons (.const false) (ptime_toList hx)))
    ((hn.powConst c).addNat (.const c)).pbound fun p => ?_
  have run := runs (n p) (x p)
  rw [after_eq M, str_eq (x p), str_eq (f (n p) (x p))] at run
  exact run

/-- The converse, for lengths that are given by expressions. -/
theorem polyTime_of_ptime (la lb : ThreeXors.Len) (ha : ∀ t, a t = la.eval t) (hb : ∀ t, b t = lb.eval t)
    (h : PTime (enc : (Σ t, Str (a t)) → _) fun p => f p.1 p.2) : ThreeXors.PolyTime a b f := by
  let inp (p : Σ t, Str (a t)) : List Bool := List.replicate p.1 true ++ false :: toList p.2
  have input : PTime (fun p => .ofBits (inp p)) inp := PTree.self
  have level : PTime (fun p => .ofBits (inp p)) fun p => p.1 :=
    (PTime.idxOf (.const false) input).congr fun p => by simp [inp, List.idxOf_append]
  have arg : PTime (fun p => .ofBits (inp p)) fun p => p.2 :=
    (ptime_ofList ((ptime_len la level).congr fun p => ha p.1) (level.succ.drop input)).congr fun p => by
      simp [inp, List.drop_append, ofList_toList]
  obtain ⟨A, time, bd, runs⟩ := PTree.tm2PolyOn (ptime_toList (h.substAlong (f := f) _ level arg))
  have long : PolyBd a := pbound_iff_polyBd.1 ((ptime_len la .self).congr ha).pbound
  obtain ⟨c, hc⟩ := (bd.comp (PolyBd.var.add (long.add (.const 1)))).le_canon
  have finite (X : Type) (_ : Fintype X) : ThreeXors.Finite X := ⟨Finset.univ.toList, by simp⟩
  let M : ThreeXors.Machine :=
    ⟨A.tm.K, A.tm.Λ, A.tm.σ, A.tm.Γ, ⟨finite _ A.tm.kFin, finite _ A.tm.ΛFin, finite _ A.tm.σFin⟩,
      A.tm.m, A.tm.main, A.tm.initialState, A.tm.k₀, A.tm.k₁, A.inputAlphabet.symm,
      A.outputAlphabet.symm, fun h => nomatch A.outputAlphabet.symm.injective h⟩
  refine ⟨la, lb, M, c, fun t => ⟨ha t, hb t⟩, fun t (x : Str (a t)) => ?_⟩
  have last := iterate_next_eq_haltList (T := t ^ c + c) _ (runs ⟨t, x⟩).some (by simpa [inp, toList] using hc t)
  rw [initList_eq] at last
  have eq := (@after_eq M A.tm.kDecidableEq (inp ⟨t, x⟩) (t ^ c + c)).trans last
  rw [str_eq x, str_eq (f t x)]
  exact ⟨congrArg (·.l) eq, (congrArg (·.stk M.k₁) eq).trans (haltList_stk A.tm _)⟩

end Bridges
