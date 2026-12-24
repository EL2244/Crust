import ThreeXors.PostQuantum.FixingAnswers.Moments
import ThreeXors.PostQuantum.FixingAnswers.Definitions
import Shared.Quantum.Circuits.Attackers

/-! # A quantum circuit runs a program on a random table

Let each gate's answers be drawn by a small quantum circuit. The table is far too large to draw in full. But a program
reads few entries, so we draw each when it is first read, and keep a list of the answers given so far. The list may
start with some fixed entries. Nothing about quantum circuits is used except that they contain the classical ones and
can be composed. -/

noncomputable section
namespace ThreeXors.PostQuantum.FixingAnswers
open Complexity Cryptography Shared.Quantum
variable {Q : Set QGate} {advice : Advice} {X Y Z Z' : Type} [Bits X] [Bits Y] [Bits Z] [Bits Z']

/-- Prepare an input, call a quantum subroutine, process its answer, and go on. -/
theorem hasQCirc_call (hQ : toffoliHadamard ⊆ Q) {R : Type} [Bits R] {ask : Z → X} {call : X → Law R}
    {process : Z × R → Z'} {rest : Z' → Law Y} {B t : ℕ} (hask : HasCirc ask B) (hcall : HasQCirc Q advice call B)
    (hprocess : HasCirc process B) (hrest : HasQCirc Q advice rest t)
    (lengths : len Z ≤ B ∧ len X ≤ B ∧ len R ≤ B ∧ len Z' ≤ B) :
    HasQCirc Q advice (fun z => (call (ask z)).bind fun r => rest (process (z, r))) (t + 33 * B) :=
  ((hcall.comp hQ hask).bind_withInput hQ (hrest.comp hQ hprocess)).mono (by omega)

variable {N : Type} {arity : N → ℕ} {s c : ℕ}

/-! ## Searching the list of earlier answers -/

/-- The list depends on the data z, and a circuit of size c that is given z searches it for a query to any one gate. -/
def Searchable (fixed : Z → List (Query arity × F2)) (c : ℕ) : Prop :=
  ∀ ν, HasCirc (fun w : Z × Str (arity ν) × F2 => lookup (fixed w.1) ⟨ν, w.2.1⟩ w.2.2) c

namespace Searchable
variable {fixed : Z → List (Query arity × F2)}

/-- The list can still be searched when the data are part of larger data. -/
theorem comp_proj (h : Searchable fixed c) {f : Z' → Z} (hf : IsProj f) :
    Searchable (fun z => fixed (f z)) c := fun ν =>
  (h ν).comp_proj (f := fun w : Z' × Str (arity ν) × F2 => (f w.1, w.2)) ((hf.comp IsProj.id.fst).prodMk IsProj.id.snd)

/-- One more entry, whose query and answer are among the data, costs 2s + 3 gates. -/
theorem cons (h : Searchable fixed c) {ν : N} (narrow : arity ν ≤ s) {y : Z → Str (arity ν)} {a : Z → F2}
    (hy : IsProj y) (ha : IsProj a) : Searchable (fun z => (⟨ν, y z⟩, a z) :: fixed z) (c + (2 * s + 3)) := by
  intro ν'
  by_cases name : ν' = ν
  · subst name
    have data : IsProj fun w : Z × Str (arity ν') × F2 => w.1 := IsProj.id.fst
    have asked : IsProj fun w : Z × Str (arity ν') × F2 => w.2.1 := IsProj.id.snd.fst
    have test := (asked.hasCirc (s := 0)).eqTest ((hy.comp data).hasCirc (s := 0))
    have width : len (Str (arity ν')) = arity ν' := by simp
    refine ((test.ite ((ha.comp data).hasCirc (s := 0)) (h ν')).congr fun w => ?_).mono (by rw [width, len_F2]; omega)
    by_cases same : w.2.1 = y w.1
    · rw [ite_eq_left same, ite_eq_left rfl, same]
      exact lookup_cons_self ..
    · rw [ite_eq_right same, ite_eq_right zero_ne_one]
      have other : (⟨ν', w.2.1⟩ : Query arity) ≠ ⟨ν', y w.1⟩ := fun e => same (eq_of_heq (Sigma.mk.inj e).2)
      exact lookup_cons_of_ne _ other _ _
  · exact ((h ν').congr fun w => lookup_cons_of_ne _ (fun e => name (Sigma.mk.inj e).1) _ _).mono (Nat.le_add_right ..)

/-- A list that does not depend on the data is searched with 2s + 3 gates for each entry. -/
theorem const (narrow : ∀ ν, arity ν ≤ s) (fixed : List (Query arity × F2)) :
    Searchable (fun _ : Z => fixed) (fixed.length * (2 * s + 3)) := by
  induction fixed with
  | nil => exact fun ν => IsProj.hasCirc (f := fun w : Z × Str (arity ν) × F2 => w.2.2) IsProj.id.snd.snd
  | cons e fixed ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact ih.cons (narrow e.1.1) (IsProj.const e.1.2) (IsProj.const e.2)

end Searchable

/-! ## The simulation -/

variable [Finite N] {p : Query arity → Law F2} {B : ℕ} (hQ : toffoliHadamard ⊆ Q) (narrow : ∀ ν, arity ν ≤ s)
  (gates : ∀ ν, HasQCirc Q advice (fun y : Str (arity ν) => p ⟨ν, y⟩) B)
include hQ narrow gates

/-- A quantum circuit runs a list of instructions on a random table. The data z hold the input, the memory and the
earlier answers. Each instruction adds its query, its answer and the new memory. -/
theorem hasQCirc_execute (output : SmallMap (X × Str s) Y s) (hY : len Y ≤ s) (steps : List (Instruction arity X s))
    {x : Z → X} {m : Z → Str s} {fixed : Z → List (Query arity × F2)} (hx : IsProj x) (hm : IsProj m)
    (search : Searchable fixed c) (hZ : len Z ≤ c) (room : c + steps.length * (2 * s + 3) + 2 * s ≤ B) :
    HasQCirc Q advice (fun z => (tableWith p (fixed z)).map fun τ => output.1 (x z, execute τ (x z) steps (m z)))
      ((steps.length + 1) * (33 * B)) := by
  induction steps generalizing Z c with
  | nil =>
    have result := (output.2.comp_proj (hx.prodMk hm)).hasQCirc (advice := advice) hQ
    exact (result.congr fun z => Law.map_const _ (output.1 (x z, m z))).mono (by rw [List.length_nil]; omega)
  | cons i steps ih =>
    rw [List.length_cons, Nat.succ_mul] at room ⊢
    have width := narrow i.name
    have ask : HasCirc (fun z => i.ask.1 (x z, m z)) s := i.ask.2.comp_proj (hx.prodMk hm)
    -- From the old data and a fresh sample we compute the query, then the answer, and then the new memory.
    have query := ask.comp_proj (f := fun w : Z × F2 => w.1) IsProj.id.fst
    have answer :=
      (search i.name).comp_proj (f := fun w : (Z × F2) × Str (arity i.name) => (w.1.1, w.2, w.1.2)) (by fun_prop)
    have memory := i.next.2.comp_proj
      (f := fun w : ((Z × F2) × Str (arity i.name)) × F2 => ((x w.1.1.1, m w.1.1.1), w.2))
      (((hx.prodMk hm).comp IsProj.id.fst.fst.fst).prodMk IsProj.id.snd)
    have process := query.share (answer.share ((IsProj.id.hasCirc (s := 0)).prodMk memory))
    -- The remaining instructions run on the longer data, with the new answer in the list.
    have old : IsProj fun w : (((Z × F2) × Str (arity i.name)) × F2) × Str s => w.1.1.1.1 := IsProj.id.fst.fst.fst.fst
    have length : len ((((Z × F2) × Str (arity i.name)) × F2) × Str s) = len Z + 1 + arity i.name + 1 + s := by simp
    have rest := ih (hx.comp old) IsProj.id.snd
      ((search.comp_proj old).cons width IsProj.id.fst.fst.snd IsProj.id.fst.snd) (by omega) (by omega)
    have asked : len (Str (arity i.name)) = arity i.name := by simp
    refine (hasQCirc_call hQ (ask.mono (by omega)) (gates i.name) (process.mono (by omega)) rest
      (by rw [len_F2]; omega)).congr fun z => Law.ext' fun φ => ?_
    -- Drawing this entry first does not change the distribution.
    exact ex_tableWith p (fixed z) (i.query (x z) (m z)) fun a τ =>
      φ (output.1 (x z, execute τ (x z) steps (i.next.1 ((x z, m z), a))))

/-- **Lazy sampling.** On average over a table with few fixed entries, a program wins no more often than a quantum
circuit can. This is the first half of Lemma 30.9. -/
theorem ex_success_le {game : Law (X × Set Y)} {S : ℕ} {β : ℝ} (hard : QHard Q advice game S β)
    (P : Program arity X Y s) (hX : len X ≤ s) (hY : len Y ≤ s) (fixed : List (Query arity × F2))
    (room : (fixed.length + s) * (2 * s + 3) + 3 * s ≤ B) (large : (s + 1) * (33 * B) ≤ S) :
    (tableWith p fixed).ex (P.success game) ≤ β := by
  have search : Searchable (fun _ : X => fixed) (fixed.length * (2 * s + 3) + s) := fun ν =>
    (Searchable.const narrow fixed ν).mono (Nat.le_add_right ..)
  have steps := Nat.mul_le_mul_right (2 * s + 3) P.short
  rw [Nat.add_mul] at room
  have simulator :=
    hasQCirc_execute hQ narrow gates P.output hY P.steps IsProj.id (IsProj.const 0) search (by omega) (by omega)
  have size : (P.steps.length + 1) * (33 * B) ≤ S := (Nat.mul_le_mul_right _ (Nat.succ_le_succ P.short)).trans large
  exact (Law.ex_comm _ _ _).trans_le (hard _ (simulator.mono size))

end ThreeXors.PostQuantum.FixingAnswers
