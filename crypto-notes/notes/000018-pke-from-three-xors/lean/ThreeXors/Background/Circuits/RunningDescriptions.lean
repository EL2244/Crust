import Foundations.PolyTime.Bridge.PolyTime
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Machine.Circuit
import Foundations.Extra

/-! # Running a description

The description of a circuit (Definition 12.10) can be run on an input in polynomial time, by evaluating the wires one
after another (`ptime_run`). Hence there is a universal circuit of polynomial size (`exists_hasCirc_run`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Notions Unif

section
universe u
variable {α : Type u} {e : α → Unif.Tree} {n : α → ℕ} {V : α → Type} [∀ a, Coded (V a)]

/-- The wires are evaluated one after another, each by folding over the list of the preceding wires. -/
theorem ptime_wire [∀ a, Zero (V a)] {gate : ∀ a, ℕ → ℕ → V a → V a → V a} {x : ∀ a, Fin (n a) → V a} {i : α → ℕ}
    (hV : Bounded e V) (zero : PTime e fun a => (0 : V a))
    (hgate : PTime (ext e fun a => ℕ × ℕ × V a × V a) fun p => gate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hx : PTime e x) (hi : PTime e i) : PTime e fun a => Notions.wire (gate a) (x a) (i a) := by
  have hn := PTime.of_listed_fin hx.listed
  refine PTime.courseOfValues (f := fun a i l => if h : i < n a then x a ⟨i, h⟩ else
    (List.finRange i).foldl (fun v (j : Fin i) => gate a i j v (l.getD j 0)) 0) hV (fun a i => ?_) hi (by ptime)
  rw [Notions.wire, Fin.foldl_eq_finRange_foldl]
  simp

end

/-- A description can be run on an input in polynomial time. -/
theorem ptime_run {α : Type} {e : α → Unif.Tree} {n s m : α → ℕ} {c : ∀ a, Description (n a) (s a) (m a)}
    {x : ∀ a, V (n a)} (hs : PTime e s) (hm : PTime e m) (hc : PTime e c) (hx : PTime e x) :
    PTime e fun a => (c a).run (x a) := by
  have hn := PTime.of_listed_fin hx.listed
  unfold Description.run row
  ptime [PTime.nth, ptime_wire]

/-- The map from a description and an input to the output has a circuit of polynomial size. This is Lemma 12.11(a) with
an unnamed exponent. -/
theorem exists_hasCirc_run : ∃ k, ∀ n s m, HasCirc
    (fun p : V (4 * (n + s + m) ^ 2) × V n => Description.run (s := s) (m := m) p.1 p.2) ((n + s + m + 2) ^ k) := by
  have number {n : ℕ × ℕ × ℕ → ℕ} (le : ∀ a, n a ≤ a.1 + a.2.1 + a.2.2 + 2 := by intro a; omega) :=
    eventually_ptime_of_le le
  obtain ⟨k, h⟩ := exists_le_pow_of_eventually (fun _ => Nat.le_add_left ..)
    (((number (n := (·.1))).and ((number (n := (·.2.1))).and (number (n := (·.2.2))))).mono fun e ⟨hn, hs, hm⟩ =>
      PTime.hasCirc (e := e) (f := fun a (p : V (4 * (a.1 + a.2.1 + a.2.2) ^ 2) × V a.1) =>
        Description.run (s := a.2.1) (m := a.2.2) p.1 p.2) (by ptime [ptime_run]) (by ptime) (by ptime))
  exact ⟨k, fun n s m => let ⟨_, le, circ⟩ := h (n, s, m); circ.mono le⟩

end Pke.Kdm
