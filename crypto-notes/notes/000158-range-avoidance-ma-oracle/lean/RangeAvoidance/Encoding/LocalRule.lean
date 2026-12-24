import RangeAvoidance.Encoding.Gates
import RangeAvoidance.Encoding.Quadratic
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# A proof of proximity for local rules

Let a table be *valid* if at every position the entries around it obey a rule that can be checked in polynomial time.
Merlin can convince Arthur that what he reads is close to a valid table: the rule is a circuit, and the circuit is a system
of quadratic constraints.
-/

noncomputable section

namespace RangeAvoidance

open Complexity Program

variable {α : Type} {e : α → Tree} {h n s : α → ℕ} {F β γ σ : α → Type} [∀ p, Coded (F p)] [∀ p, Field (F p)]
  [∀ p, Algebra F2 (F p)] {b : ∀ p, ℕ → F p}

theorem ptime_algebraMap {x : α → F2} (add : PAdd e F) (mul : PMul e F) (hx : PTime e x) :
    PTime e fun p => algebraMap F2 (F p) (x p) := by
  simp only [Algebra.algebraMap_eq_smul_one]
  ptime

theorem Program.ptime_constraint {C : ∀ p, Gates (Input (h p) (n p)) Unit (s p)} {x : ∀ p, F p}
    {i : ∀ p, Wire (h p) (n p) (s p) ⊕ Fin (s p) ⊕ Bool} {v : ∀ p, Around (h p) (Wire (h p) (n p) (s p) → F p)}
    (hF : Arithmetic e b) (hh : PTime e h) (hs : PTime e s) (hC : PTime e C) (hi : PTime e i) (hx : PTime e x)
    (hv : PTime e v) : PTime e fun p => constraint (b p) (C p) (i p) (x p) (v p) := by
  obtain ⟨_, _, -, _, -⟩ := hF
  have : PTime (ext e fun p => ℕ × (Input (h p) (n p) ⊕ F2 ⊕ Fin (s p))) fun y => seen (v y.1) y.2.1 y.2.2 := by
    unfold seen inputsAt
    ptime [ptime_algebraMap]
  unfold constraint operation
  ptime [ptime_algebraMap]

variable [∀ p, Coded (β p)] [∀ p, Coded (γ p)] [∀ p, Coded (σ p)] [∀ p, Nonempty (β p)]

/-- Suppose that `U T` obeys a local rule and shows `G T`, and that every table that obeys the rule shows a value of `G`. Then
`G` has an encoding. -/
theorem encodable_of_rule (hF : Arithmetic e b) (hh : PTime e h) (hb : ∀ p, Independent (b p) (h p + 3)) (hσ : Packed e σ)
    {G : ∀ p, (Str (h p) → β p) → Str (h p) → γ p} {U : ∀ p, (Str (h p) → β p) → Str (h p) → σ p} (hU : InLayers e U)
    (rule : ∀ p, Str (h p) → Around (h p) (σ p) → Prop) (out : ∀ p, σ p → γ p)
    (hrule : PDec (ext e fun p => Str (h p) × Around (h p) (σ p)) fun x => rule x.1 x.2.1 x.2.2)
    (hout : PTime (ext e σ) fun x => out x.1 x.2)
    (obeys : ∀ p T a, rule p a (around (U p T) a)) (shows : ∀ p T a, out p (U p T a) = G p T a)
    (sound : ∀ p u, (∀ a, rule p a (around u a)) → ∃ T, ∀ a, out p (u a) = G p T a) : Encodable e G := by
  classical
  have ⟨_, _, _, _, _⟩ := hF
  obtain ⟨n, pack, unpack, hn, hpack, hunpack, back⟩ := hσ
  -- The rule as a circuit.
  obtain ⟨s, C, hs, hC, accepts⟩ : ∃ (s : α → ℕ) (C : ∀ p, Gates (Input (h p) (n p)) Unit (s p)), PTime e s ∧ PTime e C ∧
      ∀ p a v, (C p).run (inputsAt a v) () = 1 ↔ rule p a fun j => unpack p (v j) := by
    obtain ⟨N, hN, run⟩ := PTime.exists_netlist (e := e) (f := fun p (x : Input (h p) (n p) → F2) (_ : Unit) =>
      if rule p (fun t => x (.inl t)) fun j => unpack p fun i => x (.inr (j, i)) then 1 else 0) (by ptime)
    refine ⟨fun p => (N p).1, fun p => (N p).2, hN.sigmaFst, hN.sigmaSnd, fun p a v => ?_⟩
    change (N p).run _ () = 1 ↔ _
    by_cases holds : rule p a fun j => unpack p (v j) <;> simp [run, inputsAt, holds]
  have : PTime (ext e fun p => Input (h p) (n p) → F2) fun x => (C x.1).value x.2 :=
    PTime.gatesRun (C := fun x : Σ p, Input (h p) (n p) → F2 =>
      (⟨(C x.1).op, (C x.1).left, (C x.1).right, fun g => .inr (.inr g)⟩ : Gates _ (Fin (s x.1)) _)) (by ptime) .var
      |>.congr fun x => Gates.value_unique _ _ (Gates.value_eq ⟨(C x.1).op, (C x.1).left, (C x.1).right, _⟩ _)
  -- The honest tables hold the values on all wires.
  have wires := (hU.map pack hpack).thenLocal hh (fun p a v (k : Wire (h p) (n p) (s p)) =>
    algebraMap F2 (F p) (Sum.elim a (Sum.elim (v none) ((C p).value (inputsAt a v))) k))
    (by unfold inputsAt; ptime [ptime_algebraMap])
  have bit (p : α) (c : F2) : (if algebraMap F2 (F p) c = 1 then 1 else 0) = c := by
    rcases F2.eq_zero_or_one c with rfl | rfl <;> simp
  refine encodable_of_constraints hF hh hb (by ptime) (by ptime) (fun p => constraint (b p) (C p))
    (by ptime [Program.ptime_constraint]) (fun p => constraint_isQuadratic (C p)) wires
    (fun p x => out p (unpack p fun i => if x (.inr (.inl i)) = 1 then 1 else 0)) (by ptime) (fun p T i a => ?_)
    (fun p T a => by simp only [Sum.elim_inr, Sum.elim_inl, bit, around_none, back, shows]) fun p u holds => ?_
  · refine (constraint_bits_iff (hb p) (C p) a _).2 ?_ i
    simp only [Sum.elim_inl, Sum.elim_inr, around_none, neighbour_none, accepts, back, true_and]
    exact ⟨rfl, obeys p T a⟩
  · choose w hw using fun a k => exists_bit (x := u a k) (by simpa [constraint] using holds (.inl k) a)
    obtain rfl : u = fun a k => algebraMap F2 (F p) (w a k) := funext fun a => funext (hw a)
    simp only [bit]
    exact sound p (fun a => unpack p fun i => w a (.inr (.inl i))) fun a =>
      (accepts p a _).1 ((constraint_bits_iff (hb p) (C p) a (around w a)).1 fun i => holds i a).2.2

end RangeAvoidance
