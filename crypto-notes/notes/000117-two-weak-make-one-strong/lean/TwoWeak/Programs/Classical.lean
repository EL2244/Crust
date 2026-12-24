import TwoWeak.Programs.Uncompute
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# Classical polynomial time, in superposition

A machine can write a Boolean circuit for any polynomial-time function. To evaluate a circuit with `s` gates, we update all its
gates at once, `s` times over. After `t` rounds the first `t` gates have their final values.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum

/-! ## Evaluating a Boolean circuit in rounds -/

namespace Rounds
variable {ι κ : Type} {s : ℕ} (C : Gates ι κ s)

/-- The wires of a Boolean circuit are its inputs, two constants and its gates. -/
abbrev Wire (ι : Type) (s : ℕ) : Type := ι ⊕ F2 ⊕ Fin s

/-- The wire that gate `g` really reads: a gate that does not precede it counts as zero. -/
def source (g : Fin s) (v : Wire ι s) : Wire ι s := v.elim .inl (.inr <| ·.elim .inl fun g' => if g' < g then .inr g' else .inl 0)

/-- At the start, all gates hold zero. -/
def start (s : ℕ) (x : ι → Bool) : Wire ι s → Bool := Sum.elim x (Sum.elim F2.toBool fun _ => false)

/-- In one round, every gate is evaluated on the present values of the wires. -/
def next (σ : Wire ι s → Bool) : Wire ι s → Bool :=
  Sum.elim (fun i => σ (.inl i)) <| Sum.elim (fun c => σ (.inr (.inl c))) fun g =>
    F2.toBool (C.op g (F2.ofBool (σ (source g (C.left g)))) (F2.ofBool (σ (source g (C.right g)))))

/-- Each round makes one more gate right. -/
theorem foldr_next (x : ι → Bool) (rounds : List ℕ) (v : Wire ι s) (early : ∀ g, v = .inr (.inr g) → g < rounds.length) :
    F2.ofBool (rounds.foldr (fun _ => next C) (start s x) v) =
      v.elim (F2.ofBool ∘ x) (Sum.elim id (C.value (F2.ofBool ∘ x))) := by
  induction rounds generalizing v with
  | nil =>
    rcases v with i | c | g
    exacts [rfl, F2.ofBool_toBool c, (Nat.not_lt_zero _ (early g rfl)).elim]
  | cons _ rounds ih =>
    rcases v with i | c | g
    · exact ih (.inl i) nofun
    · exact ih (.inr (.inl c)) nofun
    have read (v : Wire ι s) : F2.ofBool (rounds.foldr (fun _ => next C) (start s x) (source g v)) =
        v.elim (F2.ofBool ∘ x) (Sum.elim id fun g' => if g' < g then C.value (F2.ofBool ∘ x) g' else 0) := by
      rcases v with i | c | g'
      · exact ih (.inl i) nofun
      · exact ih (.inr (.inl c)) nofun
      simp only [source, Sum.elim_inr]
      split_ifs with before
      · exact ih _ (by rintro _ ⟨⟩; exact Nat.lt_of_lt_of_le before (Nat.le_of_lt_succ (early g rfl)))
      · exact ih _ nofun
    rw [Sum.elim_inr, Sum.elim_inr, Gates.value]
    simp only [← read]
    exact F2.ofBool_toBool _

end Rounds

/-! ## Polynomial-time functions are computed -/

variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name}
  {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]
  {κ : α → Type} [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] [∀ a, Coded (κ a)]
  {μ : α → Type} [∀ a, Fintype (μ a)] [∀ a, DecidableEq (μ a)] [∀ a, Coded (μ a)]

namespace Computes

section Bits
variable {φ ψ χ : ∀ a, (ι a → Bool) → Bool}

/-- One bit selects between two others, with one Toffoli gate. -/
protected theorem cond (hφ : Computes e E fun a x (_ : Unit) => φ a x) (hψ : Computes e E fun a x (_ : Unit) => ψ a x)
    (hχ : Computes e E fun a x (_ : Unit) => χ a x) : Computes e E fun a x (_ : Unit) => bif φ a x then ψ a x else χ a x :=
  (hχ.add (toffoliGate.comp (hφ.pair (hψ.add hχ)))).congr fun a x => by
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases φ a x <;> cases ψ a x <;> cases χ a x <;> rfl

/-- Any operation on two bits, given by its table. -/
theorem binary (op : α → Bool → Bool → Bool) (table : ∀ b c, PTime e fun a => op a b c)
    (hφ : Computes e E fun a x (_ : Unit) => φ a x) (hψ : Computes e E fun a x (_ : Unit) => ψ a x) :
    Computes e E fun a x (_ : Unit) => op a (φ a x) (ψ a x) :=
  have entry (b c : Bool) : Computes e E fun a (_ : ι a → Bool) (_ : Unit) => op a b c :=
    .const (.lam (.const _) (table b c).weaken) hφ.inputs
  (hφ.cond (hψ.cond (entry true true) (entry true false)) (hψ.cond (entry false true) (entry false false))).congr fun a x => by
    cases φ a x <;> cases ψ a x <;> rfl

end Bits

open Rounds
variable {s : α → ℕ} {C : ∀ a, Gates (ι a) (κ a) (s a)}

theorem one_round (hs : PTime e s) (hC : PTime e C) (hι : Listed e ι) : Computes e E fun a => next (C a) := by
  have wires : Listed e fun a => Wire (ι a) (s a) := by ptime
  have read {v : ∀ a, Fin (s a) → Wire (ι a) (s a)} (hv : PTime e v) :
      Computes (ext e fun a => Fin (s a)) (fun p => E p.1) fun p σ (_ : Unit) => σ (source p.2 (v p.1 p.2)) :=
    cnotGate (by unfold source; ptime) (by ptime)
  have gates : Computes e E fun a σ (g : Fin (s a)) => next (C a) σ (.inr (.inr g)) :=
    of_bits (binary (fun (p : Σ a, Fin (s a)) b c => F2.toBool ((C p.1).op p.2 (F2.ofBool b) (F2.ofBool c)))
      (fun b c => .f2ToBool (.app _ _ (.app _ _ hC.gatesOp.unlam (.const (F2.ofBool b))) (.const (F2.ofBool c))))
      (read hC.gatesLeft) (read hC.gatesRight)) wires (.fin hs)
  have inputs : Computes e E fun a (σ : Wire (ι a) (s a) → Bool) (i : ι a) => σ (.inl i) := select _ PTime.var.inl wires hι
  have constants : Computes e E fun a (σ : Wire (ι a) (s a) → Bool) (c : F2) => σ (.inr (.inl c)) :=
    select _ PTime.var.inl.inr wires (.const _)
  exact inputs.pair (constants.pair gates)

/-- A Boolean circuit that the machine can write is computed. -/
theorem of_gates (hs : PTime e s) (hC : PTime e C) (hι : Listed e ι) (hκ : Listed e κ) :
    Computes e E fun a x k => F2.toBool ((C a).run (F2.ofBool ∘ x) k) := by
  have wires : Listed e fun a => Wire (ι a) (s a) := by ptime
  have first : Computes e E fun a (x : ι a → Bool) => start (s a) x := (Computes.id hι).pair (.const (by ptime) hι)
  have rounds : Computes e E fun a σ => (List.range (s a)).foldr (fun _ => next (C a)) σ :=
    .foldr ((one_round hs hC hι).pull Sigma.fst ptree_ext) hs.range wires
  refine ((select (fun a => (C a).out) (by ptime) wires hκ).comp (rounds.comp first)).congr fun a x => funext fun k => ?_
  rw [Gates.run, ← foldr_next (C a) x (List.range (s a)) _ (by simp), F2.toBool_ofBool]

/-- **Every polynomial-time function can be computed in superposition.** -/
theorem of_ptime {f : ∀ a, (ι a → Bool) → κ a → Bool} (hf : PTime (ext e fun a => ι a → Bool) fun p => f p.1 p.2)
    (hι : Listed e ι) (hκ : Listed e κ) : Computes e E f := by
  obtain ⟨C, written, same⟩ := PTime.exists_netlist (e := e) (f := fun a x k => F2.ofBool (f a (fun i => F2.toBool (x i)) k))
    (by ptime) hι hκ
  refine (of_gates written.sigmaFst written.sigmaSnd hι hκ).congr fun a x => ?_
  simp [show (C a).2.run = _ from same a]

/-- A polynomial-time function of the input and of a computed value. -/
protected theorem map {f : ∀ a, (ι a → Bool) → κ a → Bool} (hf : Computes e E f)
    (g : ∀ a, (ι a → Bool) → (κ a → Bool) → μ a → Bool)
    (hg : PTime (ext e fun a => (ι a → Bool) × (κ a → Bool)) fun p => g p.1 p.2.1 p.2.2) (hμ : Listed e μ) :
    Computes e E fun a x => g a x (f a x) :=
  have hι := hf.inputs
  have hκ := hf.outputs
  (of_ptime (f := fun a (z : ι a ⊕ κ a → Bool) => g a (fun i => z (.inl i)) fun k => z (.inr k)) (by ptime) hf.listed hμ).comp
    ((Computes.id hι).pair hf)

/-- A polynomial-time test of a computed value chooses between two others. -/
theorem test {f g : ∀ a, (ι a → Bool) → κ a → Bool} {v : ∀ a, (ι a → Bool) → μ a → Bool} {c : ∀ a, (μ a → Bool) → Prop}
    [∀ a y, Decidable (c a y)] (hc : PDec (ext e fun a => μ a → Bool) fun p => c p.1 p.2) (hv : Computes e E v)
    (hf : Computes e E f) (hg : Computes e E g) : Computes e E fun a x => if c a (v a x) then f a x else g a x :=
  have hκ := hf.outputs
  have hμ := hv.outputs
  (hv.pair (hf.pair hg)).map
    (fun a _ z => if c a fun o => z (.inl o) then fun k => z (.inr (.inl k)) else fun k => z (.inr (.inr k))) (by ptime) hκ

end Computes

/-- A polynomial-time involution of the basis states runs in place. -/
theorem Runs.of_involutive {f : ∀ a, (ι a → Bool) → ι a → Bool} (hf : PTime (ext e fun a => ι a → Bool) fun p => f p.1 p.2)
    (hι : Listed e ι) (involutive : ∀ a, Involutive (f a)) : Runs e E fun a => basisMap (f a) :=
  (Computes.of_ptime hf hι hι).inPlace (.of_ptime hf hι hι) involutive

end TwoWeak.Programs
