import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Calculus.Pull
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# A way to build explicit circuits

Explicit circuits are awkward to glue together, because their gates are numbered in order. So we build *networks*: gates
with any names, wired in any way, that all fire at each tick of a clock. A network has depth `d` if its output is right
`d` ticks after its inputs are, whatever state it started in. Networks are glued by putting them side by side, and
`Circuits.Unrolling` turns the finished network into a circuit.

`Shallow e B w f d` says that networks written down in polynomial time compute `f` from the wires `w` in depth `O(d)`. As
in the library's calculus of polynomial time, everything depends on a parameter `a` with the code `e a`, and `ext e κ`
adds a variable of type `κ` to the parameter. This file has the four constructions from which all other rules follow: one
gate, renaming wires, composition and iteration.
-/

noncomputable section
namespace WeightedVote
open Complexity

/-- The three kinds of gates: AND of at most two arguments, AND of any number, and majority. Negations are free. -/
inductive Basis
  | nc
  | ac
  | tc
deriving DecidableEq

/-- The result of a gate on the given arguments. -/
def Basis.fires : Basis → List Bool → Bool
  | .tc, l => decide (l.length < 2 * l.count true)
  | _, l => l.all id

@[simp] theorem Basis.fires_singleton (B : Basis) (b : Bool) : B.fires [b] = b := by cases B <;> cases b <;> rfl

/-! ## One network -/

section Network
variable {B : Basis} {W W' ι ι' G G' : Type}

/-- The arguments of a gate are wires, each with a flag that says whether it is negated. -/
abbrev Args (W : Type) : Type := List (W × Bool)

/-- The result of a gate when the wires carry the bits `s`. -/
def Basis.gate (B : Basis) (l : Args W) (s : W → Bool) : Bool := B.fires (l.map fun q => q.2 ^^ s q.1)

/-- A gate of a network, copied into a larger one. Inputs are taken from `src`, and gates are renamed by `ψ`. -/
def copyArgs (src : ι → ι' ⊕ G') (ψ : G → G') (l : Args (ι ⊕ G)) : Args (ι' ⊕ G') :=
  l.map fun q => (q.1.elim src fun g => .inr (ψ g), q.2)

/-- `s t` is the state at the tick `t` of the network in which the gate `g` reads `args g`. -/
def IsRun (B : Basis) (args : G → Args (ι ⊕ G)) (s : ℕ → ι ⊕ G → Bool) : Prop :=
  ∀ t g, s (t + 1) (.inr g) = B.gate (args g) (s t)

/-- If the inputs are held at `x`, then after `d` ticks the gate `out` shows `b`. -/
def Settles (B : Basis) (args : G → Args (ι ⊕ G)) (out : G) (x : ι → Prop) (b : Prop) (d : ℕ) : Prop :=
  ∀ s, IsRun B args s → (∀ t i, s t (.inl i) = true ↔ x i) → (s d (.inr out) = true ↔ b)

variable {args : G → Args (ι ⊕ G)} {out : G} {x : ι → Prop} {b : Prop} {d t : ℕ}

theorem Settles.mono (h : Settles B args out x b d) (le : d ≤ t) : Settles B args out x b t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
  exact fun s run held => h (fun t => s (k + t)) (fun t => run (k + t)) fun t => held (k + t)

/-- A copy of a network inside a larger one is right `d` ticks after its inputs are. -/
theorem Settles.inside (h : Settles B args out x b d) {args' : G' → Args (ι' ⊕ G')} {s : ℕ → ι' ⊕ G' → Bool}
    (run : IsRun B args' s) (src : ι → ι' ⊕ G') (ψ : G → G') (copy : ∀ g, args' (ψ g) = copyArgs src ψ (args g)) (t₀ : ℕ)
    (inputs : ∀ t ≥ t₀, ∀ i, s t (src i) = true ↔ x i) (late : t₀ + d ≤ t) : s t (.inr (ψ out)) = true ↔ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ t by omega)
  refine h (fun t u => s (k + t) (u.elim src fun g => .inr (ψ g))) (fun t g => (run (k + t) (ψ g)).trans ?_)
    fun t => inputs (k + t) (by omega)
  simp only [copy, Basis.gate, copyArgs, List.map_map, Function.comp_def]

end Network

/-! ## Families of networks -/

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {B : Basis} {ι κ X Y : α → Type} [∀ a, Coded (ι a)]
  [∀ a, Coded (κ a)]

/-- Networks that are written down in polynomial time compute `f a x` from the wires `w a i x`, in depth `O(d a + 1)`. -/
def Shallow (e : α → Tree) (B : Basis) (w : ∀ a, ι a → X a → Prop) (f : ∀ a, X a → Prop) (d : α → ℕ) : Prop :=
  ∃ (G : α → Type) (_ : ∀ a, Coded (G a)) (_ : ∀ a, Finite (G a)) (args : ∀ a, G a → Args (ι a ⊕ G a)) (out : ∀ a, G a)
    (c : ℕ), Listed e G ∧ (PTime (ext e G) fun p => args p.1 p.2) ∧ PTime e out ∧
      (B = .nc → ∀ a g, (args a g).length ≤ 2) ∧
      ∀ a x, Settles B (args a) (out a) (w a · x) (f a x) (c * (d a + 1))

namespace Shallow
variable {w : ∀ a, ι a → X a → Prop} {f g : ∀ a, X a → Prop} {d d' : α → ℕ}

theorem congr (h : Shallow e B w f d) (same : ∀ a x, g a x ↔ f a x) : Shallow e B w g d :=
  (funext fun a => funext fun x => propext (same a x) : g = f) ▸ h

/-- Depth matters only up to a constant factor. -/
theorem mono (h : Shallow e B w f d) (k : ℕ) (le : ∀ a, d a ≤ k * (d' a + 1)) : Shallow e B w f d' := by
  obtain ⟨G, _, _, args, out, c, hG, hargs, hout, narrow, settles⟩ := h
  refine ⟨G, _, _, args, out, c * (k + 1), hG, hargs, hout, narrow, fun a x => (settles a x).mono ?_⟩
  rw [mul_assoc, add_one_mul k]
  exact Nat.mul_le_mul_left c (by have := le a; omega)

/-- The parameter may be computed from another one. -/
theorem pull (h : Shallow e B w f d) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Shallow e' B (fun a => w (φ a)) (fun a => f (φ a)) fun a => d (φ a) := by
  obtain ⟨G, _, _, args, out, c, hG, hargs, hout, narrow, settles⟩ := h
  exact ⟨fun a => G (φ a), inferInstance, inferInstance, fun a => args (φ a), fun a => out (φ a), c, hG.pull φ hφ,
    hargs.pull _ (hφ.ext_map G), hout.pull φ hφ, fun nc a => narrow nc (φ a), fun a => settles (φ a)⟩

/-- **One gate.** -/
theorem gate (l : ∀ a, Args (ι a)) (hl : PTime e l) (narrow : B = .nc → ∀ a, (l a).length ≤ 2)
    (same : ∀ a x s, (∀ i, s i = true ↔ w a i x) → (f a x ↔ B.gate (l a) s = true)) : Shallow e B w f d := by
  refine ⟨fun _ => Unit, inferInstance, inferInstance, fun a _ => (l a).map fun q => (.inl q.1, q.2), fun _ => (), 1,
    by ptime, by ptime, by ptime, fun nc a _ => by simpa using narrow nc a, fun a x s run held => ?_⟩
  simp only [one_mul, run (d a), Basis.gate, List.map_map, Function.comp_def, same a x _ (held (d a))]

/-- **Renaming wires.** -/
theorem rewire {v : ∀ a, κ a → Y a → Prop} {f : ∀ a, Y a → Prop} (h : Shallow e B v f d) (φ : ∀ a, X a → Y a)
    (src : ∀ a, κ a → ι a) (hsrc : PTime (ext e κ) fun p => src p.1 p.2)
    (same : ∀ a k x, w a (src a k) x ↔ v a k (φ a x)) : Shallow e B w (fun a x => f a (φ a x)) d := by
  obtain ⟨G, _, _, args, out, c, hG, hargs, hout, narrow, settles⟩ := h
  refine ⟨G, _, _, fun a g => copyArgs (fun k => .inl (src a k)) (fun g => g) (args a g), out, c, hG,
    by unfold copyArgs; ptime, hout, fun nc a g => by simpa [copyArgs] using narrow nc a g, fun a x s run held => ?_⟩
  exact (settles a (φ a x)).inside run _ (fun g => g) (fun _ => rfl) 0 (fun t _ k => (held t _).trans (same a k x))
    (by omega)

variable [∀ a, Finite (κ a)]

/-- **Composition.** First compute the values `v`, and then use them as further wires. -/
theorem share {v : ∀ a, κ a → X a → Prop} (hκ : Listed e κ)
    (first : Shallow (ext e κ) B (fun p => w p.1) (fun p => v p.1 p.2) fun p => d p.1)
    (second : Shallow e B (fun a => Sum.elim (w a) (v a)) f d) : Shallow e B w f d := by
  obtain ⟨G, _, _, args, out, c, hG, hargs, hout, narrow, settles⟩ := first
  obtain ⟨G', _, _, args', out', c', hG', hargs', hout', narrow', settles'⟩ := second
  refine ⟨fun a => (Σ k, G ⟨a, k⟩) ⊕ G' a, inferInstance, inferInstance,
    fun a g => g.elim (fun g => copyArgs (fun i => .inl i) (fun g' => .inl ⟨g.1, g'⟩) (args ⟨a, g.1⟩ g.2)) fun g =>
      copyArgs (fun u => u.elim (fun i => .inl i) fun k => .inr (.inl ⟨k, out ⟨a, k⟩⟩)) (fun g => .inr g) (args' a g),
    fun a => .inr (out' a), c + c', .sum (.sigma hκ hG) hG', by unfold copyArgs; ptime, by ptime, ?_,
    fun a x s run held => ?_⟩
  · rintro nc a (g | g)
    · simpa [copyArgs] using narrow nc _ g.2
    · simpa [copyArgs] using narrow' nc a g
  refine (settles' a x).inside run _ (fun g => .inr g) (fun _ => rfl) (c * (d a + 1)) ?_ (add_mul ..).ge
  rintro t late (i | k)
  · exact held t i
  · exact (settles ⟨a, k⟩ x).inside run _ (fun g => .inl ⟨k, g⟩) (fun _ => rfl) 0 (fun t _ => held t)
      (by simpa using late)

/-- **Iteration.** If each layer of values `v` is computed from the one before in depth `d`, then `h` layers take depth
`h d`. -/
theorem iterate (v : ∀ a, ℕ → κ a → X a → Prop) {h : α → ℕ} {k : ∀ a, κ a} (hκ : Listed e κ) (hh : PTime e h)
    (hk : PTime e k) (step : Shallow (ext e fun a => Fin (h a) × κ a) B (fun p => v p.1 p.2.1)
      (fun p => v p.1 (p.2.1 + 1) p.2.2) fun p => d p.1) :
    Shallow e B (fun a => v a 0) (fun a => v a (h a) (k a)) fun a => h a * (d a + 1) := by
  obtain ⟨G, _, _, args, out, c, hG, hargs, hout, narrow, settles⟩ := step
  -- The wire that carries the value `k` of layer `l`. The gate `none` copies the result.
  let wire (a) (l : Fin (h a + 1)) (k : κ a) : κ a ⊕ Option (Σ q, G ⟨a, q⟩) :=
    l.cases (.inl k) fun l => .inr (some ⟨(l, k), out ⟨a, l, k⟩⟩)
  have hwire : PTime (ext (ext e fun a => Fin (h a + 1)) fun p => κ p.1) fun p => wire p.1.1 p.1.2 p.2 :=
    .finCases_var (f := wire) (by simp only [wire, Fin.cases_zero]; ptime) (by simp only [wire, Fin.cases_succ]; ptime)
  have wire_zero (a k) : wire a 0 k = .inl k := rfl
  have wire_succ (a l k) : wire a (Fin.succ l) k = .inr (some ⟨(l, k), out ⟨a, l, k⟩⟩) := rfl
  clear_value wire
  refine ⟨fun a => Option (Σ q, G ⟨a, q⟩), inferInstance, inferInstance,
    fun a g => g.elim [(wire a (Fin.last _) (k a), false)] fun g =>
      copyArgs (wire a g.1.1.castSucc) (fun g' => some ⟨g.1, g'⟩) (args ⟨a, g.1⟩ g.2),
    fun _ => none, c + 1, .option (.sigma (by ptime) hG), by unfold copyArgs; ptime, by ptime, ?_, fun a x => ?_⟩
  · rintro nc a (_ | g)
    · simp
    · simpa [copyArgs] using narrow nc _ g.2
  refine Settles.mono (d := h a * (c * (d a + 1)) + 1) (fun s run held => ?_) (by nlinarith [(h a * (d a + 1)).zero_le])
  have layer (l : Fin (h a + 1)) : ∀ t ≥ l.val * (c * (d a + 1)), ∀ k, s t (wire a l k) = true ↔ v a l k x := by
    induction l using Fin.induction with
    | zero => exact fun t _ k => wire_zero a k ▸ held t k
    | succ l ih =>
      intro t late k
      rw [wire_succ]
      exact (settles ⟨a, l, k⟩ x).inside run _ (fun g => some ⟨(l, k), g⟩) (fun _ => rfl) _ ih
        (by simpa [add_one_mul] using late)
  rw [run]
  simpa [Basis.gate] using layer (Fin.last _) _ le_rfl (k a)

end Shallow
end WeightedVote
