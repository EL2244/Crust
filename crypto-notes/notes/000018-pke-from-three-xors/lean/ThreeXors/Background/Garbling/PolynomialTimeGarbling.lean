import ThreeXors.Background.Garbling.PointAndPermute
import Foundations.PolyTime.Circuit.Gates

/-! # Garbling in polynomial time

The running times of Remark 12.52 for Lemmas 12.38 and 12.40. A circuit that can be written in polynomial time gives a
programmable circuit that is computable in polynomial time (`uNet_net`). It can be garbled and evaluated in polynomial
time, if its gates and outputs can be listed and the one-time pads computed (`ptime_garble`, `ptime_evaluate`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Garble

open Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X X' I Γ Γ' O : α → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (X' a)] [∀ a, Coded (I a)] [∀ a, Coded (Γ a)] [∀ a, Coded (Γ' a)]
  [∀ a, Coded (O a)] {n s : α → ℕ}

/-- The programmable circuit is computable in polynomial time: from a gate one computes its predecessors and its truth
table, and from an output its gate. -/
structure UNet (e : α → Unif.Tree) (N : ∀ a, Net (X a) (I a) (Γ a) (O a)) : Prop where
  left : PTime (ext e Γ) fun p => (N p.1).left p.2
  right : PTime (ext e Γ) fun p => (N p.1).right p.2
  table : PTime (ext e Γ) fun p => (N p.1).table p.2
  out : PTime (ext e O) fun p => (N p.1).out p.2

variable {N : ∀ a, Net (X a) (I a) (Γ a) (O a)}

/-- It is still computable when its input is first computed from another input. -/
theorem UNet.pull (h : UNet e N) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UNet e' fun a => N (φ a) :=
  ⟨h.left.pull _ (hφ.ext_map _), h.right.pull _ (hφ.ext_map _), h.table.pull _ (hφ.ext_map _),
    h.out.pull _ (hφ.ext_map _)⟩

/-- It is still computable after a computable projection of the hidden input. -/
theorem UNet.comap (h : UNet e N) {π : ∀ a, X a → F2 ⊕ X' a} (hπ : PTime (ext e X) fun p => π p.1 p.2) :
    UNet e fun a => (N a).comap (π a) := by
  have table := h.table
  exact ⟨h.left, h.right, by unfold Net.comap; ptime, h.out⟩

/-- It is still computable after a computable renaming of the gates. -/
theorem UNet.rename (h : UNet e N) {f : ∀ a, Γ a → Γ' a} {d : ∀ a, Γ' a → Option (Γ a)} {i₀ i₁ : ∀ a, I a}
    (hf : PTime (ext e Γ) fun p => f p.1 p.2) (hd : PTime (ext e Γ') fun p => d p.1 p.2) (h₀ : PTime e i₀)
    (h₁ : PTime e i₁) : UNet e fun a => (N a).rename (f a) (d a) (i₀ a) (i₁ a) := by
  obtain ⟨left, right, table, out⟩ := h
  constructor <;> simp only [Net.rename, Sum.map, Function.comp_def, id] <;> ptime

section Sources
variable {ν : α → Type} [∀ a, Coded (ν a)] {i₀ i₁ l : ∀ a, ν a} {u : ∀ a, (F2 ⊕ ν a) × (F2 ⊕ ν a)}

theorem ptime_first (h₀ : PTime e i₀) (hu : PTime e u) : PTime e fun a => Sources.first (i₀ a) (u a) := by
  unfold Sources.first
  ptime <;> exact .var

variable [∀ a, DecidableEq (ν a)]

theorem ptime_second (h₀ : PTime e i₀) (h₁ : PTime e i₁) (hu : PTime e u) :
    PTime e fun a => Sources.second (i₀ a) (i₁ a) (u a) := by
  unfold Sources.second
  ptime [ptime_first]

theorem ptime_read {x y : α → F2} {v : ∀ a, F2 ⊕ ν a} (hl : PTime e l) (hx : PTime e x) (hy : PTime e y)
    (hv : PTime e v) : PTime e fun a => Sources.read (l a) (x a) (y a) (v a) := by
  unfold Sources.read
  ptime

theorem ptime_node {ok : ∀ a, Fin (s a) → Prop} [∀ a, DecidablePred (ok a)] {w : ∀ a, (X a ⊕ I a) ⊕ F2 ⊕ Fin (s a)}
    (hok : PDec (ext e fun a => Fin (s a)) fun p => ok p.1 p.2) (hw : PTime e w) :
    PTime e fun a => Gates.node (O := O a) (ok a) (w a) := by
  unfold Gates.node
  ptime

theorem ptime_sources {C : ∀ a, Gates (X a ⊕ I a) (O a) (s a)} (h : UGates e C) :
    PTime (ext e fun a => X a ⊕ Fin (s a) ⊕ O a) fun p => (C p.1).sources p.2 := by
  obtain ⟨-, -, left, right, out⟩ := h
  unfold Gates.sources
  ptime [ptime_node]
end Sources

/-- The programmable circuit of Lemma 12.38(a) is computable if the circuit can be written in polynomial time. -/
theorem uNet_net [∀ a, DecidableEq (X a)] [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (O a)]
    {C : ∀ a, Gates (X a ⊕ I a) (O a) (s a)} (h : UGates e C) {i₀ i₁ : ∀ a, I a} (h₀ : PTime e i₀) (h₁ : PTime e i₁) :
    UNet e fun a => (C a).net (i₀ a) (i₁ a) := by
  have sources := ptime_sources h
  have op := h.op
  constructor <;> unfold Gates.net <;> ptime [ptime_first, ptime_second, ptime_read]

/-- A single row is computable from two pads and the coins of three nodes. The gates need not be listed for this, so
there may be exponentially many. -/
theorem ptime_row {pad : ∀ a, V (n a) → Row (Γ a) × F2 → Label (n a)} {ω : ∀ a, Γ a → F2 × (F2 → V (n a))}
    {T : ∀ a, I a → F2 → Row (Γ a) × F2 → Label (n a)} {l r : ∀ a, I a ⊕ Γ a} {θ : α → F2 → F2 → F2}
    {ρ : ∀ a, Row (Γ a)} (hn : PTime e n)
    (hpad : PTime (ext e fun a => V (n a) × Row (Γ a) × F2) fun p => pad p.1 p.2.1 p.2.2)
    (hω : PTime (ext e Γ) fun p => ω p.1 p.2)
    (hT : PTime (ext e fun a => I a × F2 × Row (Γ a) × F2) fun p => T p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hl : PTime e l) (hr : PTime e r) (hθ : PTime e θ) (hρ : PTime e ρ) :
    PTime e fun a => row (pad a) (ω a) (T a) (l a) (r a) (θ a) (ρ a) := by
  unfold row
  ptime

variable [∀ a, Finite (X a)] [∀ a, Finite (I a)] [∀ a, Fintype (Γ a)] [∀ a, Finite (O a)]
  {pad : ∀ a, V (n a) → Pads (n a) (Γ a)} (h : UNet e N) (hn : PTime e n) (hΓ : Listed e Γ) (hO : Listed e O)
  (hpad : PTime (ext e fun a => V (n a) × Row (Γ a) × F2) fun p => pad p.1 p.2.1 p.2.2)
include h hn hΓ hO hpad

/-- The whole garbling is computable in polynomial time from the coins, the hidden input and the pads of the public
inputs. -/
theorem ptime_garble :
    PTime (ext e fun a => Coins (n a) (Γ a) × (X a → F2) × (I a → F2 → Pads (n a) (Γ a))) fun p =>
      garble (pad p.1) (N p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  cases h
  unfold garble
  refine .pair (.lam (by ptime) (ptime_row ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)) ?_ <;> ptime

omit [∀ a, Finite (X a)] in
/-- A garbling can be evaluated in polynomial time. -/
theorem ptime_evaluate :
    PTime (ext e fun a => (I a → F2) × (I a → Pads (n a) (Γ a)) × Garbled (n a) (Γ a) (O a)) fun p =>
      evaluate (pad p.1) (N p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  cases h
  unfold evaluate activePad activeRow
  ptime

end Pke.Garble
