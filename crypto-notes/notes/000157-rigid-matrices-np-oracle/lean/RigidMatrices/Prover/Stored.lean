import RigidMatrices.Prover.BinarySearch
import RigidMatrices.Checking.Substitution

/-!
# Inputs that a Turing machine holds

The input of a verifier is an infinite table of words. A Turing machine need not write that table out. It is enough that
it finds each word in polynomial time, and then it can evaluate the verifier's expression.
-/

noncomputable section

namespace RigidMatrices

open Complexity Pairing Data

variable {α α' Γ : Type} [Context Γ] {e : α → Tree} {e' : α' → Tree} {s : α → Γ} {u v : α → ℕ}

theorem btime_pair (hu : BTime e u) (hv : BTime e v) : BTime e fun a => pair (u a) (v a) := by unfold pair; polytime

theorem btime_left (hu : BTime e u) : BTime e fun a => left (u a) := by
  simp only [left, Nat.unpair, apply_ite Prod.fst]
  polytime

theorem btime_right (hu : BTime e u) : BTime e fun a => right (u a) := by
  simp only [right, Nat.unpair, apply_ite Prod.snd]
  polytime

/-- A Turing machine finds any word of the table `t a`, and a bound on all of them. -/
structure StoredTable (e : α → Tree) (t : α → ℕ → ℕ) : Prop where
  bound : ∃ B : α → ℕ, BTime e B ∧ ∀ a k, t a k ≤ B a
  words : BTime (withNumber e) fun x => t x.1 x.2.val

/-- A Turing machine holds the input `s a`, and has time for matrices of its order. -/
structure Stored (e : α → Tree) (s : α → Γ) : Prop where
  order : PTime e fun a => logOrder (s a)
  small : PBound e fun a => 2 ^ logOrder (s a)
  table : StoredTable e fun a => Data.read (s a)

namespace StoredTable

variable {t t' : α → ℕ → ℕ}

/-- The word at a computed address. -/
theorem word (h : StoredTable e t) (hu : BTime e u) : BTime e fun a => t a (u a) :=
  h.words.pull (fun a => ⟨a, ⟨u a⟩⟩) (PTree.self.node hu)

/-- The machine may be given any code from which it computes the old one. -/
theorem pull (h : StoredTable e t) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : StoredTable e' fun a => t (φ a) :=
  have ⟨_, hB, le⟩ := h.bound
  ⟨⟨_, hB.pull φ hφ, fun _ => le _⟩, h.words.pull _ (hφ.ext_map _)⟩

/-- The table of a number. -/
theorem number (hu : BTime e u) : StoredTable e fun a _ => u a := ⟨⟨u, hu, fun _ _ => le_rfl⟩, hu.weaken⟩

/-- The table of a pair. -/
protected theorem pair (h : StoredTable e t) (h' : StoredTable e t') : StoredTable e fun a k => pair (t a k) (t' a k) :=
  have ⟨B, hB, le⟩ := h.bound
  have ⟨B', hB', le'⟩ := h'.bound
  have bound : BTime e fun a => pairBound (B a) (B' a) := by unfold pairBound; polytime
  ⟨⟨_, bound, fun a k => pair_le_pairBound (le a k) (le' a k)⟩, btime_pair h.words h'.words⟩

/-- The table of the first component of a pair. -/
theorem lefts (h : StoredTable e t) : StoredTable e fun a k => left (t a k) :=
  have ⟨B, hB, le⟩ := h.bound
  ⟨⟨B, hB, fun a k => (Nat.unpair_left_le _).trans (le a k)⟩, btime_left h.words⟩

/-- The table of the binary digits of a number. -/
theorem digits (hu : BTime e u) : StoredTable e fun a k => ((u a).testBit k).toNat := by
  obtain ⟨l, hl, lt⟩ := hu.exists_length
  have address : PTime (withNumber e) fun x => min x.2.val (l x.1) := .minBinary (.val .var) hl.weaken
  refine ⟨⟨_, .const 1, fun _ _ => Bool.toNat_le _⟩,
    (BTime.cond (hu.weaken.testBit address) (.const 1) (.const 0)).congr fun ⟨a, ⟨k⟩⟩ => ?_⟩
  have high {k : ℕ} (le : l a ≤ k) : (u a).testBit k = false :=
    Nat.testBit_lt_two_pow ((lt a).trans_le (Nat.pow_le_pow_right Nat.two_pos le))
  rcases le_total k (l a) with le | le
  · simp only [min_eq_left le, Bool.toNat]
  · simp [min_eq_right le, high le, high le_rfl]

end StoredTable

namespace Stored

/-- The machine may be given any code from which it computes the old one. -/
theorem pull (h : Stored e s) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Stored e' fun a => s (φ a) :=
  ⟨h.order.pull φ hφ, h.small.pull φ hφ, h.table.pull φ hφ⟩

/-- More data are added to the input. -/
theorem extend {D : Type} [Data D] {x : α → D} (h : Stored e s) (hx : StoredTable e fun a => Data.read (x a)) :
    Stored e fun a => (s a, x a) :=
  ⟨h.order, h.small, h.table.pair hx⟩

/-- A tame bound can be written down in binary. -/
theorem tame (h : Stored e s) {b : ℕ → ℕ → ℕ} (hb : Tame b) (hu : BTime e u) :
    BTime e fun a => b (logOrder (s a)) (u a) := by
  induction hb generalizing u with
  | const n => exact .const n
  | input => exact hu
  | add _ _ ih ih' => exact (ih hu).addNat (ih' hu)
  | mul _ _ ih ih' => exact (ih hu).mulNat (ih' hu)
  | pow c _ ih => exact (ih hu).powNat (by have := h.order; polytime)
  | comp _ _ ih ih' => exact ih (ih' hu)

/-- The machine has time to count beyond any number that is polynomial in the order. -/
theorem exists_bound (h : Stored e s) {n : Γ → ℕ} (small : PolySize n) :
    ∃ N : α → ℕ, PTime e N ∧ ∀ a, n (s a) ≤ N a := by
  obtain ⟨c, le⟩ := small
  have := PTime.powNat (.const 2) h.order h.small
  exact ⟨fun a => (2 * 2 ^ logOrder (s a)) ^ c, by polytime, fun a => (le (s a)).trans_eq (Nat.one_mul _)⟩

/-- An expression is evaluated in polynomial time, with the guess `t a` and at the index `u a`. -/
theorem expression (h : Stored e s) {F : Environment → ℕ} (hF : Expression F) {t : α → ℕ → ℕ} (ht : StoredTable e t)
    (hu : BTime e u) : BTime e fun a => F ⟨logOrder (s a), Data.read (s a), t a, u a⟩ := by
  induction hF with
  | const n => exact .const n
  | logOrder => exact h.order.btime
  | order => exact (BTime.const 2).powNat h.order
  | index => exact hu
  | input _ ih => exact h.table.word ih
  | guess _ ih => exact ht.word ih
  | add _ _ ih ih' => exact ih.addNat ih'
  | sub _ _ ih ih' => exact ih.subNat ih'
  | mul _ _ ih ih' => exact ih.mulNat ih'
  | div _ _ ih ih' => exact ih.divNat ih'
  | sqrt _ ih => exact ih.sqrt

end Stored

end RigidMatrices
