import EKEM.Machine.Qubits
import EKEM.Machine.Samples

/-! # Straight-line computations in superposition

Each step is computed into blank qubits, and is undone after the result has been added to the answer register. -/

noncomputable section
namespace EKEM.Machine
open Matrix Shared.Quantum Function Finset
open Complexity (F2 Bits Idx bit len)

variable {P X Array Qubit ι α : Type} [Fintype Qubit] [DecidableEq Qubit] [Bits α] {a b t u : ℕ}

/-- The bit `v` is a constant, or is on a qubit outside `N`. -/
def Visible (N : Set Qubit) (f : P → Qubit → Bool) (v : P → Bool) : Prop :=
  (∃ c, ∀ p, v p = c) ∨ ∃ q, q ∉ N ∧ ∀ p, v p = f p q

omit [Fintype Qubit] [DecidableEq Qubit] in
theorem Visible.mono {N N' : Set Qubit} {f f' : P → Qubit → Bool} {v : P → Bool} (h : Visible N f v) (sub : N' ⊆ N)
    (same : ∀ p, ∀ q ∉ N, f' p q = f p q) : Visible N' f' v :=
  h.imp_right fun ⟨q, hq, eq⟩ => ⟨q, fun mem => hq (sub mem), fun p => (eq p).trans (same p q hq).symm⟩

/-- The bits `answer` are to be added to the qubits `target`. -/
structure Goal (P X Array Qubit : Type) (b : ℕ) where
  sit : P → X
  hash : X → Hash
  mem : P → Memory Array
  target : Fin b ↪ Qubit
  answer : P → Fin b → Bool

namespace Goal
variable (G : Goal P X Array Qubit b) {S S' : Set (X → F2)}

abbrev Takes := Machine.Takes (Qubit := Qubit) (fun p => G.hash (G.sit p)) G.mem

def Shows (S : Set (X → F2)) (N : Set Qubit) (f : P → Qubit → Bool) : Prop :=
  ∀ w ∈ S, Visible N f fun p => F2.toBool (w (G.sit p))

/-- Given the bits `S` and `u` blank qubits, the goal is reached in `2 u + b` steps, and nothing else changes. -/
def Within (S : Set (X → F2)) (u : ℕ) : Prop :=
  ∀ (blank : Finset Qubit) (f : P → Qubit → Bool), u ≤ #blank → (∀ j, G.target j ∉ blank) →
    (∀ p, ∀ q ∈ blank, f p q = false) → G.Shows S (blank ∪ Set.range G.target) f →
      G.Takes (2 * u + b) f fun p => xorInto G.target (G.answer p) (f p)

def Leads (t : ℕ) (S S' : Set (X → F2)) : Prop := S ⊆ S' ∧ ∀ u, G.Within S' u → G.Within S (t + u)

theorem Within.mono {G : Goal P X Array Qubit b} (h : G.Within S t) (le : t ≤ u) : G.Within S u :=
  fun blank f room apart zero shows => (h blank f (le.trans room) apart zero shows).cast (by omega) fun _ => rfl

/-- Compute new bits, reach the goal with them, and uncompute them. -/
theorem leads [Fintype ι] (new : ι → X → F2) (few : Fintype.card ι ≤ t)
    (compute : ∀ (e : ι ↪ Qubit) f, (∀ p i, f p (e i) = false) → G.Shows S (Set.range e) f →
      G.Takes t f fun p => overwrite e (fun i => F2.toBool (new i (G.sit p))) (f p)) :
    G.Leads t S (S ∪ Set.range new) := by
  refine ⟨Set.subset_union_left, fun u rest blank f room apart zero shows => ?_⟩
  obtain ⟨e₀⟩ : Nonempty (ι ↪ blank) := Embedding.nonempty_of_card_le (by simp; omega)
  let e : ι ↪ Qubit := e₀.trans (.subtype _)
  have inside : Set.range e ⊆ blank ∪ Set.range G.target := Set.range_subset_iff.2 fun i => .inl (e₀ i).2
  have ne (j i) : G.target j ≠ e i := fun eq => apart j (eq ▸ (e₀ i).2)
  have forth := compute e f (fun p i => zero p _ (e₀ i).2) fun w hw => (shows w hw).mono inside fun _ _ _ => rfl
  have back := compute e (fun p => xorInto G.target (G.answer p) (f p))
    (fun p i => (xorInto_of_notMem fun ⟨j, eq⟩ => ne j i eq).trans (zero p _ (e₀ i).2))
    fun w hw => (shows w hw).mono inside fun _ _ hq => xorInto_of_notMem fun h => hq (.inr h)
  have middle := rest (blank \ univ.map e) (fun p => overwrite e (fun i => F2.toBool (new i (G.sit p))) (f p))
    (le_trans (by simp; omega) (le_card_sdiff ..)) (fun j h => apart j (mem_sdiff.1 h).1)
    (fun p q hq => (overwrite_of_notMem _ _ _ (by simpa using (mem_sdiff.1 hq).2)).trans
      (zero p q (mem_sdiff.1 hq).1)) <| by
      rintro w (hw | ⟨i, rfl⟩)
      · exact (shows w hw).mono (Set.union_subset_union_left _ fun _ h => (mem_sdiff.1 h).1)
          fun _ _ hq => overwrite_of_notMem _ _ _ fun h => hq (inside h)
      · exact .inr ⟨e i, by simp [ne], fun p => by simp⟩
  refine ((forth.trans (middle.cast le_rfl fun p => ?_)).trans back.symm).cast (by omega) fun _ => rfl
  have same (y j) : overwrite e y (f p) (G.target j) = f p (G.target j) :=
    overwrite_of_notMem e y (f p) fun ⟨i, eq⟩ => ne j i eq.symm
  simp only [xorInto, same]
  exact overwrite_comm _ _ _ e ne _

theorem carries (tables) : Carries ⟨.reversible, G.hash, tables⟩ id G.Leads where
  refl _ := ⟨le_rfl, fun _ h => h.mono (by omega)⟩
  trans h h' le := ⟨h.1.trans h'.1, fun u rest => (h.2 _ (h'.2 u rest)).mono (by omega)⟩
  keep h := h.1
  stores := nofun
  entry := nofun
  gate _ S v w op hv hw := by
    refine ⟨_, G.leads (fun (_ : Unit) x => op (v x) (w x)) (by simp) fun e f zero shows => ?_, .inr ⟨(), rfl⟩⟩
    have read {w} (hw : w ∈ S) : Readable f (e ()) fun p => F2.toBool (w (G.sit p)) :=
      (shows w hw).imp_right fun ⟨q, hq, eq⟩ => ⟨q, fun h => hq ⟨(), h.symm⟩, eq⟩
    refine (Takes.of_gates (.compute (fun a b => F2.toBool (op (F2.ofBool a) (F2.ofBool b))) (read hv) (read hw)
      (zero · ()))).cast (by omega) fun p => (eq_overwrite_iff ..).2 ⟨fun q hq => ?_, funext fun _ => by simp⟩
    exact update_of_ne (fun h => hq ⟨(), h.symm⟩) ..
  query {S a q} b ha hb hq := by
    let answer (x : X) (j : Fin b) := G.hash x (.ofFn (q x)) j
    refine ⟨_, G.leads (fun i x => F2.ofBool (Sum.elim (q x) (answer x) i)) (by simp [hashCost]; omega)
      fun e f zero shows => ?_, wires_subset.2 fun j => .inr ⟨.inr j.1, rfl⟩⟩
    have copy := ReversiblyTakes.copy (f := f) (.trans .inl e) (fun p => q (G.sit p)) fun i => by
      simpa only [Visible, toBool_bit] using
        (shows (fun x => bit (α := Bool) () (q x i))
          (hq ⟨⟨i, ()⟩, rfl⟩)).mono (N' := Set.range (Embedding.trans .inl e))
          (fun _ ⟨_, eq⟩ => ⟨_, eq⟩) fun _ _ _ => rfl
    refine ((Takes.of_gates copy).trans (.query e ha hb)).cast (by simp [hashCost]) fun p => ?_
    have left (i) : xorInto (.trans .inl e) (q (G.sit p)) (f p) (e (.inl i)) = q (G.sit p) i :=
      (xorInto_apply (e := .trans .inl e) i).trans (by simp [zero])
    change answered e _ (xorInto (.trans .inl e) (q (G.sit p)) (f p)) = _
    refine (eq_overwrite_iff ..).2 ⟨fun i hi => ?_, funext ?_⟩
    · rw [answered, xorInto_of_notMem, xorInto_of_notMem]
      exacts [fun ⟨j, eq⟩ => hi ⟨.inl j, eq⟩, fun ⟨j, eq⟩ => hi ⟨.inr j, eq⟩]
    · rintro (i | j)
      · simp [answered_inl, left]
      · have right : xorInto (.trans .inl e) (q (G.sit p)) (f p) (e (.inr j)) = f p (e (.inr j)) :=
          xorInto_of_notMem fun ⟨_, eq⟩ => Sum.inl_ne_inr (e.injective eq)
        simp [answered_inr, left, right, zero, answer]

end Goal

/-- A reversible computation answers a query in superposition. It reads `u` from classical memory, and borrows blank
qubits. -/
theorem _root_.EKEM.Computes.applies {hash : X → Hash} {u : X → α} {v : X → (Fin a → Bool) → Fin b → Bool} {tables}
    (h : Computes ⟨.reversible, fun p : X × (Fin a → Bool) => hash p.1, tables⟩ (wires fun p => (u p.1, p.2))
      (fun p => v p.1 p.2) t)
    (src : Idx α → Cell Array) (w : Fin a ⊕ Fin b ↪ Qubit) (blank : Finset Qubit) (room : 2 * len α + t ≤ #blank)
    (apart : ∀ i, w i ∉ blank) :
    ∃ U, Applies (2 * (2 * len α + t) + b) U ∧ ∀ x M ψ, Keeps src (u x) M → Clean blank ψ →
      U (hash x) M *ᵥ ψ = basisMap (answered w (v x)) *ᵥ ψ := by
  let P := {p : X × Memory Array × (Qubit → Bool) // Keeps src (u p.1) p.2.1 ∧ ∀ q ∈ blank, p.2.2 q = false}
  let question (p : P) (i : Fin a) := p.1.2.2 (w (.inl i))
  let G : Goal P (X × (Fin a → Bool)) Array Qubit b :=
    ⟨fun p => (p.1.1, question p), fun p => hash p.1, fun p => p.1.2.1, .trans .inr w, fun p => v p.1.1 (question p)⟩
  let S₀ : Set (X × (Fin a → Bool) → F2) := wires Prod.snd ∪ Set.range fun c _ => c
  have C := G.carries tables
  have load (I : Finset (Idx α)) : ∃ S, G.Leads (2 * #I) S₀ S ∧ ∀ j ∈ I, (fun p => bit j (u p.1)) ∈ S := by
    classical
    induction I using Finset.induction_on with
    | empty => exact ⟨S₀, C.refl _, by simp⟩
    | insert j I hj ih =>
      obtain ⟨S, first, old⟩ := ih
      refine ⟨_, C.trans first (G.leads (t := 2) (fun (_ : Unit) p => bit j (u p.1)) (by simp) fun e f zero _ => ?_)
        (by rw [card_insert_of_notMem hj]; omega),
          (forall_mem_insert ..).2 ⟨.inr ⟨(), rfl⟩, fun k hk => .inl (old k hk)⟩⟩
      exact (Takes.of_involutive (.notIf (src j) (e ())) fun _ _ => involutive_flipIf _ _).cast le_rfl fun p =>
        (eq_overwrite_iff ..).2 ⟨fun q hq => update_of_ne (fun h => hq ⟨(), h.symm⟩) ..,
          funext fun _ => by simp [flipIf, zero, G, p.2.1 j]⟩
  obtain ⟨S₁, first, given⟩ := load univ
  obtain ⟨S₂, second, result⟩ := C.computes (m := S₁) h
    (wires_subset.2 (Sum.rec (fun j => given j (mem_univ j)) fun j => first.1 (.inl ⟨j, rfl⟩)))
    fun c => first.1 (.inr ⟨c, rfl⟩)
  have last : G.Within S₂ 0 := fun blank f _ _ _ shows =>
    (Takes.of_gates (.copy G.target G.answer fun j => by
      simpa only [Visible, toBool_bit] using (shows (fun p => bit (α := Bool) () (v p.1 p.2 j))
        (result ⟨⟨j, ()⟩, rfl⟩)).mono Set.subset_union_right fun _ _ _ => rfl)).cast (by simp) fun _ => rfl
  obtain ⟨U, _, applies, _, takes⟩ := ((first.2 _ (second.2 _ last)).mono (u := 2 * len α + t)
    (by simp [Complexity.card_idx])) blank (fun p => p.1.2.2) room (fun _ => apart _) (fun p => p.2.2) <| by
      rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
      · exact .inr ⟨w (.inl j.1), by simp [apart, G], fun _ => toBool_bit () _⟩
      · exact .inl ⟨_, fun _ => rfl⟩
  refine ⟨U, applies, fun x M ψ kept clean => funext fun y => sum_congr rfl fun z _ => ?_⟩
  by_cases dirty : ∃ q ∈ blank, z q = true
  · obtain ⟨q, hq, one⟩ := dirty
    simp [clean z q hq one]
  · have := congrFun (takes ⟨(x, M, z), kept, by simpa using dirty⟩).1 y
    rw [mulVec_ket, ket_apply] at this
    exact congrArg (· * ψ z) this

end EKEM.Machine
