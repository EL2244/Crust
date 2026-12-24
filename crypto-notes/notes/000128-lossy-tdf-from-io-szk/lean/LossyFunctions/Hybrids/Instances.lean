import LossyFunctions.Hybrids.Tactic
import Shared.Cryptography.ZeroKnowledge.Circuits
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Calculus.Parse

/-!
# Instances as inputs of circuits
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

universe w
variable {α : Type} [Coded α] {β : Type w} {e : β → Tree}

theorem input_inj {s : ℕ} {a b : α} (ha : codeLength a ≤ s) (hb : codeLength b ≤ s) (h : input s a = input s b) : a = b :=
  paddedCode_inj ha hb h

/-- There are at most `2 ^ s` instances of size at most `s`. -/
theorem exists_instances (α : Type) [Coded α] (s : ℕ) : ∃ S : Finset α, S.card ≤ 2 ^ s ∧ ∀ a, a ∈ S ↔ codeLength a ≤ s := by
  classical
  have inj : Injective fun a : {a : α // codeLength a ≤ s} => input s a.1 := fun a b h => Subtype.ext (input_inj a.2 b.2 h)
  let _ := @Fintype.ofFinite _ (Finite.of_injective _ inj)
  exact ⟨Finset.univ.image fun a : {a : α // codeLength a ≤ s} => a.1,
    Finset.card_image_le.trans ((Fintype.card_le_of_injective _ inj).trans (by simp)), by simp⟩

/-- A polynomial-time function, as a subroutine for the tactic `ptime`. -/
theorem called {γ : Type} [Coded γ] {f : α → γ} (h : PTime enc f) ⦃β : Type⦄ ⦃e : β → Tree⦄ ⦃a : β → α⦄ (ha : PTime e a) :
    PTime e fun b => f (a b) := h.pull a ha

@[ptime] theorem ptime_fit {n m : β → ℕ} {x : ∀ b, Str (n b)} (hn : PTime e n) (hm : PTime e m) (hx : PTime e x) :
    PTime e fun b => fit (m b) (x b) := by
  unfold fit
  ptime

@[ptime] theorem ptime_input {s : β → ℕ} {a : β → α} (hs : PTime e s) (ha : PTime e a) : PTime e fun b => input (s b) (a b) := by
  unfold input
  ptime

/-- An instance can be read back from its padded code. -/
theorem ptime_of_input {s : β → ℕ} {a : β → α} (hs : PTime e s) (h : PTime e fun b => input (s b) (a b))
    (short : ∀ b, codeLength (a b) ≤ s b) : PTime e a := by
  obtain ⟨z, hz, z_eq⟩ : ∃ z : ∀ b, Str (s b), PTime e z ∧ ∀ b, z b = input (s b) (a b) := ⟨_, h, fun _ => rfl⟩
  have word : PTime e fun b => List.ofFn fun j => decide (z b j = 1) := by ptime
  refine (PTree.parse word).fst.congr fun b => ?_
  have : (List.ofFn fun j => decide (z b j = 1)).take (codeLength (a b)) = (enc (a b)).word :=
    List.ext_getElem (by rw [List.length_take, List.length_ofFn, min_eq_left (short b)]; rfl) fun j _ lt => by
      simp [z_eq, input, encode, lt]
  rw [← List.take_append_drop (codeLength (a b)) (List.ofFn _), this, Tree.parse_word_append]
  rfl

/-- A polynomial-time algorithm on instances gives a polynomial-time algorithm on all padded codes. -/
theorem exists_on_inputs {u m l : β → ℕ} {f : ∀ b, α → Str (m b) → Str (l b)} (hu : PTime e u) (hm : PTime e m) (hl : PTime e l)
    (hf : PTime (ext e fun b => α × Str (m b)) fun p => f p.1 p.2.1 p.2.2) :
    ∃ U : ∀ b, Str (u b) × Str (m b) → Str (l b), (PTime (ext e fun b => Str (u b) × Str (m b)) fun p => U p.1 p.2) ∧
      ∀ b a x, codeLength a ≤ u b → U b (input (u b) a, x) = f b a x := by
  let X (b) := {a : α // codeLength a ≤ u b} × Str (m b)
  let val (b) (p : X b) : Fin (u b) ⊕ Fin (m b) → F2 := Sum.elim (input (u b) p.1.1) p.2
  have parts : PTime (ext e fun b => Fin (u b) ⊕ Fin (m b) → F2) fun p =>
      (u p.1, (fun j => p.2 (.inl j) : Str (u p.1)), (fun j => p.2 (.inr j) : Str (m p.1))) := by ptime
  have self : PTree (fun p : Σ b, X b => .node (e p.1) (enc (val p.1 p.2))) fun p => .node (e p.1) (enc (val p.1 p.2)) := PTree.self
  have parts := parts.pull (fun p : Σ b, X b => ⟨p.1, val p.1 p.2⟩) self
  have instance_ := ptime_of_input (s := fun p : Σ b, X b => u p.1) (a := fun p => p.2.1.1) (PTree.fst parts)
    (PTree.snd parts).fst fun p => p.2.1.2
  obtain ⟨size, C, hC, run⟩ := PTime.exists_uGates_on (e := e) (val := val) (f := fun b (p : X b) => f b p.1.1 p.2)
    (hf.pull (fun p : Σ b, X b => ⟨p.1, p.2.1.1, p.2.2⟩) (self.fst.node (PTree.node instance_ (PTree.snd parts).snd)))
    (by ptime) (by ptime)
  have hC := hC.ptime (by ptime)
  exact ⟨fun b p => (C b).run (Sum.elim p.1 p.2), by ptime, fun b a x short => run b (⟨a, short⟩, x)⟩

variable [Regime] {s : Scale}

theorem Poly.of_pbound {f : β → ℕ} (h : PBound e f) (b : Index → β) (hb : Poly s fun i => (e (b i)).size) :
    Poly s fun i => f (b i) :=
  h.elim fun c h => ((hb.add (.const 1)).pow c).of_le (.of_forall fun _ => h _)

theorem Poly.size_nat {m : Index → ℕ} (h : Poly s m) : Poly s fun i => (enc (m i)).size := by
  simpa only [size_enc_nat] using ((Poly.const 2).mul h).add (.const 1)

theorem Poly.size_node {a b : Index → Tree} (ha : Poly s fun i => (a i).size) (hb : Poly s fun i => (b i).size) :
    Poly s fun i => (Complexity.Tree.node (a i) (b i)).size :=
  ((ha.add hb).add (.const 1)).of_le (.of_forall fun i => by simp only [Tree.size]; omega)

/-- Polynomial time gives small circuits. -/
theorem Small.of_ptime {X Y : β → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
    [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → Y a} (h : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X)
    (hY : PSpace e Y) (b : Index → β) (hb : Poly s fun i => (e (b i)).size) : Small s fun i => f (b i) := by
  obtain ⟨p, hp, circuit⟩ := PTime.hasCirc h hX hY
  exact ⟨⟨.of_pbound (f := fun b => len (X b)) hX.idx.pbound_card b hb⟩,
    ⟨.of_pbound (f := fun b => len (Y b)) hY.idx.pbound_card b hb⟩, _, .of_pbound hp b hb, .of_forall fun _ => circuit _⟩

end LossyFunctions
