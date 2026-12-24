import ApproximateObfuscation.Background.Attackers
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# A circuit as a network that is updated in rounds

In each round, every wire is recomputed by one gate from two wires of the round before. An input copies itself. After enough
rounds every wire has its value in the circuit, and further rounds change nothing. These further rounds play the part of the
paper's idle gates at the outputs: they give the votes time to work.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-- Each wire has an operation and two wires to apply it to. -/
abbrev Network (W : Type) : Type := W → (F2 → F2 → F2) × W × W

/-- One round, on bits in the clear. -/
def Network.step {W : Type} (N : Network W) (b : W → F2) (w : W) : F2 := (N w).1 (b (N w).2.1) (b (N w).2.2)

/-- The inputs, the two constants and the gates of a circuit. -/
abbrev Wire (n s : ℕ) : Type := Fin n ⊕ F2 ⊕ Fin s

variable {n s : ℕ}

/-- What the gate `g` reads on the wire `w`. A gate that does not precede it counts as zero. -/
def Wire.before (g : Fin s) (w : Wire n s) : Wire n s :=
  w.elim (fun _ => w) fun v => v.elim (fun _ => w) fun g' => if g' < g then w else .inr (.inl 0)

/-- The network of a circuit. -/
def Network.ofGates (D : Gates (Fin n) (Fin n) s) : Network (Wire n s) := fun w =>
  w.elim (fun _ => (fun b _ => b, w, w)) fun v =>
    v.elim (fun c => (fun _ _ => c, w, w)) fun g => (D.op g, Wire.before g (D.left g), Wire.before g (D.right g))

/-- Whatever the other wires start with, the outputs are right after more rounds than there are gates. -/
theorem Network.iterate_ofGates (D : Gates (Fin n) (Fin n) s) (b : Wire n s → F2) {T : ℕ} (hT : s < T) (i : Fin n) :
    (ofGates D).step^[T] b (D.out i) = D.run (fun j => b (.inl j)) i := by
  let x (j : Fin n) := b (.inl j)
  let delay : Wire n s → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun g => g + 2)
  have settled (t : ℕ) : ∀ w, delay w ≤ t → (ofGates D).step^[t] b w = w.elim x (Sum.elim id (D.value x)) := by
    induction t with
    | zero => rintro (j | c | g) h <;> first | rfl | simp [delay] at h
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rintro (j | c | g) h
      · exact ih (.inl j) (Nat.zero_le _)
      · rfl
      have h : g + 2 ≤ t + 1 := h
      have read : ∀ w, (ofGates D).step^[t] b (Wire.before g w) = Gates.read x (D.value x) g w
        | .inl j => ih (.inl j) (Nat.zero_le _)
        | .inr (.inl c) => ih (.inr (.inl c)) (by omega : 1 ≤ t)
        | .inr (.inr g') => by
          simp only [Wire.before, Gates.read, Sum.elim_inr]
          split_ifs with earlier
          exacts [ih _ (by omega : g' + 2 ≤ t), ih _ (by omega : 1 ≤ t)]
      exact (congrArg₂ (D.op g) (read _) (read _)).trans (D.value_eq x g).symm
  refine settled T _ ?_
  rcases D.out i with j | c | g <;> simp only [delay, Sum.elim_inl, Sum.elim_inr] <;> omega

@[ptime] theorem Network.ptime_ofGates {α : Type} {e : α → Tree} {n s : α → ℕ} {D : ∀ a, Gates (Fin (n a)) (Fin (n a)) (s a)}
    (hn : PTime e n) (hs : PTime e s) (hD : PTime e D) : PTime e fun a => ofGates (D a) := by
  unfold ofGates Wire.before
  ptime

end ApproximateObfuscation
