import Foundations.Circuit.Xor
import Foundations.PolyTime.Calculus.Algebra

/-! Polynomial-time computation of the coefficients of XORs of wires. -/

noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u} {e : α → Tree} {W W' I J G G' : α → Type} [∀ a, Coded (W a)] [∀ a, Coded (W' a)]
  [∀ a, Coded (I a)] [∀ a, Coded (J a)] [∀ a, Coded (G a)] [∀ a, Coded (G' a)]

@[ptime] theorem PTime.substXor [∀ a, Fintype (W a)] [∀ a, Finite (W' a)] {M : ∀ a, W a → W' a → F2}
    {c : ∀ a, W a → F2} (hW : Listed e W') (hM : PTime e M) (hc : PTime e c) :
    PTime e fun a => substXor (M a) (c a) := by
  have := hc.listed
  have : PTime e fun a w' => ∑ w, c a w * M a w w' := by ptime
  exact this.congr fun a => funext fun w' => by simp [Pke.substXor]

@[ptime] theorem PTime.pushXor [∀ a, Fintype (I a)] [∀ a, Fintype (G a)] [∀ a, Finite (G' a)] {ι : ∀ a, G a → G' a}
    {c : ∀ a, I a ⊕ G a → F2} (hI : Listed e I) (hG : Listed e G') (hι : PTime (ext e G) fun p => ι p.1 p.2)
    (hc : PTime e c) : PTime e fun a => pushXor (ι a) (c a) := by
  have := hc.listed
  unfold Pke.pushXor
  ptime

@[ptime] theorem PTime.withOne [∀ a, Finite (I a)] [∀ a, Finite (G a)] {out : ∀ a, J a → Option (I a) ⊕ G a → F2}
    {o : ∀ a, Option (J a)} (hI : Listed e I) (hG : Listed e G) (hout : PTime (ext e J) fun p => out p.1 p.2)
    (ho : PTime e o) : PTime e fun a => withOne (out a) (o a) := by
  unfold Pke.withOne
  ptime

end Pke.Unif
