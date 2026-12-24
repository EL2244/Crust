import ThreeXors.Background.Library
import ThreeXors.IndependentFactors.ShallowCircuit.LabelAndFunctionCircuits
import ThreeXors.IndependentFactors.ShallowCircuit.PrescribedCircuitShape

/-! # Circuit pairs of a fixed shape

The noise depends on the shape of the circuit pair in the reduction, but must not depend on its gates (Section 29.3). So
both circuits are padded to a shape that is determined by a few numbers, as in Definition 16.12. This file shows that
the shape is computable and bounds its size. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Split
open Filter Finset Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.IndependentFactors.Pass Unif

/-- The circuit pair formed by a circuit for the labels, with v public and v hidden bits, and a circuit `pad` for the
weak pseudorandom function, with keys and points of κ bits. Both have depth d, and their first wires are their outputs.
A label holds R keys. -/
def paddedPair (R : ℕ) {κ v w : ℕ} (d : ℕ) (hκ : 0 < κ) (hv : 0 < v)
    (labels : Layered (Fin v) (Fin v) (Fin (v * (R * κ + 1)))) (pad : Layered (Fin κ) (Fin κ) (Fin (w + κ))) :
    Circuits R :=
  ⟨κ, κ, v, v, _, _, d, d, labels, firstWires (Nat.mul_le_mul_left _ (Nat.le_succ _)), ⟨0, hv⟩, pad,
    ⟨0, Nat.add_pos_right _ hκ⟩⟩

/-- If both circuits read their inputs cyclically, the shape of the pair is computable from its numbers, whatever the
gates are. -/
theorem uCircuits_padded {α : Type} {e : α → Unif.Tree} {R : ℕ} {κ v w d : α → ℕ} {hκ : ∀ a, 0 < κ a}
    {hv : ∀ a, 0 < v a} {labels : ∀ a, Layered (Fin (v a)) (Fin (v a)) (Fin (v a * (R * κ a + 1)))}
    {pad : ∀ a, Layered (Fin (κ a)) (Fin (κ a)) (Fin (w a + κ a))} (key : PTime e κ) (secret : PTime e v)
    (wires : PTime e w) (depth : PTime e d) (first : ∀ a, (labels a).inp = cyclicInput (hv a))
    (first' : ∀ a, (pad a).inp = cyclicInput (hκ a)) :
    UCircuits e fun a => paddedPair R (d a) (hκ a) (hv a) (labels a) (pad a) := by
  have cyclic {m n : α → ℕ} (pos : ∀ a, 0 < m a) (hm : PTime e m) (hn : PTime e n) :
      PTime e fun a => cyclicInput (w := n a) (pos a) := .lam (.fin hn) (PTime.modNat .var hm.weaken)
  have all : PTime e fun a => v a * (R * κ a + 1) := by ptime
  refine ⟨key, key, secret, secret, all, wires.addNat key, depth, depth, (cyclic hv secret all).congr first, ?_,
    PTime.const (0 : ℕ), (cyclic hκ key (wires.addNat key)).congr first', PTime.const (0 : ℕ)⟩
  refine .lam (.fin secret) (.lam (.prod (.const (Fin R)) (.fin key.weaken)) ?_)
  change PTime _ fun q : Σ q : Σ a, Fin (v a), Fin R × Fin (κ q.1) => q.2.2.1 + κ q.1.1 * q.2.1 + R * κ q.1.1 * q.1.2
  ptime

/-- With G hidden bits, the public bits, inputs, wires and depths of a padded pair add up to at most G², as at the end
of Proposition 16.14. -/
theorem size_le {R κ w d G : ℕ} (pos : 0 < G) (h : (R + 3) * κ + w + 2 * d + 5 ≤ G) :
    κ + κ + G + G + G * (R * κ + 1) + (w + κ) + (d + d + 2) ≤ G ^ 2 :=
  le_trans (by nlinarith [Nat.zero_le κ, Nat.zero_le w, Nat.zero_le d])
    ((Nat.mul_le_mul_left G h).trans_eq (sq G).symm)

/-- A circuit with r + v inputs and B wires for each of its v O label bits fits into the G (O + 1) wires of the padded
circuit. -/
theorem wires_le {r v A B B' G O : ℕ} (size : r + v ≤ A) (sq : B ≤ B') (room : A * B' ≤ G) (one : 0 < B') :
    r + v + v * O * B ≤ G * (O + 1) := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right O (show v ≤ A by omega)) sq
  have h2 := Nat.mul_le_mul_right O room
  have h3 := Nat.le_mul_of_pos_right A one
  rw [mul_right_comm] at h2
  rw [mul_add, mul_one]
  omega

/-- The hypothesis of `size_le` holds if the number G of hidden bits is large compared with the length H of a key and
with the depth d. -/
theorem keys_le {R H G d : ℕ} (a : H * 2 ^ (R + 6) ≤ G) (b : 4 * d + 10 ≤ G) : (R + 3) * H + 2 * H + 2 * d + 5 ≤ G := by
  have c : (R + 5) * 2 ≤ 2 ^ (R + 6) := by
    have := Nat.lt_two_pow_self (n := R)
    rw [pow_add]
    omega
  have := (Nat.mul_le_mul_left H c).trans a
  rw [show H * ((R + 5) * 2) = 2 * ((R + 3) * H + 2 * H) by ring] at this
  omega

end Pke.Split
