import Vrf.Lattice.Exec.Statement
import Vrf.Lattice.Statement.Streams
/-! # The executable forms return: statements -/
namespace Vrf.Lattice.Exec
open Common

/-- The first n + ⌊n/128⌋ + 64 tries of Uniform(M) from `start` on give n draws. -/
def Lasts {L : ℕ} (s : Stream L) (start M n : ℕ) : Prop := n ≤ (((tries s start M).take (n + n / 128 + 64)).filter (· < M)).length
/-- So do the streams of A_3 to A_6, and that of A_7 after the six layers `head`. The other moduli are powers of two. -/
def Matrices (P : Params) (g : Bytes → P.Stream) (head : Bytes) : Prop :=
  (∀ i ∈ [3, 4, 5], Lasts (g (xofIn P 0 [i])) 0 P.q (256 * P.n2 * P.n2 * 4)) ∧ Lasts (g (xofIn P 0 [6])) 0 P.q (256 * P.n2 * P.n6 * P.r6) ∧
  Lasts (g (xofIn P 2 head)) 0 P.q (256 * P.n6 * P.bind * 1)
/-- On a hash that returns the bytes asked, Evaluate and Prove always return. KeyGen and Verify return if the streams that they read last. -/
def Returns : Prop := ∀ P ∈ [cat1, cat3, cat5, tight], ∀ H g, Serves P H g → (∀ x n, (H x n).size = n) →
  (∀ seed k', fixed g (Lattice.expandSeed P seed) = .pure k' → Matrices P g k'.K.bytes →
    Lasts (g (xofIn P 1 (List.ofFn seed))) P.afterWeight 255 (Streams.ternaries P) → (expandSeed P H seed).isSome) ∧
  (∀ (k : Key P) x, (evaluate H k x).isSome) ∧
  (∀ F pk x proof, Matrices P g (pk.take (P.offset 6)) → (verify P H F pk x proof).isSome) ∧
  ∀ T rule (k : Key P) x rnd, (prove H T rule k x rnd).isSome
/-- A uniform stream lasts but for 2^-200, at each use of Uniform(M). -/
def Lasting : Prop := ∀ P ∈ [cat1, cat3, cat5, tight], ∀ u ∈ Streams.uses P,
  (unif P.Stream).toOuterMeasure {s | ¬ Lasts s u.1 u.2.1 u.2.2} ≤ 2⁻¹ ^ 200
end Vrf.Lattice.Exec
