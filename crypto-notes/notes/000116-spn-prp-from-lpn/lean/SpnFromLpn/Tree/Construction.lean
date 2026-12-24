import SpnFromLpn.Tree.AnyShuffle
import SpnFromLpn.Tree.Columns
import SpnFromLpn.WeakPRF

/-!
# The circuits `Ω_d` (Construction 8.8)

Two copies of a smaller circuit are run again and again, and their first deck wires give two streams of bits. A new deck is
cut by inner products of the two streams, and shuffled in between.
-/

noncomputable section
namespace SpnFromLpn
open Complexity Cryptography Filter

/-- The wires of a node: two subtrees, each with the address wires `A` and a deck at its root, and a new deck. -/
abbrev Node (A : Type) : Type := ((A ⊕ Fin 4) ⊕ (A ⊕ Fin 4)) ⊕ Fin 4

/-- The three decks of a node. -/
abbrev Roots : Type := (Fin 4 ⊕ Fin 4) ⊕ Fin 4

variable {A : Type}

/-- The circuit `c` on the left subtree. -/
def onLeft (c : KeyedCircuit (A ⊕ Fin 4)) : KeyedCircuit (Node A) := relabel (fun w => .inl (.inl w)) c

/-- The circuit `c` on the right subtree. -/
def onRight (c : KeyedCircuit (A ⊕ Fin 4)) : KeyedCircuit (Node A) := relabel (fun w => .inl (.inr w)) c

/-- A gadget on the three decks. -/
def onRoots (gadget : KeyedCircuit Roots) : KeyedCircuit (Node A) := relabel (Sum.map (Sum.map .inr .inr) id) gadget

/-- Cut the new deck by the product of the first wires of the other two. -/
def productGate : KeyedGate Roots := ⟨.inl (.inl 0), .inl (.inr 0), .inr 0⟩

/-- The left stream takes one step. Then the right stream takes `n` steps, and the gadget acts after each. -/
def phase (n : ℕ) (c : KeyedCircuit (A ⊕ Fin 4)) (gadget : KeyedCircuit Roots) : KeyedCircuit (Node A) :=
  onLeft c ++ repeated n (onRight c ++ onRoots gadget)

/-- One level of the recursion. The new deck is cut by an inner product of length `N` and then shuffled, `m` times over.
Each subtree then runs once more, so that its final value does not give away the last bit of its stream. -/
def node (n m N : ℕ) (c : KeyedCircuit (A ⊕ Fin 4)) : KeyedCircuit (Node A) :=
  repeated m (repeated N (phase n c [productGate]) ++ phase n c (Decks.anyShuffle _)) ++ onRight c ++ onLeft c

/-! ## The constants -/

namespace Decks

/-- The block of shuffles that `anyShuffle` applies to the new deck. -/
def anyBlock : Law Shuffles := (anyFunction (Fin 4 ⊕ Fin 4)).map fun γ p => γ (Sum.elim p.1 p.2)

/-- After `n` steps, each of the three random walks in the construction is within `2 ^ (-t)` of uniform. -/
structure Mixes (n t : ℕ) : Prop where
  leaf : Close (1 / 2 ^ t) (anyFunction Empty ^ n) (unif _)
  shuffles (I : Type) [Finite I] : Close (Nat.card I / 2 ^ t) (columnStep I anyBlock ^ n) (unif _)
  terms (I : Type) [Finite I] :
    Close (Nat.card I / 2 ^ t) (columnStep I (law keyedProduct) ^ n) (law fun (B : I → _) x => term (B x))

theorem exists_mixingTime : ∃ C, 1 ≤ C ∧ ∀ t, Mixes (C * t) t := by
  have all (γ : Shuffles) : γ ∈ anyBlock.support :=
    Law.mem_support_map.2 ⟨fun x => γ (fun j => x (.inl j), fun j => x (.inr j)), (anyShuffle_spec _).all _, rfl⟩
  obtain ⟨C, pos, leaf, shuffles, terms⟩ := ((eventually_ge_atTop 1).and <| (pow_mixes (anyShuffle_spec Empty).all).and <|
    (shuffles_mix all).and products_mix).exists
  exact ⟨C, pos, fun t => ⟨leaf t, fun I _ => shuffles I t, fun I _ => terms I t⟩⟩

end Decks

/-- The constant `C₁`: this many steps halve the distance from uniform. -/
def mixingTime : ℕ := Decks.exists_mixingTime.choose

theorem mixingTime_pos : 0 < mixingTime := Decks.exists_mixingTime.choose_spec.1

theorem mixes_mixingTime (t : ℕ) : Decks.Mixes (mixingTime * t) t := Decks.exists_mixingTime.choose_spec.2 t

/-- The weak PRF of Theorem 7.1 makes `t ^ cutsExponent` cuts. -/
def cutsExponent : ℕ := (shuffleAndCut_isWeakPRF _ _ _ Decks.isCut_cuts).choose

/-- Theorem 7.1 for 256 decks side by side. Fifteen parities choose a cut, so each cut takes sixteen samples. -/
theorem cutsExponent_spec : ∃ C : ℕ, ∀ t N q S : ℕ, 2 ≤ t → 1 ≤ N →
    (∀ η ε : ℝ, η ≤ 1 / (2 * (16 * t ^ cutsExponent : ℕ)) →
      (lpn N (q * (16 * t ^ cutsExponent)) η).DecisionHard (S + q * (t * N) ^ C) ε →
      WeaklyPseudorandom (shuffleAndCut Decks.cuts N (t ^ cutsExponent)) q S (ε + 2 * q / 2 ^ t)) ∧
    (q * (16 * t ^ cutsExponent) + t ≤ N →
      WeaklyPseudorandom (shuffleAndCut Decks.cuts N (t ^ cutsExponent)) q S (1 / 2 ^ t + 2 * q / 2 ^ t)) := by
  rw [show 16 = Nat.card Decks.Fifteen + 1 by rw [Decks.card_fifteen]]
  exact (shuffleAndCut_isWeakPRF _ _ _ Decks.isCut_cuts).choose_spec

/-! ## The tree -/

/-- The address wires of a tree of height `d`: all the wires of its two subtrees. -/
def Address : ℕ → Type
  | 0 => Empty
  | d + 1 => (Address d ⊕ Fin 4) ⊕ (Address d ⊕ Fin 4)

instance Address.fintype : ∀ d, Fintype (Address d)
  | 0 => inferInstanceAs (Fintype Empty)
  | d + 1 => letI := Address.fintype d; inferInstanceAs (Fintype ((Address d ⊕ Fin 4) ⊕ (Address d ⊕ Fin 4)))

theorem card_address (d : ℕ) : Fintype.card (Address d) + 8 = 8 * 2 ^ d := by
  induction d with
  | zero => rw [← Nat.card_eq_fintype_card]; change Nat.card Empty + 8 = _; simp
  | succ d ih =>
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ((Address d ⊕ Fin 4) ⊕ (Address d ⊕ Fin 4)) + 8 = _
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega

/-- The number of values of the address. -/
def addresses (d : ℕ) : ℕ := 2 ^ Fintype.card (Address d)

theorem card_addresses (d : ℕ) : Nat.card (Address d → F2) = addresses d := by rw [Nat.card_fun, addresses]; simp

theorem addresses_eq (d : ℕ) : addresses d = 2 ^ (8 * 2 ^ d - 8) := by rw [addresses, ← card_address, Nat.add_sub_cancel]

theorem addresses_pos (d : ℕ) : 0 < addresses d := Nat.two_pow_pos _

theorem addresses_le (d : ℕ) : addresses d ≤ 2 ^ (8 * 2 ^ d) :=
  (addresses_eq d).trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le ..))

theorem addresses_mono : Monotone addresses := monotone_nat_of_le_succ fun d => by
  rw [addresses_eq, addresses_eq]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

/-- The length of the inner products above a tree of height `d`. It is the LPN dimension `K`, unless there are so few
columns that shorter vectors already give independent parities. -/
def dimension (K t d : ℕ) : ℕ := min K (addresses d * (16 * t ^ cutsExponent) + t)

/-- The circuit `Ω_d[K, t]`, for LPN in dimension `K` and errors of `2 ^ (-t)`. -/
def tree (K t : ℕ) : ∀ d, KeyedCircuit (Address d ⊕ Fin 4)
  | 0 => repeated (mixingTime * t) (Decks.anyShuffle Empty)
  | d + 1 => node (mixingTime * t) (t ^ cutsExponent) (dimension K t d) (tree K t d)

end SpnFromLpn
