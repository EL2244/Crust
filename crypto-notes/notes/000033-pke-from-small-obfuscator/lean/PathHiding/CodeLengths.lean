import PathHiding.Netlists
import PathHiding.Reductions.Small

/-!
# The length of a circuit's code

Running times are polynomial in the length of a code, and the paper's bounds are polynomial in numbers of gates. The two
agree.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {B n : α → ℕ}

theorem pbound_of_le (le : ∀ a, n a ≤ B a) : PBound (fun a => enc (B a)) n :=
  (show PTime (fun a => enc (B a)) B from PTree.self).pbound.of_le le

/-- A number that is polynomial in a code is small, if the code is polynomial in `B`. -/
theorem exists_atMost (h : PBound e n) (code : PBound (fun a => enc (B a)) fun a => (e a).size) :
    ∃ k, ∀ a, AtMost (B a) k (n a) :=
  let ⟨c, le⟩ := h.pull_of_size id code
  ⟨_, fun a => .of_le (n := (2 * B a + 1 + 1) ^ c) (by simpa only [size_enc_nat, id] using le a) (by small)⟩

theorem psize_generator {G : ∀ a, Netlist (Fin (n a)) (Fin (n a + 1))} (hn : PBound e n)
    (gates : PBound e fun a => (G a).1) : PSize e G :=
  have h : PTime (fun a => enc (n a, (G a).1)) fun a => (n a, (G a).1) := PTree.self
  PBound.pull_of_size (psize_netlist (C := G) (Listed.fin h.fst).bounded (.fin h.fst.succ) h.snd) id
    (hn.size_enc_nat.pair gates.size_enc_nat)

theorem ProgramCircuits.psize {d m : α → ℕ} {P : ∀ a, ProgramCircuits (d a) (m a)} (bound : PBound e fun a => (P a).size) :
    PSize e P := by
  let numbers (a : α) := (m a, (P a).stateLength, (P a).next.1, (P a).out.1)
  have h : PTime (fun a => enc (numbers a)) numbers := PTree.self
  have state := Listed.fin h.snd.fst
  refine PBound.pull_of_size (h.snd.fst.size.pair
    ((psize_netlist (C := fun a => (P a).next) (state.sum (.const Unit)).bounded state h.snd.snd.fst).pair
      (psize_netlist (C := fun a => (P a).out) state.bounded (.fin h.fst) h.snd.snd.snd))) id (?_ : PSize e numbers)
  refine .pair ?_ (.pair ?_ (.pair ?_ ?_)) <;> exact (bound.of_le fun a => by unfold size; omega).size_enc_nat

theorem CircuitObfuscator.le_work {l s : ℕ} (O : CircuitObfuscator l s) :
    l + s + O.coins + O.obfCircuit.1 + O.length ≤ O.work := by
  have := Nat.le_self_pow two_ne_zero (l + s + s)
  unfold work
  omega

theorem CircuitObfuscator.psize {l s : α → ℕ} {O : ∀ a, CircuitObfuscator (l a) (s a)}
    (bound : PBound e fun a => (O a).work + (O a).evalCircuit.1) : PSize e O := by
  let numbers (a : α) := (l a, s a, (O a).coins, (O a).length, (O a).obfCircuit.1, (O a).evalCircuit.1)
  have h : PTime (fun a => enc (numbers a)) numbers := PTree.self
  have hl : PTime _ l := h.fst
  have hs : PTime _ s := h.snd.fst
  have coins : PTime _ fun a => (O a).coins := h.snd.snd.fst
  have length : PTime _ fun a => (O a).length := h.snd.snd.snd.fst
  refine PBound.pull_of_size (coins.size.pair <| length.size.pair <|
    (psize_netlist (C := fun a => (O a).obfCircuit) (by ptime) (.fin length) h.snd.snd.snd.snd.fst).pair
      (psize_netlist (C := fun a => (O a).evalCircuit) (by ptime) (.fin hs) h.snd.snd.snd.snd.snd)) id (?_ : PSize e numbers)
  refine .pair ?_ (.pair ?_ (.pair ?_ (.pair ?_ (.pair ?_ ?_)))) <;>
    exact (bound.of_le fun a => by have := (O a).le_work; omega).size_enc_nat

namespace Primitives
variable {I : α → Primitives}

@[ptime] theorem ptime_N (h : PTime e I) : PTime e fun a => (I a).N := (PTree.fst h).fst
@[ptime] theorem ptime_l (h : PTime e I) : PTime e fun a => (I a).l := (PTree.fst h).snd.fst
@[ptime] theorem ptime_s (h : PTime e I) : PTime e fun a => (I a).s := (PTree.fst h).snd.snd.fst
@[ptime] theorem ptime_G (h : PTime e I) : PTime e fun a => (I a).G := (PTree.fst h).snd.snd.snd.fst
@[ptime] theorem ptime_O (h : PTime e I) : PTime e fun a => (I a).O := (PTree.fst h).snd.snd.snd.snd
theorem ptime_table (h : PTime e I) : PTime e fun a => 2 ^ (I a).l := PTree.snd h

theorem psize (bound : PBound e fun a => (I a).N + (I a).G.1 + 2 ^ (I a).l + (I a).O.work + (I a).O.evalCircuit.1) :
    PSize e I := by
  show PSize e fun a => (((I a).N, (I a).l, (I a).s, (I a).G, (I a).O), 2 ^ (I a).l)
  refine .pair (.pair (bound.of_le ?_).size_enc_nat <| .pair (bound.of_le ?_).size_enc_nat <|
    .pair (bound.of_le ?_).size_enc_nat <| .pair (psize_generator (bound.of_le ?_) (bound.of_le ?_))
      (CircuitObfuscator.psize (bound.of_le ?_))) (bound.of_le ?_).size_enc_nat <;>
    exact fun a => by have := (I a).O.le_work; have := Nat.two_pow_pos (I a).l; omega

/-- The paper's `B`. It bounds sizes and losses. -/
def bound (I : Primitives) (k : ℕ) : ℕ := (2 ^ I.l + I.O.evalCircuit.1) ^ k

theorem bound_mono (I : Primitives) {j k : ℕ} (le : j ≤ k) : I.bound j ≤ I.bound k :=
  Nat.pow_le_pow_right (Nat.add_pos_left (Nat.two_pow_pos _) _) le

/-- What is small in a few truth tables is below that bound. -/
theorem le_bound (I : Primitives) {B k e n : ℕ} (h : AtMost B k n) (long : 4 ≤ 2 ^ I.l)
    (base : B + 2 ≤ 4 * (2 ^ I.l + I.O.evalCircuit.1)) (le : 2 * k ≤ e) : n ≤ I.bound e := by
  refine h.le.trans (le_trans ?_ (I.bound_mono le))
  rw [bound, pow_mul, pow_two]
  exact Nat.pow_le_pow_left (base.trans (Nat.mul_le_mul_right _ (by omega))) k

end Primitives
end PathHiding
