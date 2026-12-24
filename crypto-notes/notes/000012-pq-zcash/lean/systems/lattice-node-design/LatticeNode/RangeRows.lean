import LatticeNode.Parts
/-! The circuit's range rows give the integer facts that the shared definitions assume; and the wrap that bars n1 = 246. -/
namespace LatticeNode
open Finset
variable {F : Type} [Field F]

/-- RNG(y - x) with x ranged and y a small integer gives x ≤ y -/
theorem rng_le (E : Env F) {a g b : Nat} (ha : a < 2^70) (hg : g < 2^70) (hb : b < 2^70)
    (h : (b : F) - a = g) : a ≤ b := by
  have : b = a + g := E.cast _ _ (by omega) (by omega) (by push_cast; linear_combination h)
  omega

/-- the four 64-bit rows of the fee gadget -/
theorem fee_rows (E : Env F) {cap w : F} {f g1 g2 g3 : Nat} (h0 : f < 2^64) (h1 : g1 < 2^64)
    (h2 : g2 < 2^64) (h3 : g3 < 2^64) (e1 : cap - f = g1) (e2 : w - cap = g2)
    (e3 : (MAXM : F) - w = g3) : ∃ c v : Nat, cap = c ∧ w = v ∧ f ≤ c ∧ c ≤ v ∧ v ≤ MAXM ∧
      w - f = ((v - f : Nat) : F) := by
  have hc : cap = ((f + g1 : Nat) : F) := by push_cast; linear_combination e1
  have hw : w = ((f + g1 + g2 : Nat) : F) := by push_cast; linear_combination e1 + e2
  refine ⟨_, _, hc, hw, by omega, by omega,
    rng_le E (g := g3) (by omega) (by omega) (by unfold MAXM; omega) (hw ▸ e3), ?_⟩
  rw [Nat.cast_sub (by omega), ← hw]

/-- words e mod 4 and the next, read from the groups at q and q + 4 -/
theorem nf_pair (E : Env F) (mk : F) (g r : Nat) (hr : r < 4) :
    E.nfv mk (4*g + r) = E.H (.nf r) [mk, ((4*g : Nat) : F)] ∧
    E.nfv mk (4*g + r + 1) = if r = 3 then E.H (.nf 0) [mk, ((4*g : Nat) : F) + 4]
      else E.H (.nf (r+1)) [mk, ((4*g : Nat) : F)] := by
  unfold Env.nfv
  refine ⟨by rw [show (4*g+r) % 4 = r by omega, Nat.add_sub_cancel], ?_⟩
  split
  · next h => subst h; rw [show (4*g+3+1) % 4 = 0 by omega]; push_cast; congr 3
  · rw [show (4*g+r+1) % 4 = r+1 by omega, show 4*g+r+1-(r+1) = 4*g by omega]

/-- Join: bits with o (j+1) ≤ o j and o N = 0 are a prefix -/
theorem prefix_bits (o : Nat → Bool) (N : Nat) (hN : o N = false)
    (h : ∀ j, j < N → o (j+1) = true → o j = true) : ∃ n, n ≤ N ∧ ∀ j, j ≤ N → (o j = true ↔ j < n) := by
  classical
  have ex : ∃ n, o n = false := ⟨N, hN⟩
  refine ⟨Nat.find ex, Nat.find_le hN, fun j hj => ⟨fun hj' => ?_, fun hj' => ?_⟩⟩
  · by_contra c
    have down : ∀ d, Nat.find ex + d ≤ N → o (Nat.find ex + d) = false := by
      intro d; induction d with
      | zero => intro _; exact Nat.find_spec ex
      | succ d ih =>
        intro hd
        cases e : o (Nat.find ex + (d+1))
        · rfl
        · have := h (Nat.find ex + d) (by omega) e; rw [ih (by omega)] at this; cases this
    have := down (j - Nat.find ex) (by omega)
    rw [show Nat.find ex + (j - Nat.find ex) = j by omega, hj'] at this; cases this
  · simpa using Nat.find_min ex hj'

def fieldP : Nat := 2^254 + 45560315531419706090280762371685220353
def wrapL : List Nat := List.replicate 56 247 ++ List.replicate 145 246 ++ [32,34,35,37,38,39,44,45,48,50,51,53,56,59,60,63,64,65,67,68,72,75,76,77,78,79,82,83,86,88,91,98,99,100,101,102,103,107,108,111,113,114,118,121,125]

/-- With positions below n1 + 2, as a Part allows, the closing equations at n1 = 246 hold mod p for a multiset that skips position 200. -/
theorem wrap246 : ∃ l : List Nat, l.length = 246 ∧ (∀ i ∈ l, i < 246 + 2) ∧ 200 ∉ l ∧
    (l.map (fun i => 2^i)).sum + 1 = 2^246 + fieldP :=
  ⟨wrapL, by decide +kernel⟩

end LatticeNode
#print axioms LatticeNode.wrap246
#print axioms LatticeNode.fee_rows
#print axioms LatticeNode.nf_pair
#print axioms LatticeNode.prefix_bits
