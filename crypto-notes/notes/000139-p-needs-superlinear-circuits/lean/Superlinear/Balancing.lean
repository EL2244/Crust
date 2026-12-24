import Superlinear.Balancing.Nodes
import Superlinear.Balancing.Wires

/-! # Evening out the loads (Section 12)

After the saving steps the total load is small, but where it lies depends on the data, and a circuit has to be built for
the largest load that each wire can have. So the load is spread evenly.

* First over the nodes (`Balancing/Nodes`). Each round (`Round`) merges the nodes that are nearly empty, and moves the
  others to half as many places. After `i` rounds the degree has grown by a factor `R = 2 ^ O(i)`, while the wires are
  as thick as before. So a wire may have `R` times its share of the load of its node.
* Then over the wires (`Balancing/Wires`). A walk of length `R` through such a wire is about as heavy as any other
  (`Walks`, `Ports`). So we replace the wires by links that span these walks (`Links`), and send the bits over the links
  (`Detours`, `Rerouted`). -/

noncomputable section
namespace Superlinear

/-- For walks of length `R = 2 ^ j` in a graph of degree `R * 2 ^ d`, the degree that `balance_wires` needs has the
logarithm `O(R² (d + 1))`. -/
theorem few_links (j d : ℕ) :
    36 * (2 ^ j * (2 ^ j * 2 ^ d) ^ 2 ^ j * (2 ^ j * 2 ^ d)) ≤ 2 ^ (2 ^ (j + j + 4) * (d + 1)) := by
  refine (Nat.mul_le_mul_right _ (by omega : 36 ≤ 2 ^ 6)).trans ?_
  simp only [← pow_add, ← pow_mul]
  refine two_pow_le ?_
  have small := Nat.lt_two_pow_self (n := j)
  simp only [pow_add]
  generalize 2 ^ j = R at small
  have square := Nat.le_mul_self R
  nlinarith [Nat.mul_le_mul_right R small, Nat.mul_le_mul_right d square, Nat.le_mul_of_pos_left d (by omega : 0 < R)]

/-- **Section 12**, the third step of a stage. -/
theorem loads_can_be_balanced : LoadsCanBeBalanced := by
  -- The room at a node grows by `4 * sparsity` for the nodes and by 48 for the wires, and `R² = 2 ^ (26 * i)`.
  obtain ⟨c₀, walks, room⟩ : ∃ c₀, 26 ≤ c₀ ∧ 48 * (4 * sparsity) ≤ 2 ^ c₀ := ⟨43, by omega, by decide⟩
  refine ⟨c₀, fun i d v c long => ?_⟩
  obtain ⟨c₁, g₁, nodes⟩ := balance_nodes i c
  have links := (few_links (13 * i) d).trans <| two_pow_le <|
    (Nat.mul_le_mul_right _ (two_pow_le (by linarith only [Nat.mul_le_mul_right (i + 1) walks]))).trans long
  have : NeZero (2 ^ (13 * i)) := ⟨by positivity⟩
  have : NeZero (2 ^ (13 * i) * 2 ^ d) := ⟨by positivity⟩
  generalize 2 ^ (13 * i) = R at *
  obtain ⟨c₂, wires⟩ := Network.balance_wires links c₁
  refine ⟨c₂ + g₁, fun f k n y u g u0 thinner bits many affords easy => ?_⟩
  -- Static networks are easy. By the detours, so are the networks in which no node is heavy.
  have even : f.EvenAreEasy k ((i + 1) * n) (R * 2 ^ d) y (4 * sparsity * (2 ^ d * y)) c₁ g := by
    intro Δ _ A N few degree loads tame
    have thin (e δ) : R * 2 ^ d * N.load e δ ≤ R * (4 * sparsity * (2 ^ d * y)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left R <|
        (Nat.mul_le_mul_left _ (loads e δ)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) sparsity_pos))
    obtain ⟨N', sameNodes, degree', static, tame', value⟩ := wires A N tame f.r_pos degree thin u0 thinner
      (by linarith only [bits, Nat.mul_le_mul_right (2 ^ d * y) room])
    exact (easy Δ A N' (sameNodes.trans_le few) degree' static (tame'.mono (by omega))).weaken le_rfl
      fun δ light => ⟨trivial, value δ light⟩
  -- By the rounds, so are the networks of small total load.
  exact (nodes many affords even).mono le_rfl le_rfl (by omega)

end Superlinear
