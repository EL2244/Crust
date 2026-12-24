import PlantedClique.TensorPca.Key.OneNetwork
import PlantedClique.TensorPca.Precision.Feasibility
import Shared.LinearAlgebra.GrowthTactic

/-!
# The networks that the parties use (Construction 14.18)

The parties have `r` turns and the security parameter `l`, which is the paper's λ. For each number `k` of nodes they
take the largest `n` for which the tensors have a side of at most `l`. If this `n` is not too small, they agree on a key
bit with every network on `k` nodes. This file shows that they can afford to, and that every fixed `k` is used in the
end.

Our condition is `(k + lg λ)² ≤ n`, in place of the paper's `10⁵ k⁴ ≤ lg λ`. The term `k` leaves few enough networks,
and the term `lg λ` makes the error negligible. We need not exclude odd `k`, for which there are no networks.
-/

noncomputable section

namespace PlantedClique

open Complexity Filter

variable {α : Type} {e : α → Tree}

instance {k : ℕ} : Fintype (Network k) := .ofInjective _ Network.fields_injective

/-- Two nodes lie on the same cycle if and only if a path leads from one to the other. -/
private theorem reaches_iff {k : ℕ} (next : Equiv.Perm (Fin k)) {u w : Fin k} :
    Relation.ReflTransGen (next · = ·) u w ↔ next.SameCycle u w := by
  refine ⟨fun path => ?_, fun same => ?_⟩
  · induction path with
    | refl => rfl
    | tail _ last ih => exact last ▸ ih.apply_right
  · obtain ⟨j, rfl⟩ := same.exists_nat_pow_eq
    clear same
    induction j with
    | zero => rfl
    | succ j ih => exact ih.tail (by rw [pow_succ', Equiv.Perm.mul_apply])

/-- The two maps of a network. That the first is one cycle is said here in terms of paths, which a machine can find. -/
private abbrev Tables (k : ℕ) : Type :=
  {G : (Fin k → Fin k) × (Fin k → Fin k) //
    G.1.Surjective ∧ (∀ u w, Relation.ReflTransGen (G.1 · = ·) u w) ∧ G.2.Involutive ∧ ∀ u, G.2 u ≠ u}

/-- The network that has these two maps. -/
private def Tables.network {k : ℕ} : Tables k → Network k
  | ⟨(next, mate), valid⟩ =>
    { next := .ofBijective next (Finite.surjective_iff_bijective.1 valid.1)
      mate := mate
      cycle u w := (reaches_iff _).1 (valid.2.1 u w)
      involutive := valid.2.2.1
      mate_ne := valid.2.2.2 }

/-- All networks on `k` nodes can be listed in time polynomial in `k ^ k`, by trying all pairs of maps on the nodes. -/
theorem Network.listed {k : α → ℕ} (hk : PTime e k) (few : PBound e fun a => k a ^ k a) :
    Listed e fun a => Network (k a) := by
  have maps : Listed e fun a => Fin (k a) → Fin (k a) := .pi (.fin hk) (.fin hk.weaken) (few.of_le (by simp))
  have tables : Listed e fun a => Tables (k a) :=
    .subtype (maps.prod maps) (by polytime [Function.Surjective, Function.Involutive])
  refine .of_surjective (f := fun _ => Tables.network) tables PTree.self.snd fun _ H => ?_
  exact ⟨⟨(H.next, H.mate), H.next.surjective, fun u w => (reaches_iff _).2 (H.cycle u w), H.involutive, H.mate_ne⟩,
    fields_injective rfl⟩

namespace Pca

/-- The numbers `k ≥ 4` of nodes for which a run fits in `r` turns and `n` is at least `(k + lg l)²`. -/
abbrev Nodes (r l : ℕ) : Type :=
  {k : Fin r // 4 ≤ k.val ∧ 90 * k.val ^ 2 ≤ r ∧ (k.val + l.log2) ^ (2 * (30 * k.val ^ 2)) ≤ l}

namespace Nodes

variable {r l : ℕ} (k : Nodes r l)

/-- The largest `n` for which the side `m = n ^ (30 k²)` is at most `l`. -/
def n : ℕ := Nat.nthRoot (30 * k.1.val ^ 2) l

theorem one_le : 1 ≤ k.1.val := le_trans (by omega) k.2.1

theorem turnCount_le : turnCount k.1 ≤ r := (Nat.sub_le _ _).trans k.2.2.1

private theorem exponent_pos : 0 < 30 * k.1.val ^ 2 := by have := k.one_le; positivity

/-- The condition on `k`, in terms of `n`. -/
theorem le_sqrt : k.1.val + l.log2 ≤ k.n.sqrt := by
  rw [Nat.le_sqrt', n, Nat.le_nthRoot_iff k.exponent_pos.ne', ← pow_mul]
  exact k.2.2.2

theorem le_n : k.1.val ≤ k.n := ((Nat.le_add_right _ _).trans k.le_sqrt).trans k.n.sqrt_le_self

theorem n_pos : 0 < k.n := k.one_le.trans k.le_n

/-- The parties can afford these tensors. -/
theorem side_le : side k.1 k.n ≤ l := Nat.pow_nthRoot_le (.inl k.exponent_pos.ne')

/-- They are large enough that a polynomial in `l` is a polynomial in `m`. -/
theorem le_side_sq : l ≤ side k.1 k.n ^ 2 :=
  (le_nthRoot_pow_two_mul k.exponent_pos (le_trans (by omega) (k.2.1.trans k.le_n))).trans_eq (pow_mul' ..)

/-- Every fixed number of nodes is used in the end, and its `n` tends to infinity. -/
theorem eventually_exists {k : ℕ} (nodes : 4 ≤ k) {P : ℕ → ℕ → Prop} (h : ∀ᶠ n in atTop, P k n) :
    ∀ᶠ l in atTop, ∀ r ≥ 90 * k ^ 2, ∃ used : Nodes r l, P used.1 used.n := by
  obtain ⟨least, h⟩ := eventually_atTop.1 h
  have large : ∀ᶠ l : ℕ in atTop, (k + l.log2) ^ (2 * (30 * k ^ 2)) ≤ l := by growth
  filter_upwards [large, eventually_ge_atTop (least ^ (30 * k ^ 2))] with l large beyond r fits
  exact ⟨⟨⟨k, by nlinarith only [fits, nodes]⟩, nodes, fits, large⟩,
    h _ ((Nat.le_nthRoot_iff (by positivity)).2 beyond)⟩

variable {r l : α → ℕ} {k : ∀ a, Nodes (r a) (l a)}

/-- The powers of `n` up to `m` can be written out in unary. -/
theorem ptime_pow (hl : PTime e l) (hk : PTime e k) (j : α → ℕ) (le : ∀ a, j a ≤ 30 * (k a).1.val ^ 2)
    (hj : PTime e j := by ptime) : PTime e fun a => (k a).n ^ j a :=
  BTime.ptime (by polytime) <| hl.pbound.of_le fun a => (Nat.pow_le_pow_right (k a).n_pos (le a)).trans (k a).side_le

end Nodes

/-- All the networks that the parties use. -/
abbrev UsedNetwork (r l : ℕ) : Type := Σ k : Nodes r l, Network k.1

/-- There are at most `m²` networks on each number of nodes, so the parties can list them. -/
theorem listed_usedNetwork : Listed enc fun p : ℕ × ℕ => UsedNetwork p.1 p.2 := by
  refine .sigma (δ := fun (p : ℕ × ℕ) (k : Nodes p.1 p.2) => Network k.1) (by polytime) (Network.listed (by ptime) ?_)
  -- We have `k ^ k ≤ n ^ k ≤ m`.
  exact (Nodes.ptime_pow (by ptime) .var (·.2.1.val) fun _ => by nlinarith only).pbound.of_le fun q =>
    Nat.pow_le_pow_left q.2.le_n _

/-- Two machines can agree on the key bit of any network that is used, in `O(r)` messages. -/
theorem usedNetworks_feasible {r l : α → ℕ} {k : ∀ a, Nodes (r a) (l a)} {H : ∀ a, Network (k a).1} (hl : PTime e l)
    (hk : PTime e k) (hH : PTime e H) : Feasible e r fun a (_ _ : Unit) => networkBit (H a) (k a).n := by
  -- The sizes of a run and the number of runs are polynomial in `l`.
  have hn : PTime e fun a => (k a).n :=
    (Nodes.ptime_pow hl hk (fun _ => 1) fun a => by nlinarith only [(k a).one_le]).congr fun _ => (pow_one _).symm
  have hscale : PTime e fun a => marginScale (k a).1 (k a).n :=
    Nodes.ptime_pow hl hk _ fun a => by nlinarith only [(k a).one_le]
  have hm : PTime e fun a => side (k a).1 (k a).n := Nodes.ptime_pow hl hk _ fun _ => le_rfl
  have sizes := Rounded.sizes_of_side (by ptime) hn hm (fun a => (k a).one_le) (fun a => (k a).n_pos)
    fun a => (k a).turnCount_le
  exact feasible_testedBit (Rounded.feasible_run sizes (by ptime) hm hH) (by ptime) (by ptime)

end Pca

end PlantedClique
