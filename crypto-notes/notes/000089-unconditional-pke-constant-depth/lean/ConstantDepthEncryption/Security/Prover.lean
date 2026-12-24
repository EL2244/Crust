import ConstantDepthEncryption.Scheme.Trees

/-!
# A prover who simplifies the value of a node, level by level

In the reduction, the value of each node is a function of a hidden string `v`. A prover chooses the polynomial of the node,
also as a function of `v`. For every `v` the polynomial must be perfectly random among those of the right value, so that the
tree is distributed like Alice's. But for fixed coins, the values of the children should be simpler functions of `v` than that
of the node.
-/

noncomputable section

namespace ConstantDepthEncryption

variable {F V : Type} [Field F] [Fintype F] {a : V → F} {S simple : Set (V → F)}

/-- `Reduces rules a simple` says that from a node with the value `a v`, a prover can go down levels with these rules in such a
way that all the values at the bottom are `simple` functions of `v`. -/
def Reduces : List (Rule F) → (a : V → F) → (simple : Set (V → F)) → Prop
  | [], a, simple => a ∈ simple
  | r :: rules, a, simple => ∃ prover : Law (V → r.Mask), (∀ v, prover.map (· v) = unif r.Mask) ∧
      ∀ τ ∈ prover.support, ∀ x, Reduces rules (fun v => (r.poly (a v) (τ v)).eval x) simple

theorem Reduces.append {upper lower : List (Rule F)} (h : Reduces upper a S) (next : ∀ b ∈ S, Reduces lower b simple) :
    Reduces (upper ++ lower) a simple := by
  induction upper generalizing a with
  | nil => exact next a h
  | cons r rules ih =>
    obtain ⟨prover, uniform, children⟩ := h
    exact ⟨prover, uniform, fun τ mem x => ih (children τ mem x)⟩

/-- With fresh coins at every node, the prover makes a whole key tree, which is uniform for every `v`. -/
theorem Reduces.exists_tree (L : List (Level F)) (h : Reduces (L.map Level.toRule) a simple) :
    ∃ prover : Law (V → KeyTree L), (∀ v, prover.map (· v) = unif (KeyTree L)) ∧
      ∀ T ∈ prover.support, ∀ w, (fun v => leaves L (a v) (T v) w) ∈ simple := by
  induction L generalizing a with
  | nil => exact ⟨.pure fun _ => (), fun _ => Subsingleton.elim (α := Law Unit) _ _, fun _ _ _ => h⟩
  | cons l L ih =>
    obtain ⟨top, uniform, children⟩ := h
    choose! below uniformBelow simpleBelow using fun τ mem (x : l.points) => ih (children τ mem x)
    refine ⟨top.bind fun τ => (Law.pi (below τ)).map fun T v => (τ v, fun x => T x v), fun v => ?_, fun tree mem w => ?_⟩
    · rw [unif_prod, ← uniform v, Law.bind_map, Law.map_bind]
      refine Law.bind_congr_support _ fun τ mem => ?_
      have subtrees : unif (l.points → KeyTree L) = (Law.pi (below τ)).map fun T x => T x v := by
        rw [unif_fun, ← Law.pi_map (below τ) fun _ T => T v]
        simp only [uniformBelow τ mem]
      rw [subtrees]
      rfl
    · obtain ⟨τ, memTop, mem⟩ := Law.mem_support_bind.1 mem
      obtain ⟨T, memBelow, rfl⟩ := Law.mem_support_map.1 mem
      exact simpleBelow τ memTop w.1 _ (Law.mem_support_pi.1 memBelow w.1) w.2

/-- A constant plus a sum of `H ^ r` products, each of `H` functions from `W`. -/
def sumsOfProducts (H : ℕ) (W : Submodule F (V → F)) (r : ℕ) : Set (V → F) :=
  {a | ∃ (β : F) (u : (Fin r → Fin H) → Fin H → V → F), (∀ j y, u j y ∈ W) ∧ ∀ v, a v = β + ∑ j, ∏ y, u j y v}

end ConstantDepthEncryption
