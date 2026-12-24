import WeightedVote.Circuits.Inputs

/-!
# The full function has logarithmic depth

Hashing the input and looking up a table take depth `O(lg N)`. In the tree of height `h` a node has depth `O((lg N) / h)`,
so the whole tree has depth `O(lg N)`, with a constant that does not depend on `h`.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Function

section OneTree
variable {α : Type} {e : α → Tree} {N l h n k M d : α → ℕ}

/-- Depth `l` is enough to read `2 ^ l` wires. -/
theorem canRead_of_le {κ : α → Type} [∀ a, Fintype (κ a)] (le : ∀ a, Fintype.card (κ a) ≤ 2 ^ l a) :
    Basis.nc.CanRead κ l := fun _ =>
  ⟨1, fun a => (Nat.card_eq_fintype_card.trans_le (le a)).trans (Nat.pow_le_pow_right two_pos (by omega))⟩

/-- **A leaf.** One bit of a table, at the index that is a linear hash of the input. -/
theorem shallow_leaf (hN : PTime e N) (hl : PTime e l) (small : PBound e fun a => 2 ^ l a) (short : ∀ a, N a ≤ 2 ^ l a) :
    ShallowOnBits e .nc (fun a (q : (Str (l a) → F2) × (Fin (l a) → Str (N a)) × Str (N a)) =>
      q.1 fun i => q.2.2 ⬝ᵥ q.2.1 i) l := by
  refine .congr (f := fun a q => ∃ u, q.1 u = 1 ∧ ∀ i, q.2.2 ⬝ᵥ q.2.1 i = u i) ?_ fun a q => by simp [← funext_iff]
  refine .any (.cube hl small) (canRead_of_le (by simp)) (.and .input ?_)
  refine .all (by ptime) (canRead_of_le fun _ => by simpa using Nat.lt_two_pow_self.le) (.eq_bit (by ptime) ?_)
  exact .dotProduct (by decide) (by ptime) (canRead_of_le fun _ => by simpa using short _) .input .input

variable {f : ∀ a, Str (k a) → Str (M a) → F2}

/-- **An inner node.** Each of its bits is one value of the weak function. -/
theorem shallow_allPairs (hk : PTime e k) (weak : ShallowOnBits e .nc (fun a => uncurry (f a)) d) :
    Shallow (ext e fun a => Fin (k a + M a) × Fin (k a + M a)) .nc
      (fun p (i : F2 × Fin (k p.1 + M p.1) × Fin (k p.1 + M p.1)) (y : F2 → Entry (k p.1 + M p.1)) => y i.1 i.2.1 i.2.2 = 1)
      (fun p y => allPairs (f p.1) (y 0) (y 1) p.2.1 p.2.2 = 1) fun p => d p.1 := by
  refine Shallow.rewire (e := ext e fun a => Fin (k a + M a) × Fin (k a + M a))
    (κ := fun p => (Σ _ : Fin (k p.1), Unit) ⊕ Σ _ : Fin (M p.1), Unit) (weak.pull Sigma.fst ptree_ext)
    (fun p (y : F2 → Entry (k p.1 + M p.1)) => (y 0 p.2.1 ∘ Fin.castAdd _, y 1 p.2.2 ∘ Fin.natAdd _))
    (fun p u => u.elim (fun i => (0, p.2.1, Fin.castAdd _ i.1)) fun i => (1, p.2.2, Fin.natAdd _ i.1)) (by ptime) ?_
  rintro p (_ | _) y <;> rfl

/-- **One tree** has depth `O(l)` if its height times the depth of a node is `O(l)`. -/
theorem shallow_oneTree [∀ a, NeZero (M a)] (weak : ShallowOnBits e .nc (fun a => uncurry (f a)) d) (hN : PTime e N)
    (hl : PTime e l) (hh : PTime e h) (hk : PTime e k) (hM : PTime e M) (small : PBound e fun a => 2 ^ l a)
    (short : ∀ a, N a ≤ 2 ^ l a) (low : ∀ a, h a * (d a + 1) ≤ 2 * l a) :
    ShallowOnBits e .nc (fun a => uncurry (oneTree (N := N a) (l := l a) (h := h a) (f a))) l := by
  have leaves : PBound e fun a => 2 ^ h a :=
    small.two_pow_of_le_mul 2 fun a => (Nat.le_mul_of_pos_right _ (d a).succ_pos).trans (low a)
  have inner := Shallow.tree (κ := fun a => Fin (k a + M a) × Fin (k a + M a)) (k := fun _ => (0, 0)) (d := d)
    (fun a => allPairs (f a)) (fun _ i y => y i.1 i.2 = 1) (by ptime) hh leaves (by ptime) (shallow_allPairs hk weak)
  refine (inner.mono (d' := l) 2 fun a => (low a).trans (by omega)).comp
    (fun a (q : TreeKey (N a) (l a) (h a) (k a + M a) × Str (N a)) v => q.1.2 v fun i => q.2 ⬝ᵥ q.1.1 v i)
    ((Listed.cube hh leaves).prod (by ptime)) ?_
  have indices := Listed.cube hl small
  exact ((shallow_leaf hN hl small short).pull (e' := ext e fun a => Str (h a) × Fin (k a + M a) × Fin (k a + M a))
    Sigma.fst ptree_ext).of_parts fun p (q : TreeKey (N p.1) (l p.1) (h p.1) (k p.1 + M p.1) × Str (N p.1)) =>
      (fun u => q.1.2 p.2.1 u p.2.2.1 p.2.2.2, q.1.1 p.2.1, q.2)

end OneTree

variable {k : ℕ → ℕ} {f : ∀ N, Str (k N) → Str N → F2}

@[ptime] theorem ptime_indexLength {α : Type} {e : α → Tree} {N : α → ℕ} (hN : PTime e N) :
    PTime e fun a => indexLength (N a) := hN.log2.succ

/-- The tables have polynomial size, and so has anything with a shorter index. -/
theorem pbound_of_le_indexLength {m : (Σ N, Heights N) → ℕ} (le : ∀ p, m p ≤ indexLength p.1) :
    PBound (ext enc Heights) fun p => 2 ^ m p :=
  .two_pow_of_le (n := fun p => indexLength p.1)
    (((PTime.self (α := ℕ)).weaken.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const 2)) le

theorem Heights.le {N : ℕ} (j : Heights N) : j.val + 1 ≤ indexLength N := j.2.trans_le (Nat.sqrt_le_self _)

theorem ptime_dimension : PTime (ext enc Heights) fun p => dimension p.1 (p.2 + 1) :=
  .powNat (.const 2) (by ptime) (pbound_of_le_indexLength fun _ => Nat.div_le_self ..)

/-- The key of a tree has polynomially many bits. -/
theorem listed_treeKey (hk : PolyTime k) : Listed (ext enc Heights) fun p =>
    Idx (TreeKey p.1 (indexLength p.1) (p.2 + 1) (k (dimension p.1 (p.2 + 1)) + dimension p.1 (p.2 + 1))) := by
  have leaves : Listed (ext enc Heights) fun p => Str (p.2 + 1) := .cube (by ptime) (pbound_of_le_indexLength (·.2.le))
  have indices : Listed (ext enc Heights) fun p => Str (indexLength p.1) :=
    .cube (by ptime) (pbound_of_le_indexLength fun _ => le_rfl)
  have := (hk.ptime.pull _ ptime_dimension).addNat ptime_dimension
  ptime

/-- **The full function is in explicit `NC¹` if the weak one is.** -/
theorem explicitNC1_forest (hk : PolyTime k) (weak : ExplicitNC1 fun N => uncurry (f N)) :
    ExplicitNC1 fun N => uncurry (forest f N) := by
  have trees := shallow_oneTree (N := fun p => p.1) (l := fun p => indexLength p.1) (h := fun p => p.2 + 1)
    (weak.shallow.pull _ ptime_dimension) (by ptime) (by ptime) (by ptime) (hk.ptime.pull _ ptime_dimension)
    ptime_dimension (pbound_of_le_indexLength fun _ => le_rfl) (fun _ => Nat.lt_log2_self.le) fun p => by
      have := Nat.mul_div_le (indexLength p.1) (p.2 + 1)
      have := p.2.le
      rw [Nat.log2_two_pow, mul_add_one]
      omega
  have keys := listed_treeKey hk
  refine Shallow.explicitNC1 (.idxProd (.idxPi (by ptime) keys) (by ptime))
    (.mono (d := indexLength) ?_ 1 fun _ => (one_mul _).ge)
  refine Shallow.parity (B := .nc) (κ := Heights) (b := fun N j (q : ForestKey k N × Str N) => oneTree (f _) (q.1 j) q.2)
    (by decide) (by ptime) (canRead_of_le fun N => ?_)
    (trees.of_parts (fun p (q : ForestKey k p.1 × Str p.1) => (q.1 p.2, q.2)) (by ptime) (.idxProd keys (by ptime)))
  simpa using (Nat.sqrt_le_self (indexLength N)).trans Nat.lt_two_pow_self.le

end WeightedVote
