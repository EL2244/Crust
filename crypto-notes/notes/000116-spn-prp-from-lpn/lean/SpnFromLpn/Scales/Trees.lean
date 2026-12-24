import SpnFromLpn.Feistel.Network
import SpnFromLpn.Tree.Length

/-!
# All the address lengths at once (Section 8.3)

The paper chooses a list of scales and shows that each has polynomial size. We simply take every tree with at most `N`
gates. A longer tree is cut off after `N` gates, which does no harm, since only one good tree is needed. All the trees have
their addresses on the first wires of the same register.
-/

noncomputable section
namespace SpnFromLpn

/-- Number the wires of two subtrees. The two sides alternate, and the wires of the roots come first. -/
def interleave : (ℕ ⊕ Fin 4) ⊕ (ℕ ⊕ Fin 4) → ℕ :=
  Sum.elim (Sum.elim (fun n => 2 * n + 8) fun j => 2 * j.val) (Sum.elim (fun n => 2 * n + 9) fun j => 2 * j.val + 1)

/-- The number of an address wire. -/
def number : ∀ d, Address d → ℕ
  | 0 => Empty.elim
  | d + 1 => interleave ∘ Sum.map (Sum.map (number d) id) (Sum.map (number d) id)

/-- The `n`th wire of a register. -/
def nthWire (N n : ℕ) : Register (N + 1) :=
  (⟨n / 4 % (3 * (N + 1)), Nat.mod_lt _ (by omega)⟩, ⟨n % 4, Nat.mod_lt _ (by omega)⟩)

/-- The first `N` gates of a tree, on numbered wires. -/
def clipped (N K t d : ℕ) : KeyedCircuit (ℕ ⊕ Fin 4) := (relabel (Sum.map (number d) id) (tree K t d)).take N

/-- The trees of the `N`th cipher. -/
def trees (N : ℕ) : List (KeyedCircuit (Register (N + 1) ⊕ Fin 4)) :=
  (List.range (N + 1)).flatMap fun K => (List.range (N + 1)).flatMap fun t =>
    (List.finRange (Nat.log 2 N + 1)).map fun d => relabel (Sum.map (nthWire N) id) (clipped N K t d.val)

theorem number_injective : ∀ d, Function.Injective (number d)
  | 0 => fun a => Empty.elim a
  | d + 1 => by
    have half := (number_injective d).sumMap (Function.injective_id (α := Fin 4))
    refine Function.Injective.comp (g := interleave) ?_ (half.sumMap half)
    rintro ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) h <;> simp [interleave] at h ⊢ <;> omega

theorem number_lt : ∀ d a, number d a + 8 < 8 * 2 ^ d
  | 0, a => Empty.elim a
  | d + 1, .inl (.inl a) => by have := number_lt d a; change 2 * number d a + 8 + 8 < _; omega
  | d + 1, .inr (.inl a) => by have := number_lt d a; change 2 * number d a + 9 + 8 < _; omega
  | d + 1, .inl (.inr j) => by have := Nat.two_pow_pos d; change 2 * j.val + 8 < _; omega
  | d + 1, .inr (.inr j) => by have := Nat.two_pow_pos d; change 2 * j.val + 1 + 8 < _; omega

theorem trees_keepAddress (N : ℕ) : ∀ c ∈ trees N, KeepsAddress c := by
  simp only [trees, List.mem_flatMap, List.mem_map]
  rintro _ ⟨K, -, t, -, d, -, rfl⟩
  exact KeepsAddress.relabel (fun g hg => (tree_keepsAddress K t d).relabel _ g (List.mem_of_mem_take hg)) _

/-- Every tree that fits is there in full. -/
theorem tree_mem_trees {N K t d : ℕ} (fits : Fits N K t d) :
    ∃ e : Address d ↪ Register (N + 1), relabel (Sum.map e id) (tree K t d) ∈ trees N := by
  have hd : 2 ^ d ≤ N := (Nat.pow_le_pow_left (by omega) d).trans fits.four_pow_le
  have inside (a : Address d) : number d a / 4 % (3 * (N + 1)) = number d a / 4 :=
    Nat.mod_eq_of_lt (by have := number_lt d a; omega)
  refine ⟨⟨nthWire N ∘ number d, fun a b h => number_injective d ?_⟩, ?_⟩
  · simp only [Function.comp, nthWire, Prod.mk.injEq, Fin.mk.injEq, inside] at h
    omega
  · simp only [trees, List.mem_flatMap, List.mem_map, List.mem_range, Nat.lt_succ_iff]
    refine ⟨K, fits.dimension_le, t, fits.precision_le,
      ⟨d, Nat.lt_succ_of_le (Nat.le_log_of_pow_le Nat.one_lt_two hd)⟩, List.mem_finRange _, ?_⟩
    rw [clipped, List.take_of_length_le (by simpa using fits.length_le), relabel_relabel, Sum.map_comp_map]
    rfl

end SpnFromLpn
