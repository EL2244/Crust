import GraphIsomorphism.Strings.Instances

/-! Elementary facts about logarithms, windows, and subgroups that are cut out by strings. -/

noncomputable section

namespace GraphIsomorphism

open PermGroups Pointwise

theorem lg_pos (n : ℕ) : 0 < lg n := Nat.succ_pos _

theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n := Nat.lt_pow_succ_log_self Nat.one_lt_two n

theorem lg_mono {m n : ℕ} (h : m ≤ n) : lg m ≤ lg n := Nat.succ_le_succ (Nat.log_mono_right h)

theorem lg_le_of_lt {n k : ℕ} (pos : 0 < k) (h : n < 2 ^ k) : lg n ≤ k := by
  obtain rfl | ne := eq_or_ne n 0
  · rwa [lg, Nat.log_zero_right]
  · exact Nat.log_lt_of_lt_pow ne h

theorem lg_le_of_le_pow {m n k : ℕ} (pos : 0 < k) (h : m ≤ n ^ k) : lg m ≤ k * lg n :=
  lg_le_of_lt (Nat.mul_pos pos (lg_pos n))
    (h.trans_lt (by rw [pow_mul']; exact Nat.pow_lt_pow_left (lt_two_pow_lg n) pos.ne'))

theorem le_pow_lg {d : ℕ} (two : 2 ≤ d) (n : ℕ) : n ≤ d ^ lg n := (lt_two_pow_lg n).le.trans (Nat.pow_le_pow_left two _)

variable {A Ω L : Type} [Group A] [MulAction A Ω] {C : Set A} {G H H' K K' : Subgroup A} {W W' : Finset Ω} {x y : Ω → L}
  {g : A}

theorem mem_isos : g ∈ isos C W x y ↔ g ∈ C ∧ ∀ p ∈ W, y (g • p) = x p := Iff.rfl

theorem isos_subset : isos C W x y ⊆ C := fun _ h => h.1

@[simp] theorem isos_empty : isos C ∅ x y = C := by ext; simp [mem_isos]

theorem aut_le : aut G W x ≤ G := fun _ h => h.1

theorem mem_aut (h : Invariant G W) : g ∈ aut G W x ↔ g ∈ G ∧ ∀ p ∈ W, x (g • p) = x p :=
  ⟨fun hg => ⟨hg.1, hg.2.2⟩, fun hg => ⟨hg.1, fun _ => h.smul_mem_iff hg.1, hg.2⟩⟩

/-- Searching a shifted set is the same as searching for a shifted string. -/
theorem isos_smul : isos (g • C) W x y = g • isos C W x fun p => y (g • p) := by
  ext h
  simp [mem_isos, Set.mem_smul_set_iff_inv_smul_mem, mul_smul]

/-- On an invariant window, the isomorphisms form a coset of the automorphisms. -/
theorem isos_eq_smul_aut (h : Invariant G W) (hg : g ∈ isos (G : Set A) W x y) :
    isos (G : Set A) W x y = g • (aut G W x : Set A) := by
  ext k
  obtain ⟨k, rfl⟩ : ∃ k', k = g * k' := ⟨g⁻¹ * k, by simp⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left, SetLike.mem_coe, mem_aut h, mem_isos,
    SetLike.mem_coe, G.mul_mem_cancel_left hg.1]
  exact and_congr_right fun hk => forall₂_congr fun p hp => by rw [mul_smul, hg.2 _ (h k hk p hp)]

theorem isCoset_isos (h : Invariant G W) : IsCoset (isos (G : Set A) W x y) := fun a ha b hb c hc =>
  ⟨G.mul_mem (G.mul_mem ha.1 (G.inv_mem hb.1)) hc.1, fun p hp => by
    have mem := h _ (G.inv_mem hb.1) _ (h c hc.1 p hp)
    rw [mul_smul, mul_smul, ha.2 _ mem, ← hb.2 _ mem, smul_inv_smul, hc.2 p hp]⟩

/-- Reading part of a window, and then the rest. -/
theorem isos_isos [DecidableEq Ω] (sub : W' ⊆ W) : isos (isos C W' x y) (W \ W') x y = isos C W x y := by
  ext g
  simp only [mem_isos, Finset.mem_sdiff]
  exact ⟨fun h => ⟨h.1.1, fun p hp => (em (p ∈ W')).elim (h.1.2 p) fun no => h.2 p ⟨hp, no⟩⟩,
    fun h => ⟨⟨h.1, fun p hp => h.2 p (sub hp)⟩, fun p hp => h.2 p hp.1⟩⟩

/-- An invariant set of rows gives an invariant window in a matrix. -/
theorem _root_.PermGroups.Invariant.rows {Z : Type} [Fintype Z] [MulAction A Z] (h : Invariant G W) :
    Invariant G (W ×ˢ (Finset.univ : Finset Z)) :=
  fun g hg p hp => Finset.mem_product.2 ⟨h g hg p.1 (Finset.mem_product.1 hp).1, Finset.mem_univ _⟩

namespace CutByString

theorem of_le (le : H ≤ G) (h : ∀ g ∈ G, g ∈ K → g ∈ H) : CutByString W K G H := ⟨le, fun g hg hK _ => h g hg hK⟩

theorem refl : CutByString W K G G := of_le le_rfl fun _ h _ => h

theorem trans (h : CutByString W K G H) (h' : CutByString W K H H') : CutByString W K G H' :=
  ⟨h'.le.trans h.le, fun g hg hK moves =>
    h'.mem g (h.mem g hg hK fun p hp => (moves p hp).imp fun _ e => ⟨h'.le e.1, e.2⟩) hK moves⟩

/-- The window may be enlarged, and `G ∩ K` may be made smaller. -/
theorem mono (h : CutByString W K G H) (sub : W ⊆ W') (le : ∀ g ∈ G, g ∈ K' → g ∈ K) : CutByString W' K' G H :=
  ⟨h.le, fun g hg hK moves => h.mem g hg (le g hg hK) fun p hp =>
    (moves p (sub hp)).imp fun k e => ⟨e.1, le k (h.le e.1) e.2.1, e.2.2⟩⟩

protected theorem aut (h : Invariant G W') (sub : W' ⊆ W) : CutByString W K G (aut G W' x) :=
  ⟨aut_le, fun _ hg _ moves => (mem_aut h).2 ⟨hg, fun p hp =>
    let ⟨_, hk, _, eq⟩ := moves p (sub hp)
    eq ▸ hk.2.2 p hp⟩⟩

end CutByString

end GraphIsomorphism
