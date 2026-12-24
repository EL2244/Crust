import Shared.Algebra.Groups.PermCounting

/-!
# Multiple transitivity, blocks and primitivity

An action is primitive exactly when it preserves no equivalence relation but the two trivial ones.
-/

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α] {B : Set α}

/-! ## Multiple transitivity -/

/-- `k`-transitivity applies to any family of at most `k` distinct points, provided that `k` points exist. -/
theorem IsMultiplyPretransitive.exists_forall_smul_eq {k : ℕ} (h : IsMultiplyPretransitive G α k)
    (z : Fin k ↪ α) {ι : Type*} [Fintype ι] (hι : Fintype.card ι ≤ k) {x y : ι → α} (hx : x.Injective)
    (hy : y.Injective) : ∃ g : G, ∀ i, g • x i = y i := by
  let e (i : ι) : Fin k := (Fintype.equivFin ι i).castLE hι
  have he : (z ∘ e).Injective := z.injective.comp ((Fin.castLE_injective hι).comp (Equiv.injective _))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ x he hx
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair _ y he hy
  obtain ⟨g, hg⟩ := exists_smul_eq G (σ • z) (τ • z)
  exact ⟨g, fun i => hσ i ▸ hτ i ▸ DFunLike.congr_fun hg (e i)⟩

/-! ## Blocks -/

/-- A set is a block when a group element that keeps one of its points inside keeps all of them inside. -/
theorem isBlock_iff_smul_mem : IsBlock G B ↔ ∀ (g : G), ∀ a ∈ B, g • a ∈ B → ∀ b ∈ B, g • b ∈ B := by
  rw [isBlock_iff_smul_eq_of_mem]
  exact ⟨fun h g a ha hg b hb => (h ha hg).le ⟨b, hb, rfl⟩, fun h g a ha hg =>
    Set.Subset.antisymm (Set.image_subset_iff.2 (h g a ha hg))
      fun b hb => ⟨g⁻¹ • b, h g⁻¹ _ hg (by simpa using ha) b hb, smul_inv_smul g b⟩⟩

/-- The classes of an invariant equivalence relation are blocks. -/
theorem isBlock_setOf_rel {r : α → α → Prop} (hr : Equivalence r) (hG : ∀ (g : G) a b, r a b → r (g • a) (g • b))
    (a : α) : IsBlock G {b | r a b} :=
  isBlock_iff_smul_mem.2 fun g _ hb hg _ hc => hr.trans hg (hG g _ _ (hr.trans (hr.symm hb) hc))

/-- In a primitive action, an invariant equivalence relation that relates two distinct points relates all points. -/
theorem IsPreprimitive.rel_of_ne [IsPreprimitive G α] {r : α → α → Prop} (hr : Equivalence r)
    (hG : ∀ (g : G) a b, r a b → r (g • a) (g • b)) {a b : α} (hne : a ≠ b) (hab : r a b) (x y : α) : r x y := by
  rcases isTrivialBlock_of_isBlock (isBlock_setOf_rel hr hG a) with h | h
  · exact (hne (h (hr.refl a) hab)).elim
  · exact hr.trans (hr.symm (Set.eq_univ_iff_forall.1 h x)) (Set.eq_univ_iff_forall.1 h y)

/-- In a transitive action, the translates of a nonempty block are the classes of an invariant equivalence relation. -/
theorem IsBlock.exists_equivalence [IsPretransitive G α] (hB : IsBlock G B) {a : α} (ha : a ∈ B) :
    ∃ r : α → α → Prop, Equivalence r ∧ (∀ (g : G) x y, r x y → r (g • x) (g • y)) ∧ B = {b | r a b} := by
  have h := isBlock_iff_smul_mem.1 hB
  refine ⟨fun x y => ∀ g : G, g • x ∈ B ↔ g • y ∈ B,
    ⟨fun _ _ => Iff.rfl, fun h g => (h g).symm, fun h h' g => (h g).trans (h' g)⟩,
    fun g x y h g' => by simpa only [mul_smul] using h (g' * g), Set.ext fun b => ?_⟩
  exact ⟨fun hb g => ⟨(h g a ha · b hb), (h g b hb · a ha)⟩, fun hb => by simpa [ha] using hb 1⟩

/-- A normal subgroup of a primitive group that moves some point is transitive. -/
theorem IsPreprimitive.isPretransitive_of_normal [IsPreprimitive G α] {N : Subgroup G} [N.Normal] {n : G} {a : α}
    (hn : n ∈ N) (ha : n • a ≠ a) : IsPretransitive N α :=
  IsQuasiPreprimitive.isPretransitive_of_normal fun h => ha (Set.eq_univ_iff_forall.1 h a ⟨n, hn⟩)

end MulAction
