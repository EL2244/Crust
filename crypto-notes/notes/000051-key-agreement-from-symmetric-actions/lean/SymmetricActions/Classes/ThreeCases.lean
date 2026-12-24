import SymmetricActions.Classes.Labelings

/-! # The three kinds of large class (Section 3 and Proposition 14.8)

A large class is halved by naming a few points, or it has few blocks and is halved by one small mark, or it consists of many
small clusters that look interchangeable. If such clusters are always truly interchangeable, the solver is never stuck. -/

noncomputable section
namespace SymmetricActions
open Equiv Finset LocalSymmetries

variable {n m Z N b d k j : ℕ} {K : Subgroup (Perm (Fin n))} {looksTrue : Claim n → Prop}

/-- Whenever `N` disjoint clusters of at most `Z` points each look interchangeable on any `m` points, they are. -/
def ManyClustersAreSymmetric (K : Subgroup (Perm (Fin n))) (looksTrue : Claim n → Prop) (N Z m : ℕ) : Prop :=
  ∀ ζ, 0 < ζ → ζ ≤ Z → ∀ (T : Finset (Fin n)) (cluster : Fin n → Cluster n ζ), N ≤ #T →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Apart (cluster x) (cluster y)) → ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
    (∀ x ∈ T, v ≠ x → ∀ F : Finset (Fin n), #F ≤ m → looksTrue (agrees (rotation (cluster u) (cluster v) (cluster x)) F)) →
    ∃ x ∈ T, u ≠ x ∧ v ≠ x ∧ rotation (cluster u) (cluster v) (cluster x) ∈ K

theorem card_support_rotation_le {ζ : ℕ} (a b c : Cluster n ζ) : #(rotation a b c).support ≤ 3 * ζ := by
  have sub : (rotation a b c).support ⊆ univ.biUnion fun i => {a i, b i, c i} := fun p moved => by_contra fun outside =>
    Perm.mem_support.1 moved <| by
      apply rotation_apply_of_ne <;> exact fun i eq => outside (mem_biUnion.2 ⟨i, mem_univ _, by simp [eq]⟩)
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ fun _ _ => card_le_three).trans (by simp [mul_comm]))

variable (real : ManyClustersAreSymmetric K looksTrue N Z m) (room : Z ^ Z * m + Z ≤ d) (sees : 3 * Z ≤ m)
  (lists : 6 * Z ≤ k)
include real room sees lists

/-- A large class with small domains has a free mark (Theorem 15.4, Step 2). The true rotation keeps the marks, because
it is also a local symmetry. -/
theorem ManyClustersAreSymmetric.hasFreeMark {L : LocalSymmetries (Fin n) k} {C : Finset (Fin n)}
    {marks : List (Finset (Fin n))} (hC : L.HasBlocks C b d) (respects : L.Respects marks)
    (passes : ∀ F σ, L.Holds F σ → looksTrue (agrees σ F)) (large : N * Z ≤ #C) (small : ∀ u ∈ C, #(L.domain u) ≤ Z) :
    L.HasFreeMark K marks := by
  refine hC.hasFreeMark (by omega) fun u hu v hv generic => ?_
  have small := small u hu
  have pos := card_pos.2 ⟨u, hC.self_mem_domain hu⟩
  have ne : u ≠ v := fun eq => hC.notMem hv generic (by simp [eq])
  obtain ⟨T, cluster, uT, vT, many, ⟨i, atU, atV⟩, alike⟩ := hC.exists_clusters hu hv (m := m)
    ((Nat.add_le_add (Nat.mul_le_mul_right m (Nat.pow_self_mono small)) small).trans room) rfl generic
  have looks (x) (hx : x ∈ T) (vx : v ≠ x) : L.Everywhere m (rotation (cluster u) (cluster v) (cluster x)) :=
    (alike u uT v vT ne).2.mul (alike v vT x hx vx).2
  obtain ⟨x, hx, ux, vx, symmetry⟩ := real _ pos small T cluster
    (Nat.le_of_mul_le_mul_right (((Nat.mul_le_mul_left N small).trans large).trans many) pos)
    (fun x hx y hy h => (alike x hx y hy h).1) u uT v vT ne fun x hx vx F le => passes _ _ (looks x hx vx F le)
  have support := card_support_rotation_le (cluster u) (cluster v) (cluster x)
  refine ⟨_, symmetry, ?_, by omega, fun M hM p => ?_⟩
  · simpa only [atU, atV] using rotation_apply_first (alike u uT v vT ne).1 (alike u uT x hx ux).1 i
  by_cases moved : p ∈ (rotation (cluster u) (cluster v) (cluster x)).support
  · exact respects _ _ (looks x hx vx _ (by omega)) M hM p moved
  · rw [Perm.notMem_support.1 moved]

/-- **The search** (Proposition 14.8). The classes can be brought down to `B` points, if halving `B` points pays for naming
`k` points, and halving `B / 4` points pays for a mark of `n / Z` points. -/
theorem ManyClustersAreSymmetric.sortable (two : 2 ≤ n) (few : 2 * n ≤ b * b) (le : b + d + 4 ≤ k) {B price : ℝ}
    (one : 1 ≤ B) (enough : (N * Z : ℕ) ≤ B) (halvings : n ≤ 2 ^ j * B) (nonneg : 0 ≤ price) (budget : price * n * j ≤ B)
    (naming : (n : ℝ) ^ (5 * k) ≤ 2 ^ (price * B))
    (marking : ∀ M : Finset (Fin n), #M * Z ≤ n → (guesses [M] : ℝ) ≤ 2 ^ (price * (B / 4))) :
    Sortable K looksTrue k B := by
  refine ⟨n, j, price, by omega, nonneg, budget, ?_⟩
  rintro marks L - respects passes ⟨o, large⟩
  have any (new : List (Finset (Fin n))) : ∀ M ∈ new, #M ≤ n := fun M _ => card_finset_fin_le M
  have counts (p) (hp : p ∈ L.classOf o) : n < 2 ^ j * #(L.classOf p) := by
    rw [classOf_eq hp]
    exact_mod_cast halvings.trans_lt (mul_lt_mul_of_pos_left large (by positivity))
  have pays {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ (price * x) ≤ 2 ^ (price * y) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h nonneg)
  by_cases! halved : ∃ F : Finset (Fin n), #F < b + d + 4 ∧ ∀ u ∈ L.classOf o, ¬L.Generic F u
  · -- Naming a few points tells the others apart.
    obtain ⟨F, small, special⟩ := halved
    refine .inr ⟨pointMarks F, L.classOf o, any _, ⟨o, self_mem_classOf (by omega)⟩, halves_pointMarks (by omega) special,
      counts, le_trans ?_ (naming.trans (pays large.le))⟩
    exact_mod_cast (guesses_pointMarks_le two F).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hC : L.HasBlocks (L.classOf o) b d :=
    ⟨⟨fun _ => classOf_eq, by exact_mod_cast one.trans_lt large, le, halved⟩, by simpa using few⟩
  by_cases! domains : ∀ u ∈ L.classOf o, Z ≤ #(L.domain u)
  · -- There are few blocks.
    obtain ⟨M, small, H, sub, quarter, halves⟩ := hC.exists_halving_mark domains
    refine .inr ⟨[M], H, any _, card_pos.1 (by omega), halves, fun p hp => counts p (sub hp),
      (marking M (by simpa using small)).trans (pays ?_)⟩
    have : (#(L.classOf o) : ℝ) < 4 * #H := by exact_mod_cast quarter
    linarith
  · -- The blocks are interchangeable.
    obtain ⟨v, hv, small⟩ := domains
    exact .inl (real.hasFreeMark room sees lists hC respects passes (Nat.cast_le.1 (enough.trans large.le))
      fun u hu => (hC.card_domain_le hu hv).trans small.le)

end SymmetricActions
