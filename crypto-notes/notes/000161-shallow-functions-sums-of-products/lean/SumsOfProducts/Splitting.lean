import SumsOfProducts.Splitting.Tree

/-!
# Splitting among helpers (Section 9.2)

The game of Section 2 is played inside one view, with the view's owner as the announcer, and for gates whose arguments
the owner has computed by a constant number of layers. The induction on the layers is in the folder `Splitting`. This
file states its result in the form in which it is used, where the number of layers is just one more constant.
-/

noncomputable section

namespace SumsOfProducts

open Filter Splitting

/-- **Proposition 9.7(a).** The owner of the view `V` has polynomially many lists of `m` bits, and at least
`u ^ (1 / κ)` helpers who share that view. After the owner has announced `m u` bits, the helpers hold shares of every
function of every list. -/
theorem split_lists (c Δ κ : ℕ) : ∃ c', ∀ᶠ u : ℕ in atTop,
    ∀ (Ω P I : Type) [Finite Ω] [Fintype P] [Fintype I] (V : Space Ω) (U : P → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ)
      (Γ : I → Set (Ω → 𝔽₂)),
      IsShared Δ V U → u ≤ Fintype.card P ^ κ → Fintype.card I ≤ u ^ c → 0 < m → m ≤ u ^ c →
      (∀ i, IsList m (computed c u m 𝒦 V) (Γ i)) →
      ∃ 𝒦', Extends c' u (m * u) {V} 𝒦 (m * u) 𝒦' ∧ ∀ i, ∃ Υ : P → Set (Ω → 𝔽₂),
        (∀ v, IsList (m * u) (computed c' u (m * u) 𝒦' (V ⊓ U v)) (Υ v)) ∧ 𝒟 (Γ i) ≤ ⨆ v, 𝒟 (𝒦' ∪ Υ v) := by
  obtain ⟨c', split⟩ := listsSplit (c + 1) (2 * (κ + 1) * c) Δ
  refine ⟨c + c', ?_⟩
  filter_upwards [eventually_exists_root κ.succ_pos (split.and (eventually_gt_atTop 1)), eventually_gt_atTop 0]
    with u ⟨t, ⟨split, ht⟩, _, lower, upper⟩ u_pos Ω P I _ _ _ V U 𝒦 m Γ shared helpers few m_pos short lists
  have scale : t ≤ u := (Nat.le_self_pow κ.succ_ne_zero t).trans lower
  have enough : t ≤ Fintype.card P := not_lt.1 fun fewer =>
    not_le.2 (Nat.pow_lt_pow_right ht κ.lt_succ_self) (lower.trans (helpers.trans (Nat.pow_le_pow_left fewer.le κ)))
  obtain ⟨𝒦', said, isSplit⟩ := split Ω P I V U 𝒦 m Γ shared enough (few.trans (pow_le_of_le_pow upper c)) m_pos
    (short.trans (pow_le_of_le_pow upper c)) fun i => (lists i).mono le_rfl (sumsAt_rescale (by omega) upper)
  have length := Nat.mul_le_mul_left m scale
  refine ⟨𝒦', said.mono (by omega) scale length u_pos (by positivity), fun i => ?_⟩
  obtain ⟨Υ, own, splits⟩ := (isSplit i).mono (Nat.le_add_left c' c) scale length le_rfl u_pos
  exact ⟨Υ, fun v => (own v).mono le_rfl (sums_mono_layers (by omega) (by positivity) (by positivity)), splits⟩

/-- **Proposition 9.7(b).** In the same way the helpers obtain shares of polynomially many bits. -/
theorem split_bits (c Δ κ : ℕ) : ∃ c', ∀ᶠ u : ℕ in atTop,
    ∀ (Ω P I : Type) [Finite Ω] [Fintype P] [Fintype I] (V : Space Ω) (U : P → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ)
      (σ : I → Ω → 𝔽₂),
      IsShared Δ V U → u ≤ Fintype.card P ^ κ → Fintype.card I ≤ u ^ c → 0 < m → m ≤ u ^ c →
      (∀ i, σ i ∈ computed c u m 𝒦 V) →
      ∃ 𝒦', Extends c' u (m * u) {V} 𝒦 (m * u) 𝒦' ∧ ∀ i, ∃ share : P → Ω → 𝔽₂,
        (∀ v, share v ∈ computed c' u (m * u) 𝒦' (V ⊓ U v)) ∧ ∑ v, share v = σ i := by
  obtain ⟨c', split⟩ := split_lists c Δ κ
  refine ⟨c' + 1, ?_⟩
  filter_upwards [split, eventually_gt_atTop 0]
    with u split u_pos Ω P I _ _ _ V U 𝒦 m σ shared helpers few m_pos short bits
  obtain ⟨𝒦', said, isSplit⟩ :=
    split Ω P I V U 𝒦 m (fun i => {σ i}) shared helpers few m_pos short fun i => .singleton m_pos (bits i)
  refine ⟨𝒦', said.mono c'.le_succ le_rfl (fun W hW => ⟨W, hW, le_rfl⟩) le_rfl, fun i => ?_⟩
  obtain ⟨share, own, sum⟩ :=
    IsSplit.exists_shares (j := c' + 1) (c := c') (t := u) (isSplit i) (subset_determined (.inr rfl))
  exact ⟨share, fun v => gates_subset_computed u_pos (by positivity) (own v), sum⟩

end SumsOfProducts
