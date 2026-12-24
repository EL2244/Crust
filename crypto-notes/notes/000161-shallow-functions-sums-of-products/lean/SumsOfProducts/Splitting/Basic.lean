import SumsOfProducts.Messages
import SumsOfProducts.SharedSpaces

/-!
# What it means to split a list among helpers

The owner of a view `V` has a list `Γ` of bits, and the helper `v` sees the part `V ⊓ U v` of that view. The list is
split when the helpers hold shares of every function of it.

The proof of Proposition 9.7 is an induction on the number `j` of layers, and it splits the results of earlier
splittings. So it must know that splitting adds no layer, and `j` is kept exact here.
-/

noncomputable section

namespace SumsOfProducts.Splitting

open Filter Submodule

variable {Ω P P' I G : Type}

/-- The `j`-sums with the parameters `(c, m, t ^ c)`. -/
def sumsAt (j c t m : ℕ) (𝒦 : Set (Ω → 𝔽₂)) (V : Space Ω) : Set (Ω → 𝔽₂) := sums j c m (t ^ c) 𝒦 V

/-- The owner of `V` extends `𝒦` to `𝒦'` by `m` messages of fan-in `m`. -/
def Announces (c t m : ℕ) (V : Space Ω) (𝒦 𝒦' : Set (Ω → 𝔽₂)) : Prop := Extends c t m {V} 𝒦 m 𝒦'

/-- Every function of `Γ` is a sum of shares. A helper's share is a function of the messages and of `m` of its
`j`-sums. -/
def IsSplit (j c t m : ℕ) (V : Space Ω) (U : P → Space Ω) (𝒦 Γ : Set (Ω → 𝔽₂)) : Prop :=
  ∃ Υ : P → Set (Ω → 𝔽₂), (∀ v, IsList m (sumsAt j c t m 𝒦 (V ⊓ U v)) (Υ v)) ∧ 𝒟 Γ ≤ ⨆ v, 𝒟 (𝒦 ∪ Υ v)

/-- After `m` further messages, all the lists `Γ i` are split. -/
def CanSplit (j c t m : ℕ) (V : Space Ω) (U : P → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (Γ : I → Set (Ω → 𝔽₂)) : Prop :=
  ∃ 𝒦', Announces c t m V 𝒦 𝒦' ∧ ∀ i, IsSplit j c t m V U 𝒦' (Γ i)

/-- Proposition 9.7(a), for lists of `j`-sums. -/
def ListsSplit (j : ℕ) : Prop := ∀ c Δ : ℕ, ∃ c', ∀ᶠ t : ℕ in atTop,
  ∀ (Ω P I : Type) [Finite Ω] [Fintype P] [Fintype I] (V : Space Ω) (U : P → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ)
    (Γ : I → Set (Ω → 𝔽₂)), IsShared Δ V U → t ≤ Fintype.card P → Fintype.card I ≤ t ^ c → 0 < m → m ≤ t ^ c →
    (∀ i, IsList m (sumsAt j c t m 𝒦 V) (Γ i)) → CanSplit j c' t (m * t) V U 𝒦 Γ

/-- Proposition 9.7(b), for single `j`-sums. -/
def BitsSplit (j : ℕ) : Prop := ∀ c Δ : ℕ, ∃ c', ∀ᶠ t : ℕ in atTop,
  ∀ (Ω P I : Type) [Finite Ω] [Fintype P] [Fintype I] (V : Space Ω) (U : P → Space Ω) (𝒦 : Set (Ω → 𝔽₂)) (m : ℕ)
    (σ : I → Ω → 𝔽₂), IsShared Δ V U → t ≤ Fintype.card P → Fintype.card I ≤ t ^ c → 0 < m → m ≤ t ^ c →
    (∀ i, σ i ∈ sumsAt j c t m 𝒦 V) → ∃ 𝒦', Announces c' t (m * t) V 𝒦 𝒦' ∧
      ∀ i, ∃ share : P → Ω → 𝔽₂, (∀ v, share v ∈ sumsAt j c' t (m * t) 𝒦' (V ⊓ U v)) ∧ ∑ v, share v = σ i

variable {j c c' t t' m m' M κ : ℕ} {V V' : Space Ω} {U : P → Space Ω} {U' : P' → Space Ω}
  {𝒦 𝒦' 𝒦'' Γ Γ₁ Γ₂ Ψ : Set (Ω → 𝔽₂)}

theorem sumsAt_mono (hc : c ≤ c') (ht : t ≤ t') (hm : m ≤ m') (h𝒦 : 𝒦 ⊆ 𝒦') (hV : V ≤ V') (t_pos : 0 < t') :
    sumsAt j c t m 𝒦 V ⊆ sumsAt j c' t' m' 𝒦' V' :=
  sums_mono hc hm ((Nat.pow_le_pow_left ht c).trans (Nat.pow_le_pow_right t_pos hc)) h𝒦 hV

theorem sumsAt_mono_view (hV : V ≤ V') : sumsAt j c t m 𝒦 V ⊆ sumsAt j c t m 𝒦 V' :=
  sums_mono le_rfl le_rfl le_rfl le_rfl hV

theorem pow_le_of_le_pow (h : t ≤ t' ^ κ) (c : ℕ) : t ^ c ≤ t' ^ (κ * c) :=
  (Nat.pow_le_pow_left h c).trans_eq (pow_mul _ _ _).symm

/-- Passing to a root of the scale only enlarges the constant. -/
theorem sumsAt_rescale (κ_pos : 0 < κ) (h : t ≤ t' ^ κ) : sumsAt j c t m 𝒦 V ⊆ sumsAt j (κ * c) t' m 𝒦 V :=
  sums_mono (Nat.le_mul_of_pos_left c κ_pos) le_rfl (pow_le_of_le_pow h c) le_rfl le_rfl

/-! ## Announcements -/

theorem Announces.subset (h : Announces c t m V 𝒦 𝒦') : 𝒦 ⊆ 𝒦' := Extends.subset h

theorem Announces.mono (h : Announces c t m V 𝒦 𝒦') (hc : c ≤ c') (ht : t ≤ t') (hm : m ≤ m') (t_pos : 0 < t')
    (m_pos : 0 < m') : Announces c' t' m' V 𝒦 𝒦' :=
  (Extends.mono_scale h ht).mono hc hm (fun W hW => ⟨W, hW, le_rfl⟩) hm t_pos m_pos

theorem Announces.trans (h : Announces c t m V 𝒦 𝒦') (h' : Announces c' t m' V 𝒦' 𝒦'') (total : m + m' ≤ M)
    (t_pos : 0 < t) (M_pos : 0 < M) : Announces (c + c') t M V 𝒦 𝒦'' :=
  ((Extends.mono h (by omega) (by omega) (fun W hW => ⟨W, hW, le_rfl⟩) le_rfl t_pos M_pos).trans
    (Extends.mono h' (by omega) (by omega) (fun W hW => ⟨W, hW, le_rfl⟩) le_rfl t_pos M_pos)).mono_length total

theorem Announces.exists_common [Fintype G] [Nonempty G] {𝒦' : G → Set (Ω → 𝔽₂)} (h : ∀ g, Announces c t m V 𝒦 (𝒦' g))
    (total : Fintype.card G * m ≤ M) (t_pos : 0 < t) (M_pos : 0 < M) :
    ∃ 𝒦'', Announces c t M V 𝒦 𝒦'' ∧ ∀ g, 𝒦' g ⊆ 𝒦'' :=
  (Extends.exists_common h).imp fun _ ⟨e, all⟩ =>
    ⟨e.mono le_rfl ((Nat.le_mul_of_pos_left m Fintype.card_pos).trans total) (fun W hW => ⟨W, hW, le_rfl⟩) total t_pos
      M_pos, all⟩

/-! ## Split lists -/

theorem IsSplit.mono (h : IsSplit j c t m V U 𝒦 Γ) (hc : c ≤ c') (ht : t ≤ t') (hm : m ≤ m') (h𝒦 : 𝒦 ⊆ 𝒦')
    (t_pos : 0 < t') : IsSplit j c' t' m' V U 𝒦' Γ :=
  h.imp fun _ ⟨lists, splits⟩ => ⟨fun v => (lists v).mono hm (sumsAt_mono hc ht hm h𝒦 le_rfl t_pos),
    splits.trans (iSup_mono fun _ => determined_mono (Set.union_subset_union_left _ h𝒦))⟩

/-- The helpers may be replaced by others who see at least as much, and further helpers may stand idle. -/
theorem IsSplit.recast (h : IsSplit j c t m V U' 𝒦 Γ) (role : P' ↪ P) (sees : ∀ v, U' v ≤ U (role v)) :
    IsSplit j c t m V U 𝒦 Γ := by
  obtain ⟨Υ, lists, splits⟩ := h
  refine ⟨Function.extend role Υ fun _ => ∅, fun v => ?_,
    splits.trans (iSup_le fun v => le_iSup_of_le (role v) (by rw [role.injective.extend_apply]))⟩
  by_cases busy : ∃ v', role v' = v
  · obtain ⟨v, rfl⟩ := busy
    rw [role.injective.extend_apply]
    exact (lists v).mono le_rfl (sumsAt_mono_view (inf_le_inf_left V (sees v)))
  · rw [Function.extend_apply' _ _ _ busy]
    exact .empty

/-- If two lists are split among two sets of helpers, then both together are split among the pairs of helpers. -/
theorem IsSplit.pair [Finite Ω] (h : IsSplit j c t m V U 𝒦 Γ₁) (h' : IsSplit j c' t m' V U' 𝒦 Γ₂)
    (known : Γ ⊆ 𝒟 (Γ₁ ∪ Γ₂)) (total : m + m' ≤ M) (t_pos : 0 < t) :
    IsSplit j (c + c') t M V (fun v : P × P' => U v.1 ⊔ U' v.2) 𝒦 Γ := by
  obtain ⟨Υ, lists, splits⟩ := h
  obtain ⟨Υ', lists', splits'⟩ := h'
  refine ⟨fun v => Υ v.1 ∪ Υ' v.2, fun v => IsList.mono (.union ?_ ?_) total le_rfl, (determined_le known).trans ?_⟩
  · exact (lists v.1).mono le_rfl
      (sumsAt_mono (by omega) le_rfl (by omega) le_rfl (inf_le_inf_left V le_sup_left) t_pos)
  · exact (lists' v.2).mono le_rfl
      (sumsAt_mono (by omega) le_rfl (by omega) le_rfl (inf_le_inf_left V le_sup_right) t_pos)
  rw [determined_union]
  refine (mul_le_mul' splits splits').trans ?_
  rw [iSup_mul]
  refine iSup_le fun v => (mul_iSup _ _).trans_le (iSup_le fun v' => le_iSup_of_le (v, v') ?_)
  exact mul_le_determined (determined_mono (Set.union_subset_union_right _ Set.subset_union_left))
    (determined_mono (Set.union_subset_union_right _ Set.subset_union_right))

/-- A gate whose arguments are split is a sum of gates, one for each helper. -/
theorem IsSplit.exists_shares [Finite Ω] [Fintype P] (h : IsSplit j c t m V U 𝒦 Γ) {f : Ω → 𝔽₂}
    (known : f ∈ 𝒟 (𝒦 ∪ Γ)) :
    ∃ share : P → Ω → 𝔽₂, (∀ v, share v ∈ gates m 𝒦 (sumsAt j c t m 𝒦 (V ⊓ U v))) ∧ ∑ v, share v = f := by
  obtain ⟨Υ, lists, splits⟩ := h
  obtain ⟨share, own, sum⟩ := mem_iSup_iff_shares.1 (determined_union_le_iSup 𝒦 splits known)
  exact ⟨share, fun v => ⟨Υ v, lists v, determined_mono (Set.union_subset Set.subset_union_left le_rfl) (own v)⟩, sum⟩

/-- The owner of the view is the announcer of Section 2: it reads out the digest. -/
theorem canSplit_of_digest [Nonempty P] {Γ : I → Set (Ω → 𝔽₂)} (layers : j ≤ c + 1) (t_pos : 0 < t) (m_pos : 0 < m)
    (digest : IsList m (sumsAt j c t m 𝒦 V) Ψ)
    (serves : ∀ i, ∃ Υ : P → Set (Ω → 𝔽₂),
      (∀ v, IsList m (sumsAt j c t m 𝒦 (V ⊓ U v)) (Υ v)) ∧ 𝒟 (Γ i) ≤ 𝒟 Ψ ⊔ ⨆ v, 𝒟 (Υ v)) :
    CanSplit j c t m V U 𝒦 Γ := by
  refine ⟨𝒦 ∪ Ψ, Extends.of_isList (digest.mono le_rfl fun q hq =>
    ⟨V, rfl, sums_subset_computed layers le_rfl le_rfl le_rfl le_rfl le_rfl t_pos m_pos hq⟩), fun i => ?_⟩
  obtain ⟨Υ, lists, splits⟩ := serves i
  obtain ⟨anyone⟩ := ‹Nonempty P›
  exact ⟨Υ, fun v => (lists v).mono le_rfl (sumsAt_mono le_rfl le_rfl le_rfl Set.subset_union_left le_rfl t_pos),
    splits.trans <| sup_le (le_iSup_of_le anyone (determined_mono fun _ h => .inl (.inr h)))
      (iSup_mono fun _ => determined_mono Set.subset_union_right)⟩

end SumsOfProducts.Splitting
