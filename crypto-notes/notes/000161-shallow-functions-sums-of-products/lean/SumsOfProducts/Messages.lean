import SumsOfProducts.Circuits

/-! # Messages (Definition 9.4) -/

noncomputable section

namespace SumsOfProducts

variable {Ω : Type} {ι : Type*}

/-- `Extends c u m 𝒲 𝒦 h 𝒦'` says that at most `h` announcements take the messages from `𝒦` to `𝒦'`. Each is one bit,
which a player with a view in `𝒲` computes from that view and the messages before it. -/
inductive Extends (c u m : ℕ) (𝒲 : Set (Space Ω)) (𝒦 : Set (Ω → 𝔽₂)) : ℕ → Set (Ω → 𝔽₂) → Prop
  | refl {h : ℕ} : Extends c u m 𝒲 𝒦 h 𝒦
  | announce {h : ℕ} {𝒦' : Set (Ω → 𝔽₂)} {W : Space Ω} {q : Ω → 𝔽₂} :
    Extends c u m 𝒲 𝒦 h 𝒦' → W ∈ 𝒲 → q ∈ computed c u m 𝒦' W → Extends c u m 𝒲 𝒦 (h + 1) (insert q 𝒦')

namespace Extends

variable {c c' u m m' h h' : ℕ} {𝒲 𝒲' : Set (Space Ω)} {𝒦 𝒦' 𝒦'' Ψ : Set (Ω → 𝔽₂)}

theorem subset (e : Extends c u m 𝒲 𝒦 h 𝒦') : 𝒦 ⊆ 𝒦' := by
  induction e with
  | refl => exact le_rfl
  | announce _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem mono_length (e : Extends c u m 𝒲 𝒦 h 𝒦') (hh : h ≤ h') : Extends c u m 𝒲 𝒦 h' 𝒦' := by
  induction e generalizing h' with
  | refl => exact refl
  | announce _ hW hq ih =>
    obtain ⟨h', rfl⟩ : ∃ k, h' = k + 1 := ⟨h' - 1, by omega⟩
    exact (ih (by omega)).announce hW hq

/-- The bounds may be raised, and each speaker may be replaced by one who sees more. -/
theorem mono (e : Extends c u m 𝒲 𝒦 h 𝒦') (hc : c ≤ c') (hm : m ≤ m') (h𝒲 : ∀ W ∈ 𝒲, ∃ W' ∈ 𝒲', W ≤ W') (hh : h ≤ h')
    (u_pos : 0 < u := by positivity) (m_pos : 0 < m' := by positivity) : Extends c' u m' 𝒲' 𝒦 h' 𝒦' := by
  refine mono_length ?_ hh
  clear hh
  induction e with
  | refl => exact refl
  | announce _ hW hq ih =>
    obtain ⟨W', hW', le⟩ := h𝒲 _ hW
    exact ih.announce hW' (computed_mono hc hm le_rfl le u_pos m_pos hq)

theorem mono_scale {u' : ℕ} (e : Extends c u m 𝒲 𝒦 h 𝒦') (hu : u ≤ u') : Extends c u' m 𝒲 𝒦 h 𝒦' := by
  induction e with
  | refl => exact refl
  | announce _ hW hq ih => exact ih.announce hW (sums_mono le_rfl le_rfl (Nat.pow_le_pow_left hu c) le_rfl le_rfl hq)

theorem trans (e : Extends c u m 𝒲 𝒦 h 𝒦') (e' : Extends c u m 𝒲 𝒦' h' 𝒦'') : Extends c u m 𝒲 𝒦 (h + h') 𝒦'' := by
  induction e' with
  | refl => exact e.mono_length (by omega)
  | announce _ hW hq ih => exact ih.announce hW hq

/-- The same announcements can be made after any others. -/
theorem after (e : Extends c u m 𝒲 𝒦 h 𝒦') (more : 𝒦 ⊆ 𝒦'') : Extends c u m 𝒲 𝒦'' h (𝒦'' ∪ 𝒦') := by
  induction e with
  | refl => rw [Set.union_eq_left.2 more]; exact refl
  | announce _ hW hq ih =>
    rw [Set.union_insert]
    exact ih.announce hW (computed_mono_view Set.subset_union_right le_rfl hq)

/-- Several conversations can be held one after the other. -/
theorem exists_common [Fintype ι] {𝒦' : ι → Set (Ω → 𝔽₂)} (e : ∀ i, Extends c u m 𝒲 𝒦 h (𝒦' i)) :
    ∃ 𝒦'', Extends c u m 𝒲 𝒦 (Fintype.card ι * h) 𝒦'' ∧ ∀ i, 𝒦' i ⊆ 𝒦'' := by
  classical
  suffices ∀ T : Finset ι, ∃ 𝒦'', Extends c u m 𝒲 𝒦 (T.card * h) 𝒦'' ∧ ∀ i ∈ T, 𝒦' i ⊆ 𝒦'' by
    simpa using this Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨𝒦, refl, by simp⟩
  | insert i T hi ih =>
    obtain ⟨𝒦'', e', all⟩ := ih
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨_, e'.trans ((e i).after e'.subset), fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    exacts [Set.subset_union_right, (all j hj).trans Set.subset_union_left]

/-- A list of computed bits can be read out. -/
theorem of_isList (list : IsList h {q | ∃ W ∈ 𝒲, q ∈ computed c u m 𝒦 W} Ψ) : Extends c u m 𝒲 𝒦 h (𝒦 ∪ Ψ) := by
  classical
  obtain ⟨finite, short, known⟩ := list
  obtain ⟨T, rfl⟩ := finite.exists_finset_coe
  refine mono_length (h := T.card) ?_ (by simpa using short)
  clear short finite
  induction T using Finset.induction_on with
  | empty => simpa using refl
  | insert q T hq ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at known
    obtain ⟨W, hW, mem⟩ := known.1
    rw [Finset.card_insert_of_notMem hq, Finset.coe_insert, Set.union_insert]
    exact (ih known.2).announce hW (computed_mono_view Set.subset_union_left le_rfl mem)

end Extends

end SumsOfProducts
