import SumsOfProducts.Messages
import SumsOfProducts.SharedSpaces
import SumsOfProducts.Views.TensorFamilies

/-!
# Players who hold shares (start of Section 12)

From here on the input has two parts. A player sees the bits `X` only through the parities in a view, and everyone sees
the bits `Y` in full.
-/

noncomputable section

namespace SumsOfProducts

open Submodule

/-! ## Shares -/

section Shares

variable {Ω P P' ι : Type} [Fintype P] [Fintype P']

/-- The functions of which the players with the views `U v` hold shares. The paper calls this set `𝒜`. -/
def shares (c u m : ℕ) (𝒦 : Set (Ω → 𝔽₂)) (U : P → Space Ω) : Set (Ω → 𝔽₂) :=
  {f | ∃ share : P → Ω → 𝔽₂, (∀ v, share v ∈ computed c u m 𝒦 (U v)) ∧ ∑ v, share v = f}

variable {a c c' u m m' N : ℕ} {𝒦 𝒦' S : Set (Ω → 𝔽₂)} {U : P → Space Ω}

theorem zero_mem_shares : 0 ∈ shares c u m 𝒦 U := ⟨0, fun _ => zero_mem_computed, Finset.sum_const_zero⟩

theorem computed_subset_shares (v : P) : computed c u m 𝒦 (U v) ⊆ shares c u m 𝒦 U := fun f hf => by
  classical
  refine ⟨fun v' => if v' = v then f else 0, fun v' => ?_, by simp⟩
  dsimp only
  split_ifs with same
  exacts [same ▸ hf, zero_mem_computed]

theorem shares_mono (hc : c ≤ c') (hm : m ≤ m') (h𝒦 : 𝒦 ⊆ 𝒦') (u_pos : 0 < u := by positivity)
    (m_pos : 0 < m' := by positivity) : shares c u m 𝒦 U ⊆ shares c' u m' 𝒦' U :=
  fun _ ⟨share, known, sum⟩ => ⟨share, fun v => computed_mono hc hm h𝒦 le_rfl u_pos m_pos (known v), sum⟩

/-- The players can add shares without talking. -/
theorem sum_mem_shares {T : Finset ι} {x : ι → Ω → 𝔽₂} (hT : T.card ≤ u ^ a) (h : ∀ i, x i ∈ shares c u m 𝒦 U)
    (u_pos : 0 < u := by positivity) (m_pos : 0 < m := by positivity) : ∑ i ∈ T, x i ∈ shares (a + c) u m 𝒦 U := by
  choose share known sum using h
  exact ⟨fun v => ∑ i ∈ T, share i v, fun v => sum_mem_computed hT fun i _ => known i v,
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => sum i)⟩

theorem span_subset_shares (h : IsList (u ^ a) (shares c u m 𝒦 U) S) (u_pos : 0 < u := by positivity)
    (m_pos : 0 < m := by positivity) : (span 𝔽₂ S : Set (Ω → 𝔽₂)) ⊆ shares (a + c) u m 𝒦 U := fun f hf => by
  obtain ⟨g, held, covers⟩ := h.exists_tuple zero_mem_shares
  obtain ⟨n, few, x, mem, rfl⟩ := exists_terms (span_range_subset_sumsOf g (span_mono covers hf))
  exact sum_mem_shares (by simpa using few) fun i => Set.range_subset_iff.2 held (mem i)

/-- Each player may be replaced by one who sees more. -/
theorem shares_subset_shares {U' : P' → Space Ω} (few : Fintype.card P ≤ u ^ a) (more : ∀ v, ∃ v', U v ≤ U' v')
    (u_pos : 0 < u := by positivity) (m_pos : 0 < m := by positivity) :
    shares c u m 𝒦 U ⊆ shares (a + c) u m 𝒦 U' := by
  rintro _ ⟨share, known, rfl⟩
  refine sum_mem_shares few fun v => ?_
  obtain ⟨v', le⟩ := more v
  exact computed_subset_shares v' (computed_mono_view le_rfl le (known v))

/-- The players can reveal some bits by announcing all their shares of them. -/
theorem reveal_shares [Fintype ι] {x : ι → Ω → 𝔽₂} (h : ∀ i, x i ∈ shares c u m 𝒦 U) :
    ∃ 𝒦', Extends c u m (Set.range U) 𝒦 (Fintype.card ι * Fintype.card P) 𝒦' ∧ ∀ i, x i ∈ 𝒟 𝒦' := by
  choose share known sum using h
  refine ⟨𝒦 ∪ Set.range fun p : ι × P => share p.1 p.2,
    .of_isList (.range (by simp) fun p => ⟨_, ⟨p.2, rfl⟩, known p.1 p.2⟩), fun i => ?_⟩
  rw [← sum]
  exact sum_mem fun v _ => subset_determined (.inr ⟨(i, v), rfl⟩)

end Shares

/-! ## From a view to the functions that it shows -/

section Seen

variable {X : Type} [Fintype X] (Y : Type)

/-- The parity with the given coefficients. -/
def parity : (X → 𝔽₂) →ₗ[𝔽₂] BoolFun (X ⊕ Y) := Fintype.linearCombination 𝔽₂ fun i z => z (.inl i)

theorem parity_apply (g : X → 𝔽₂) (z : X ⊕ Y → 𝔽₂) : parity Y g z = ∑ i, g i * z (.inl i) := by
  simp [parity, Fintype.linearCombination_apply]

/-- The affine functions of the input that a player with the view `U` sees. The paper writes `Û`. -/
def seen (U : View X) : Space (X ⊕ Y → 𝔽₂) := U.map (parity Y) ⊔ affine (Set.range fun i z => z (.inr i))

variable {Y}

theorem seen_mono {U U' : View X} (h : U ≤ U') : seen Y U ≤ seen Y U' := sup_le_sup_right (map_mono h) _

theorem seen_speakers {𝒲 𝒲' : Set (View X)} (h : 𝒲 ⊆ 𝒲') : ∀ W ∈ seen Y '' 𝒲, ∃ W' ∈ seen Y '' 𝒲', W ≤ W' :=
  fun W hW => ⟨W, Set.image_mono h hW, le_rfl⟩

theorem isShared_seen {P : Type} [Finite P] {Δ : ℕ} {V : View X} {U : P → View X} (h : IsShared Δ V U) :
    IsShared Δ (seen Y V) fun v => seen Y (U v) :=
  map_sup_le_sharedPart _ _ h

theorem isTransferSystem_seen {Ξ Θ S : Type} [Finite S] {n Δ : ℕ} {W : Ξ → View X} {F : Ξ → Θ → View X}
    {L : (Fin n → S) → View X} (h : IsTransferSystem Δ W F L) :
    IsTransferSystem Δ (fun ξ => seen Y (W ξ)) (fun ξ θ => seen Y (F ξ θ)) fun s => seen Y (L s) := by
  obtain ⟨classOf, h⟩ := h
  refine ⟨classOf, fun ξ θ p => (map_sup_le_sharedPart _ _ (h ξ θ p)).trans (sharedPart_mono le_rfl le_rfl fun _ => ?_)⟩
  exact le_iInf fun s => le_iInf fun inClass => le_iInf fun label =>
    seen_mono (iInf_le_of_le s (iInf_le_of_le inClass (iInf_le _ label)))

end Seen

end SumsOfProducts
