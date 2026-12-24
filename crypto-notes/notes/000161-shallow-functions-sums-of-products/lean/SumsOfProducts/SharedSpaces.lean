import SumsOfProducts.Definitions
import SumsOfProducts.Tools.Counting

/-!
# Shared spaces (Definitions 9.5 and 10.2)

These are the two conditions that the protocol imposes on the views. Splitting needs a view that is spanned by parities
which nearly all its helpers see: this is "each bit is on one forehead", for subspaces. Gathering needs a transfer
system.
-/

noncomputable section

namespace SumsOfProducts

open Submodule

variable {M M' P P' : Type} [AddCommGroup M] [Module 𝔽₂ M] [AddCommGroup M'] [Module 𝔽₂ M']

/-- The span of the vectors of `V` that at most `Δ` of the views `U v` miss. -/
def sharedPart (Δ : ℕ) (V : Submodule 𝔽₂ M) (U : P → Submodule 𝔽₂ M) : Submodule 𝔽₂ M :=
  span 𝔽₂ {g | g ∈ V ∧ {v | g ∉ U v}.ncard ≤ Δ}

/-- Definition 9.5. The space `V` is `Δ`-shared by the views `U v`. -/
def IsShared (Δ : ℕ) (V : Submodule 𝔽₂ M) (U : P → Submodule 𝔽₂ M) : Prop := V ≤ sharedPart Δ V U

/-- Definition 10.2. A collector has a tuple `s` of `n` labels and the view `L s`. Each old player `ξ`, who has the view
`W ξ`, sorts the collectors into classes `θ`, and each class has an intermediary with the view `F ξ θ`. For each place
`p` in the tuple, the intermediary can cut the old parities into pieces, and a collector of the class misses a piece
only if its label in that place is one of `Δ`. -/
def IsTransferSystem {Ξ Θ S : Type} {n : ℕ} (Δ : ℕ) (W : Ξ → Submodule 𝔽₂ M) (F : Ξ → Θ → Submodule 𝔽₂ M)
    (L : (Fin n → S) → Submodule 𝔽₂ M) : Prop :=
  ∃ classOf : Ξ → (Fin n → S) → Θ, ∀ ξ θ p,
    W ξ ≤ sharedPart Δ (F ξ θ) fun label : S => ⨅ (s) (_ : classOf ξ s = θ) (_ : s p = label), L s

variable {Δ Δ' d : ℕ} {V V' W : Submodule 𝔽₂ M} {U U' : P → Submodule 𝔽₂ M}

theorem sharedPart_le : sharedPart Δ V U ≤ V := span_le.2 fun _ h => h.1

/-- Lemma 9.6(a). -/
theorem isShared_sharedPart : IsShared Δ (sharedPart Δ V U) U := span_mono fun _ h => ⟨subset_span h, h.2⟩

variable [Finite P]

/-- Lemma 9.6(a). -/
theorem sharedPart_mono (hΔ : Δ ≤ Δ') (hV : V ≤ V') (hU : ∀ v, U v ≤ U' v) : sharedPart Δ V U ≤ sharedPart Δ' V' U' :=
  span_mono fun _ h => ⟨hV h.1, (h.2.trans hΔ).trans' (Set.ncard_le_ncard fun v out mem => out (hU v mem))⟩

/-- Lemma 9.6(b). Teams can act as players if nobody is on more than `d` teams. A team sees what all its members see. -/
theorem IsShared.teams [Finite P'] (h : IsShared Δ V U) (team : P' → Set P) (few : ∀ v, {k | v ∈ team k}.ncard ≤ d) :
    IsShared (Δ * d) V fun k => ⨅ v ∈ team k, U v := by
  refine le_trans h (span_mono fun g ⟨mem, missed⟩ => ⟨mem, ?_⟩)
  obtain ⟨T, hT⟩ := (Set.toFinite {v | g ∉ U v}).exists_finset_coe
  rw [← hT, Set.ncard_coe_finset] at missed
  refine (Set.ncard_le_ncard fun k hk => ?_).trans
    ((ncard_biUnion_le (s := T) fun v _ => few v).trans (Nat.mul_le_mul_right d missed))
  obtain ⟨v, member, out⟩ : ∃ v ∈ team k, g ∉ U v := by simpa [mem_iInf] using hk
  exact Set.mem_iUnion₂.2 ⟨v, by rwa [← Finset.mem_coe, hT], member⟩

/-- Lemma 9.6(c). Sharing survives a linear map, and the addition of a space that everyone sees. -/
theorem map_sup_le_sharedPart (φ : M →ₗ[𝔽₂] M') (Y : Submodule 𝔽₂ M') (h : W ≤ sharedPart Δ V U) :
    W.map φ ⊔ Y ≤ sharedPart Δ (V.map φ ⊔ Y) fun v => (U v).map φ ⊔ Y := by
  refine sup_le ((map_mono h).trans ((map_span_le _ _ _).2 fun g ⟨mem, missed⟩ => subset_span ?_))
    fun y hy => subset_span ⟨mem_sup_right hy, by simp [mem_sup_right hy]⟩
  exact ⟨mem_sup_left (mem_map_of_mem mem),
    missed.trans' (Set.ncard_le_ncard fun v out mem => out (mem_sup_left (mem_map_of_mem mem)))⟩

end SumsOfProducts
