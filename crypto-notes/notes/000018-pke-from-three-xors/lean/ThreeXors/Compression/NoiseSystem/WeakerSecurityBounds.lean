import ThreeXors.Compression.NoiseSystem.SystemWithCoins

/-! # Weakening the parameters of a noise system

A secure noise system stays secure against smaller circuits and with a larger bound on the advantage. Its parameters p
and Z₀ can be raised, and its compression exponent lowered. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

variable {p p' a a' ℓ ℓ' S S' : ℕ} {ε ε' : ℝ}

theorem BlockSystem.Secure.mono {X : Type} [Fintype X] [DecidableEq X] {d σ Z : ℕ} {C : BlockSystem X p d σ Z}
    (h : C.Secure S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : C.Secure S' ε' :=
  ⟨⟨fun j m hm η hη => (h.blocks.inv j m hm η hη).mono hS hε, fun j a ha => (h.blocks.switch j a ha).mono hS hε⟩,
    Indist.mono h.coins hS hε⟩

theorem HasBlockSystem.mono (h : HasBlockSystem p a ℓ S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : HasBlockSystem p a ℓ S' ε' :=
  let ⟨X, _, _, d, σ, C, card, pos, saving, secure⟩ := h
  ⟨X, _, _, d, σ, C, card, pos, saving, secure.mono hS hε⟩

/-- The parameters `p` and `a` can be raised, and the compression exponent lowered. -/
theorem HasBlockSystem.weaken (h : HasBlockSystem p a ℓ S ε) (hp : p ≤ p') (ha : a ≤ a') (hℓ : ℓ' ≤ ℓ) :
    HasBlockSystem p' a' ℓ' S ε := by
  obtain ⟨X, _, _, d, σ, C, card, pos, saving, secure⟩ := h
  have less : (1 : ℝ) / 2 ^ p' ≤ 1 / 2 ^ p := by gcongr; exact one_le_two
  have more : 2 ^ a ≤ 2 ^ a' := Nat.pow_le_pow_right two_pos ha
  exact ⟨X, _, _, d, σ, { C with
    biased := ⟨C.biased.one, fun j x => less.trans (C.biased.zero j x)⟩
    dense x := less.trans (C.dense x)
    products_le := C.products_le.trans hp
    selected x := less.trans (C.selected x)
    ind_circ := C.ind_circ.mono more
    sel_circ := C.sel_circ.mono more
    len_le := C.len_le.trans more
    len_le' := C.len_le'.trans more }, card.trans ha, pos, le_trans (by gcongr) saving,
    secure.blocks, secure.coins⟩

end Pke.BiasedNoise
