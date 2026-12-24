import BlockCiphers.SumsOfProducts.NumberOnTheForehead.OneLevelOfMerging

/-! For suitable groups of players, a product of `m ^ h` units is a sum of products that have one factor per player
(`exists_groups`). The proof is by induction on the number `h` of levels. The word of the final unit is guessed, and
another player verifies the guess. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

theorem Params.Valid.one_le_γ {p : Params} (hp : p.Valid) : 1 ≤ p.γ := by
  have hlam : 1 ≤ p.lam := Nat.pos_of_ne_zero fun h => by simpa [h] using hp.load_field
  exact (Nat.mul_pos hlam (by omega)).trans_le hp.growth

section Algebra
variable {K Y R P : Type} [Field K] [CommRing R] [Algebra K R] [DecidableEq P] (μ : Gauge K Y R)
  (C : P → Subalgebra K R) {S T : Finset P}

/-- The set of players can be enlarged by giving each additional player the factor one. -/
theorem prod_atom_mono (h : T ⊆ S) : ∏ v ∈ T, μ.atom (C v).toSubmodule ⊆ ∏ v ∈ S, μ.atom (C v).toSubmodule := by
  rw [← Finset.prod_sdiff h]
  refine Set.subset_mul_right _ (Set.one_subset.1 ((Finset.prod_const_one (s := S \ T)).superset.trans ?_))
  exact Set.finsetProd_subset_finsetProd _ _ _ fun v _ => μ.one_subset_atom (one_le_toSubmodule _)

/-- Multiplication of two families that belong to the same player. -/
theorem red_prod_atom_mul {v : P} (hv : v ∈ S) :
    Red ((∏ v ∈ S, μ.atom (C v).toSubmodule) * μ.atom (C v).toSubmodule) (∏ v ∈ S, μ.atom (C v).toSubmodule) 0 1 := by
  rw [← Finset.prod_erase_mul S _ hv, mul_assoc]
  exact ((μ.red_mul _ _).mono_right (μ.atom_mono (mul_le_toSubmodule le_rfl le_rfl))).mul_left _

end Algebra

variable {K Y Ω P : Type} [Field K] [Fintype K] [DecidableEq P] (μ : Gauge K Y (Ω → K)) {p : Params} {V : ℕ}

/-- The final unit: one guesses the word hidden from `p₁`, and `p₀` verifies the guess. -/
theorem red_unit_singleton {lam : ℕ} (hK : Fintype.card K ≤ 2 ^ lam) (C : P → Subalgebra K (Ω → K)) {S : Finset P}
    {p₀ p₁ : P} (h₀ : p₀ ∈ S) (h₁ : p₁ ∈ S) (hne : p₀ ≠ p₁) :
    Red (unit μ C S {p₁} V) (∏ v ∈ S, μ.atom (C v).toSubmodule) (lam * V) 1 := by
  refine .iUnion fun w => .iUnion fun hw => ?_
  have hw₀ (i) : w p₁ i ∈ C p₀ :=
    known_le C (Set.mem_sdiff_singleton.2 ⟨h₀, hne⟩) (hw p₁ (Finset.mem_singleton_self _) i).2
  have red := μ.red_guess hK (known C ({p₁} : Finset P)).toSubmodule hw₀
  rw [Fintype.card_fin] at red
  rw [Finset.prod_singleton]
  refine red.mono_right (.trans ?_ (prod_atom_mono μ C (T := {p₀, p₁}) (by simp [Finset.insert_subset_iff, h₀, h₁])))
  rw [Finset.prod_pair hne]
  exact Set.mul_subset_mul_left (μ.atom_mono (known_le C (by simp)))

theorem exists_groups [CharP K 2] (hp : p.Valid) (hK : Fintype.card K = 2 ^ p.lam) (C : P → Subalgebra K (Ω → K))
    (h : ℕ) (hg : h * p.q ≤ p.g) (hu : p.m ^ h ≤ p.u) (hV : 1 ≤ V) (hV' : p.γ ^ h * V ≤ p.Vmax) (S : Finset P)
    (hS : 2 + h * (p.m * p.q) ≤ S.card) :
    ∃ G : (Fin h → Fin p.m) → Finset P, (∀ σ, G σ ⊆ S ∧ (G σ).card ≤ 1 + h * p.q) ∧
      Red (∏ σ, unit μ C S (G σ) V) (∏ v ∈ S, μ.atom (C v).toSubmodule)
        (2 * p.m ^ h * p.c₁ + (h * (p.m * p.q) + 1) * (p.lam * (p.γ ^ h * V)))
        (2 * p.m ^ h * p.σ₁ + h * (2 * (p.m * p.q) + 1) + 1) := by
  induction h generalizing V S with
  | zero =>
    obtain ⟨p₀, h₀, p₁, h₁, hne⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
    refine ⟨fun _ => {p₁}, fun _ => by simpa using h₁, ?_⟩
    rw [Fintype.prod_unique]
    exact (red_unit_singleton μ hK.le C h₀ h₁ hne).mono (by simp) (by simp)
  | succ h ih =>
    have hm := hp.two_le_m
    have hq := hp.one_le_q
    have hγ := hp.one_le_γ
    rw [Nat.succ_mul] at hg hS
    rw [pow_succ, mul_assoc] at hV'
    replace hu : p.m ^ h ≤ p.u := (Nat.pow_le_pow_right (by omega) h.le_succ).trans hu
    have hVγ : V ≤ p.γ ^ h * (p.γ * V) :=
      (Nat.le_mul_of_pos_left V hγ).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hγ))
    obtain ⟨B, hB⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin p.m × Fin p.q) (s := S) (by simp; omega)
    have hT : Finset.univ.map B ⊆ S := fun v hv => hB (by simpa using hv)
    have hcard : 2 + h * (p.m * p.q) ≤ (S \ Finset.univ.map B).card := by
      rw [Finset.card_sdiff_of_subset hT]
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      omega
    obtain ⟨G, hG, red⟩ := ih (by omega) hu (Nat.mul_pos hγ hV) hV' _ hcard
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.1 (show 0 < (S \ Finset.univ.map B).card by omega)
    have level := red_level μ (C := C) hp hK hV (hVγ.trans hV') (S₀ := ↑(S \ Finset.univ.map B)) B.injective (by simp)
      (J := Fin h → Fin p.m) (by simpa using hu) (fun σ => (hG σ).1) (fun σ => (hG σ).2.trans (by omega)) hp₀
    rw [show ↑(S \ Finset.univ.map B) ∪ Set.range B = ↑S by
      have hB' : Set.range B ⊆ ↑S := by simpa using hB
      ext v
      by_cases hv : v ∈ Set.range B
      · exact ⟨fun _ => hB' hv, fun _ => .inr hv⟩
      · exact ⟨fun h => h.elim (fun h => (Finset.mem_sdiff.1 h).1) (absurd · hv),
          fun h => .inl (Finset.mem_sdiff.2 ⟨h, fun q => hv (by simpa using q)⟩)⟩] at level
    refine ⟨fun σ => G (Fin.init σ) ∪ Finset.univ.image fun j => B (σ (Fin.last h), j), fun σ => ⟨?_, ?_⟩, ?_⟩
    · exact Finset.union_subset ((hG _).1.trans Finset.sdiff_subset) fun v hv => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        exact hB ⟨_, rfl⟩
    · refine (Finset.card_union_le _ _).trans ((add_le_add (hG _).2 Finset.card_image_le).trans_eq ?_)
      simp [add_assoc, Nat.succ_mul]
    · rw [← (Fin.snocEquiv fun _ => Fin p.m).prod_comp, Fintype.prod_prod_type_right, ← Finset.prod_sdiff hT,
        Finset.prod_map]
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last]
      refine (level.trans (((red.mul_right _).trans (red_prod_atom_mul μ C hp₀)).mul_right _)).mono ?_ ?_ <;>
        simp only [Fintype.card_fun, Fintype.card_fin, pow_succ, Nat.succ_mul h, mul_assoc (p.γ ^ h)]
      · have h1 := Nat.mul_le_mul_right (p.m ^ h * p.c₁) hm
        have h2 := Nat.mul_le_mul_left (p.m * p.q * p.lam) hVγ
        linarith
      · have h1 := Nat.mul_le_mul_right (p.m ^ h * p.σ₁) hm
        linarith

end Pke.Keys.Forehead
