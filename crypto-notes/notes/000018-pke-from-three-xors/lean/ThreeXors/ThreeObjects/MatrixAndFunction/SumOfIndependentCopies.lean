import ThreeXors.Background.Garbling.MaskedGateRows
import ThreeXors.Background.Probability.XorLemmaForGenerators
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.PublicKeys.CompressingObfuscator.IndependentCopies
import ThreeXors.ThreeObjects.MatrixAndFunction.CircuitForOneEntry
import ThreeXors.ThreeObjects.MatrixAndFunction.SecurityOfWeakFunction

/-! # From a composed generator to the matrix and the function

The steps "Small advantage", "Part (a)" and "Part (b)" in the proof of Theorem 17.2. Start with a composed generator
whose advantage is 1/4, and add up independent copies to make the advantage small. Using the same public indices with
fresh seeds for every row gives a pseudorandom lookup matrix (`lookup_matrix_of_composed`). Taking the seeds as a key
gives a shallow generalized weak PRF (`weak_prf_of_composed`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Split
open Pke.Keys

/-- **Lemma 12.7(d).** A function of multiplicative depth D and width 2^s has a branching program of size 2^((2s +
4)D). -/
theorem hasProg_of_tower {α : Type} [Bits α] {g : α → F2} {D s : ℕ} (h : HasTower g D (2 ^ s)) :
    HasProg g (2 ^ ((2 * s + 4) * D)) := by
  refine h.hasProg.mono ?_
  rw [pow_mul, pow_add, pow_mul']
  exact Nat.pow_le_pow_left (by nlinarith [Nat.two_pow_pos s]) D

end Pke.Split

namespace Pke.LookupMatrices
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.Split Pke.LocalGenerators Pke.WeakPrfs Pke.WeakPrfs.Lin

/-! ## Small advantage -/

/-- Equation (17.1). If a composed generator has advantage 1/4, then the sum of ν independent copies has advantage 2^-E,
given all their public indices. This is the XOR lemma, applied after numbering the outputs. -/
theorem sum_of_composed_pseudorandom {K La b n p ν E S S' : ℕ} {G : ComposedMap (Fin p) (Fin K) (Fin La) b n}
    (h : Pseudorandom (2 ^ S) (1 / 4) fun ω : V p × (V b → F2) => (ω.1, G.outputBits ω.1 ω.2))
    (hν : ν ≤ 2 ^ n) (hE : E + n + 3 ≤ ν) (hS : S' + 6 * E + 14 * n + 30 ≤ S) :
    Pseudorandom (2 ^ S') (1 / 2 ^ E) fun ω : (Fin ν → V p) × (Fin ν → V b → F2) => (ω.1, G.sumOfCopies ω.1 ω.2) := by
  obtain ⟨e⟩ : Nonempty (V n ≃ Fin (2 ^ n)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  have numbered := h.map_proj (f := fun y : V p × (V n → F2) => (y.1, fun j => y.2 (e.symm j))) (by fun_prop)
    (law_pair_unif law_id fun _ => law_restrict e.symm.injective)
  have summed := xor_lemma_for_generators (V p × (V b → F2)) (V p) (2 ^ n) ν n E S S' (fun ω => ω.1)
    (fun ω j => G.outputBits ω.1 ω.2 (e.symm j)) le_rfl hν hE hS ((law_fst fun w : V p => w).trans law_id) numbered
  have unnumbered := summed.map_proj (f := fun y : (Fin ν → V p) × V (2 ^ n) => (y.1, fun x => y.2 (e x)))
    (by fun_prop) (law_pair_unif law_id fun _ => law_restrict e.injective)
  have paired : (law fun (ω : (Fin ν → V p) × (Fin ν → V b → F2)) i => (ω.1 i, ω.2 i)) = unif _ :=
    law_bijective (Equiv.arrowProdEquivProdArrow (Fin ν) (fun _ => V p) fun _ => V b → F2).symm.bijective
  have result := unnumbered.comp_key paired
  unfold ComposedMap.sumOfCopies
  simpa only [Finset.sum_apply, Equiv.symm_apply_apply] using result

/-! ## The lookup matrix -/

/-- The layout of Definition 17.1. If 2^(2n) rows that share their public indices are pseudorandom together, then 2^n of
their addresses form a lookup matrix. -/
theorem lookup_matrix_of_pseudorandom_rows {K La z n N p ν L : ℕ} {G : ComposedMap (Fin p) (Fin K) (Fin La) z N}
    (hL : La ≤ z) (hN : n ≤ N) (hν : ν ≤ 2 ^ z)
    (rows : Pseudorandom (2 ^ L) (lv L) fun ω : (Fin ν → V p) × (V n × V n → Fin ν → V z → F2) =>
      (ω.1, fun r => G.sumOfCopies ω.1 (ω.2 r))) :
    HasLookupMatrix n K z z z L := by
  -- Forget the public indices and the other addresses.
  obtain ⟨e⟩ : Nonempty (V n ↪ V N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right two_pos hN)
  have entries := (rows.map_proj IsProj.id.snd ((law_snd fun y => y).trans law_id)).uncurry.restrict
    (Function.injective_id.prodMap e.injective)
  -- Read the public indices and the seeds from one string, and pad the function indices to z bits.
  let Coins := (Fin ν → V p) × (V n × V n → Fin ν → V z → F2)
  obtain ⟨read, -, uniform⟩ := exists_isProj_law_eq_unif (X := Coins) (Y := V (len Coins)) (by simp)
  refine ⟨len Coins, ν, fun key i x => G.ptr ((read key).1 i) (e x),
    fun key i x => Function.extend (Fin.castLE hL) (G.lab ((read key).1 i) (e x)) 0, fun y => G.Φ (y ∘ Fin.castLE hL),
    fun key i r => (read key).2 r i, hν, ?_⟩
  simp only [Function.extend_comp (Fin.castLE_injective hL)]
  exact entries.comp_key uniform

/-- **Theorem 17.2(a),** from a composed generator. A row is the sum of ν = L + 6n + 6 copies, restricted to 2^n
addresses, and has advantage 2^-(L + 2n). The 2^(2n) rows are replaced by uniform strings one at a time (Lemma
12.24). -/
theorem lookup_matrix_of_composed {K La D s z n p S c L : ℕ}
    (composed : HasComposedGenerator K La D (2 ^ s) z (4 * n + 3) p (2 ^ S) (2 ^ (c * n)) (1 / 4))
    (hn : 4 ≤ n) (hK : K ≤ n) (hL : La ≤ z) (hz : z ≤ n) (hd : (2 * s + 4) * D ≤ n)
    (hν : L + 6 * n + 6 ≤ 2 ^ z) (hS : 7 * L + c * n + 100 * n ≤ S) : HasLookupMatrix n K z z z L := by
  obtain ⟨ptr, lab, Φ, depth, hH, secure⟩ := composed
  let G : ComposedMap _ _ _ _ _ := ⟨ptr, lab, Φ⟩
  have copies_le := hν.trans (Nat.pow_le_pow_right two_pos hz)
  have row := sum_of_composed_pseudorandom (G := G) (E := L + 2 * n) (S' := L + 1 + (c + 8) * n) secure
    (copies_le.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) (by rw [add_mul]; omega)
  -- While one row is replaced, the entries of the others are computed from the public indices.
  have hΦ : HasCirc (fun y : V La × V K => Φ y.1 y.2) ((2 ^ n + 1) ^ 2 * (La + K + 3)) :=
    ((hasProg_of_tower depth).mono (Nat.pow_le_pow_right two_pos hd)).hasCirc.mono (by simp)
  have room {t : ℕ} (ht : 2 * t + 1 ≤ 2 ^ ((c + 8) * n)) : 2 ^ L + (2 * 2 ^ L + 1) * t ≤ 2 ^ (L + 1 + (c + 8) * n) :=
    le_trans (by rw [pow_succ]; nlinarith [Nat.two_pow_pos L]) (mul_le_pow_add le_rfl ht)
  have rows := Pseudorandom.shared (ι := V n × V n) (P := G.sumOfCopies) row
    (localCirc_row_of_fixed_seeds (G := G) hΦ hH) (room (size_of_entry_le hn hK (hL.trans hz) hz copies_le le_rfl))
  refine lookup_matrix_of_pseudorandom_rows hL (by omega) hν (rows.mono le_rfl (le_of_eq ?_))
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, lv]
  push_cast
  field_simp
  ring

/-! ## The weak pseudorandom function -/

/-- The key, the evaluation points and the width of `lookupPrf` are at most 2^(3z + 3). -/
theorem sizes_of_lookupPrf_le {K La ν z : ℕ} (hK : K ≤ z) (hL : La ≤ z) (hν : ν ≤ 2 ^ z) :
    ν * 2 ^ z ≤ 2 ^ (3 * z + 3) ∧ ν * (K * 2 ^ z + La) ≤ 2 ^ (3 * z + 3) ∧
      ν * ((La + K) * (2 * 2 ^ z + 1) + 2 ^ z) + 1 ≤ 2 ^ (3 * z + 3) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one.2 (Nat.two_pow_pos z)
  grw [hν, hK.trans Nat.lt_two_pow_self.le, hL.trans Nat.lt_two_pow_self.le]
  rw [pow_add, pow_mul', hN]
  ring_nf
  omega

/-- A form of **Theorem 17.2(b),** from a composed generator. The function is `lookupPrf` with ν = L + 4n + 6 copies.
Its key, evaluation points and width are at most 2^(3z + 3), and its branching program comes from its depth and
width. -/
theorem weak_prf_of_composed {K La D s z n p S c L W : ℕ}
    (composed : HasComposedGenerator K La D (2 ^ s) z (4 * n + 3) p (2 ^ S) (2 ^ (c * n)) (1 / 4))
    (h4 : 4 ≤ z) (hK : K ≤ z) (hL : La ≤ z) (hs : s ≤ z) (hz : z ≤ n)
    (hν : L + 6 * n + 6 ≤ 2 ^ z) (hS : 7 * L + c * n + 100 * n ≤ S) (hW : 9 * (D + 3) + 4 ≤ W) :
    HasWeakPrf n (W * z) (D + 3) L := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨ptr, lab, Φ, depth, hH, secure⟩ := composed
  let G : ComposedMap _ _ _ _ _ := ⟨ptr, lab, Φ⟩
  obtain ⟨ν, copies⟩ : ∃ ν, ν = L + 4 * n + 6 := ⟨_, rfl⟩
  have few : ν ≤ 2 ^ z := by omega
  have copies_le : ν ≤ 2 ^ (4 * n + 3) := few.trans (pow (by omega))
  obtain ⟨e₁⟩ : Nonempty (Fin ν × V z ≃ Fin (ν * 2 ^ z)) := ⟨Fintype.equivFinOfCardEq (by simp)⟩
  obtain ⟨e₂⟩ : Nonempty (Fin ν × (Fin K × V z ⊕ Fin La) ≃ Fin (ν * (K * 2 ^ z + La))) :=
    ⟨Fintype.equivFinOfCardEq (by simp)⟩
  -- Security.
  have sum := sum_of_composed_pseudorandom (G := G) (E := L) (S' := L + c * n + (4 * n + 3) + 1) secure copies_le
    (by omega) (by omega)
  have prf := lookupPrf_secure (G := G) (s' := 2 ^ L) hH sum
    (add_le_pow_succ le_rfl (pow (by omega)) (mul_le_pow_add copies_le le_rfl) (by omega)) e₁ e₂
  -- Depth and sizes.
  obtain ⟨key_le, point_le, width_le⟩ := sizes_of_lookupPrf_le hK hL few
  have shallow := (hasTower_lookupPrf (depth.mono le_rfl (pow hs)) e₁ e₂).mono le_rfl width_le
  have room : (2 * (3 * z + 3) + 4) * (D + 3) + (3 * z + 3) ≤ W * z := calc
    _ ≤ 9 * z * (D + 3) + 4 * z := by gcongr ?_ * _ + ?_ <;> omega
    _ = (9 * (D + 3) + 4) * z := by ring
    _ ≤ W * z := by gcongr
  have size_le : 2 ^ (3 * z + 3) ≤ 2 ^ (W * z) := pow (by omega)
  exact ⟨_, _, lookupPrf Φ e₁ e₂, key_le.trans size_le, point_le.trans size_le, shallow.mono le_rfl size_le,
    (hasProg_of_tower shallow).mono (pow (by omega)), prf.mono le_rfl (by simp [lv])⟩

end Pke.LookupMatrices
