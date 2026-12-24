import Mathlib.FieldTheory.Finite.GaloisField
import MultiPointLeaves.LinkSoundness

/-! A layout at the sizes of profile P1, on which the bound for an honest root is met. -/
open Finset Polynomial
namespace MultiPointLeafLink

/-- 16,384 leaves of 8 points in the field of size 2^256. Under the honest root of 0, some other polynomial of
degree below 8,192 = 1,024 · 8 agrees on 1,023 leaves. -/
theorem layout_P1 : ∃ pts : Fin 16384 → Finset (GaloisField 2 256), Layout pts 8 ∧
    ∃ g : (GaloisField 2 256)[X], g ≠ 0 ∧ g.degree < (8192 : ℕ) ∧
      (agree pts (fun _ z => some (eval z 0)) g).card = 1023 := by
  classical
  letI : Fintype (GaloisField 2 256) := Fintype.ofFinite _
  obtain ⟨ξ⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 16384 × Fin 8) (β := GaloisField 2 256) (by
    rw [← Nat.card_eq_fintype_card (α := GaloisField 2 256), GaloisField.card 2 256 (by norm_num),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    norm_num)
  obtain ⟨pts, hL, hc⟩ : ∃ pts : Fin 16384 → Finset (GaloisField 2 256), Layout pts 8 ∧ ∀ x, (pts x).card ≤ 8 :=
    ⟨_, layout_of_injective ξ.injective, fun x => by convert card_image_le; simp⟩
  let e : Fin 1023 ↪ Fin 16384 := Fin.castLEEmb (by norm_num)
  obtain ⟨g, g0, gd, ga⟩ := degree_needed (fun x => pts (e x)) 0
  have d : g.degree < (8192 : ℕ) := by
    have := sum_le_card_nsmul univ (fun x => (pts (e x)).card) 8 fun x _ => hc _
    rw [card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [natDegree_zero] at gd
    exact (natDegree_lt_iff_degree_lt g0).1 (by omega)
  have up := exact_root (n := 8192) (k := 1024) hL (by norm_num) (f := 0) (by rw [degree_zero]; exact WithBot.bot_lt_coe _) d g0
  have lo : (univ.map e).card ≤ (agree pts (fun _ z => some (eval z 0)) g).card := card_le_card fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_map.1 hy
    have := ga ▸ mem_univ x
    simpa only [agree, mem_filter, mem_univ, true_and] using this
  rw [card_map, card_univ, Fintype.card_fin] at lo
  exact ⟨pts, hL, g, g0, d, by omega⟩

#print axioms layout_P1
end MultiPointLeafLink
