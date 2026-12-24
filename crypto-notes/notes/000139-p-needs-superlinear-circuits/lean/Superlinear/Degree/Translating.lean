import Superlinear.Gates.Translate
import Superlinear.Halving.Scales

/-! # Testing many translations at once (in place of Steps 3 to 5 of Lemma 13.1)

A cheap signed sum for translations tests a fixed number `S` of arrays, with an error that is exponentially small in
the bits of these arrays. A network needs a great many such tests, and it magnifies their errors. So we cut the arrays
at each site into batches of `S`, and let compaction make all the calls together. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
set_option synthInstance.maxSize 2048
variable {v S : ℕ}

theorem translations_eq_ind (x) : translations v S x = 𝟙[∀ ι f, x.2.2 ι (f + x.1) = x.2.1 ι f] := by
  simp only [translations, ← ind_eq_ite]

/-- The obvious circuit, with a layer of switches for each bit of the offset, makes no error. -/
theorem translations_exact (v S : ℕ) : IsSignedSum (translations v S) ((3 * v + 2) * (S * 2 ^ v)) := by
  have circuit : HasCirc (fun x : Word v × (Fin S → Word v → F2) × (Fin S → Word v → F2) =>
      (fun ι f => x.2.2 ι (f + x.1)) = x.2.1) _ :=
    Circ.eq (HasCirc.pi_const fun ι => (Circ.translate v F2).comp ((Circ.fst Circ.id).prodMk
      (Circ.entry (Circ.snd (Circ.snd Circ.id)) ι))) (Circ.fst (Circ.snd Circ.id))
  refine ((IsSignedSum.test circuit).congr fun x => ?_).mono (le_of_eq (by lengths; ring))
  simp only [translations_eq_ind, funext_iff]

theorem isDataMovement_translations (v0 : 0 < v) (S0 : 0 < S) :
    IsDataMovement (translations v S) (S * 2 ^ v) ((2 * v) ^ 3) where
  idle := ⟨0, by simp [translations_eq_ind]⟩
  bounded x := by rw [translations_eq_ind, abs_ind]; exact ind_le_one _
  short := by
    have : v < S * 2 ^ v := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ S0)
    lengths
    omega
  exact := (translations_exact v S).mono <| Nat.mul_le_mul_right _ <| by
    have := Nat.le_self_pow (by omega : 3 ≠ 0) v
    rw [mul_pow]
    omega

/-- At each site of `G` there is an offset, and for each `u : U` a pair of arrays of `2 ^ v` bits. -/
abbrev TranslationTests (G U : Type) (v : ℕ) : Type := G → Word v × (U → Word v → F2) × (U → Word v → F2)

/-- In every pair, the second array is the first one, translated by the offset of its site. -/
def AllTranslated {G U : Type} (D : TranslationTests G U v) : Prop :=
  ∀ a u f, (D a).2.2 u (f + (D a).1) = (D a).2.1 u f

/-- If the batches `J` have room for all pairs, then the whole test is a product of calls, one for each batch at each
site. The last places are filled with zeros. -/
theorem exists_translation_calls (G : Type) [AddCommGroup G] [Fintype G] {U J : Type} [Fintype U] [Fintype J]
    (room : Fintype.card U ≤ Fintype.card J * S) :
    ∃ calls : TranslationTests G U v → G → J → Word v × (Fin S → Word v → F2) × (Fin S → Word v → F2),
      HasCirc calls 0 ∧ (∀ a D, calls ((arrays G _).act a D) = (arrays G _).act a (calls D)) ∧
      ∀ D, 𝟙[AllTranslated D] = ∏ a, ∏ j, translations v S (calls D a j) := by
  classical
  obtain ⟨slot⟩ : Nonempty (U ↪ J × Fin S) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let fill (x : U → Word v → F2) (j : J) (ι : Fin S) : Word v → F2 :=
    if h : ∃ u, slot u = (j, ι) then x h.choose else 0
  have filled (x : U → Word v → F2) (u : U) : fill x (slot u).1 (slot u).2 = x u :=
    have found : ∃ u', slot u' = ((slot u).1, (slot u).2) := ⟨u, rfl⟩
    (dite_eq_left found).trans (congrArg x (slot.injective found.choose_spec))
  refine ⟨fun D a j => ((D a).1, fill (D a).2.1 j, fill (D a).2.2 j), by unfold fill; gates, fun _ _ => rfl,
    fun D => ?_⟩
  simp only [translations_eq_ind, prod_ind]
  refine ind_congr ⟨fun all a j ι f => ?_, fun all a u f => by simpa only [filled] using all a (slot u).1 (slot u).2 f⟩
  simp only [fill]
  split_ifs
  exacts [all _ _ _, rfl]

/-- An array sum with `κ` gates for each bit tests `n` pairs of arrays at each site, with an error that is exponentially
small in all their bits. This is asked only if there are many more pairs than sites. -/
def TestsTranslations (v κ : ℕ) : Prop :=
  ∃ c, ∀ (G U : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype U] (n : ℕ),
    Fintype.card U ≤ n → 2 ^ c * Fintype.card G ≤ n →
    ∃ Φ : TranslationTests G U v → ℝ, IsArraySum (arrays _ _) Φ (κ * (n * 2 ^ v)) ∧
      ∀ D, |Φ D - 𝟙[AllTranslated D]| ≤ 1 / 2 ^ (n * 2 ^ v * Fintype.card G)

/-- Rounding up to whole batches at most doubles the overhead. -/
theorem HasOverheadInBulk.testsTranslations {κ : ℕ} (cheap : HasOverheadInBulk (translations v S) (S * 2 ^ v) κ)
    (S0 : 0 < S) : TestsTranslations v (2 * κ) := by
  obtain ⟨c, cheap⟩ := cheap
  refine ⟨c + S, fun G U _ _ _ _ n few many => ?_⟩
  replace many : 2 ^ c * Fintype.card G * S ≤ n := by
    rw [pow_add, Nat.mul_right_comm] at many
    exact (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le).trans many
  obtain ⟨batches, enough, tight⟩ : ∃ batches, n ≤ batches * S ∧ batches * S ≤ 2 * n := by
    have : S ≤ n := (Nat.le_mul_of_pos_left S (Nat.mul_pos (Nat.two_pow_pos c) Fintype.card_pos)).trans many
    exact ⟨n / S + 1, by linarith [Nat.lt_mul_div_succ n S0], by linarith [Nat.mul_div_le n S]⟩
  obtain ⟨calls, wiring, commutes, product⟩ :=
    exists_translation_calls (v := v) (S := S) G (J := Fin batches) (by simpa using few.trans enough)
  obtain ⟨Ψ, isSum, close⟩ :=
    cheap G (Fin batches) batches (by simp) (Nat.le_of_mul_le_mul_right (many.trans enough) S0)
  refine ⟨fun D => Ψ (calls D), (isSum.comp wiring commutes).mono ?_, fun D => ?_⟩
  · linarith [Nat.mul_le_mul_left (κ * 2 ^ v) tight]
  · rw [product]
    exact (close (calls D)).trans (smaller_error (by linarith [Nat.mul_le_mul_left (2 ^ v * Fintype.card G) enough]))

end Superlinear
