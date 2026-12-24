import VariableDensity.Definitions
import VariableDensity.Reduction.Samples

/-!
# Long strings are noise (Sections 2.1 and 4.1)

A string of `i` bits matches with probability `2 ^ (-i)`, whatever the key. So if the strings of more than `l` bits are
dropped from a sample, what remains is a sample of `F_{w,l}` with noise of rate at most `w 2 ^ (-l)`.
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Finset

variable {w D l S : ℕ} {ε L : ℝ} {χ : Law F2}

theorem samples_eq (w D q : ℕ) : samples w D q = (unif _).bind fun k => (sample (F k) (.pure 0)).iid (Fin q) := by
  simp only [sample_iid, Law.iid, Law.pi_pure, Law.map_pure, add_zero]
  rfl

/-- Definition 3.1 covers every smaller number of samples. -/
theorem IsPseudorandom.looksRandom (h : IsPseudorandom w D L) :
    LooksRandom (unif (Strings w D)) F (.pure 0) (size L) (2 ^ (-L)) := fun ι _ few => by
  obtain ⟨place⟩ : Nonempty (ι ↪ Fin (size L)) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  have fewer := Indist.map_proj h (f := fun z i => z (place i)) (by fun_prop)
  rw [samples_eq, unif_fun (Fin (size L))] at fewer
  simpa only [Law.bind_map, Law.iid, Law.pi_map_comp _ place.injective] using fewer

/-! ## Dropping the longest strings -/

/-- The strings of at most `D` bits. -/
def shorter (x : Strings w (D + 1)) : Strings w D := fun j => Fin.init (x j)

/-- The strings of `D + 1` bits. -/
def longest (x : Strings w (D + 1)) : Fin w → Str (D + 1) := fun j => x j (Fin.last D)

theorem F_succ (k x : Strings w (D + 1)) :
    F k x = F (shorter k) (shorter x) + ∑ j, if longest x j = longest k j then 1 else 0 := by
  rw [F, F, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => Fin.sum_univ_castSucc _

theorem law_shorter_longest : (law fun x : Strings w (D + 1) => (shorter x, longest x)) = unif _ :=
  let split := (Fin.snocEquiv fun i : Fin (D + 1) => Str (i + 1)).symm.trans (.prodComm ..)
  law_bijective ((Equiv.piCongrRight fun _ : Fin w => split).trans (.arrowProdEquivProdArrow ..)).bijective

/-- The matches of `w` strings of `i` bits are independent noise bits of rate `2 ^ (-i)`. -/
theorem law_matches {i : ℕ} (k : Fin w → Str i) :
    (law fun x : Fin w → Str i => ∑ j, if x j = k j then (1 : F2) else 0) = noiseSum (bernoulliBit (1 / 2 ^ i)) w := by
  have one (j : Fin w) : (law fun x : Str i => if x = k j then (1 : F2) else 0) = bernoulliBit (1 / 2 ^ i) := by
    rw [law, Law.map_eq_bernoulliBit]
    simp [pr_unif_eq]
  rw [noiseSum, Law.iid, ← funext one, ← law_pi_eq_pi, law_map]

theorem LooksRandom.drop_longest (h : LooksRandom (unif (Strings w (D + 1))) F χ S ε) :
    ∃ χ' : Law F2, χ'.mass 1 ≤ w / 2 ^ (D + 1) + χ.mass 1 ∧ LooksRandom (unif (Strings w D)) F χ' S ε := by
  let new := noiseSum (bernoulliBit (1 / 2 ^ (D + 1))) w
  have rare : new.mass 1 ≤ w / 2 ^ (D + 1) := (noiseSum_rate _ w).trans_eq <| by
    rw [mass_bernoulliBit (by positivity) (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)), ite_eq_left rfl,
      mul_one_div]
  refine ⟨(new.prod χ).map fun e => e.1 + e.2, ?_, ?_⟩
  · calc _ ≤ ((new.prod χ).map Prod.fst).mass 1 + ((new.prod χ).map Prod.snd).mass 1 :=
          (new.prod χ).pr_le_add (E := fun e => e.1 + e.2 = 1) (F := (·.1 = 1)) (G := (·.2 = 1)) (by decide)
      _ ≤ _ := by rw [Law.prod_map_fst, Law.prod_map_snd]; linarith
  have keys : law (shorter (w := w) (D := D)) = unif _ := (law_comp law_shorter_longest Prod.fst).trans (law_fst id)
  rw [← keys]
  refine h.rewire (f' := fun k => F (shorter k)) (.pure ()) (fun _ => shorter) (fun _ => 0)
    (fun _ => by unfold shorter Fin.init; fun_prop) fun k => ?_
  calc _ = (law fun x : Strings w (D + 1) => (shorter x, longest x)).bind fun x => χ.map fun e =>
          (x.1, F (shorter k) x.1 + ((∑ j, if x.2 j = longest k j then 1 else 0) + e)) := by
        simp only [sample, Law.pure_bind, Law.bind_map, Law.map_map, law_bind, F_succ, add_zero, add_assoc]
    _ = _ := by
      simp only [law_shorter_longest, unif_prod, new, ← law_matches (longest k)]
      rfl

/-- **Masks.** Without the strings of more than `l` bits, the function has noise of rate at most `w 2 ^ (-l)`, and it is as
pseudorandom as before. -/
theorem long_strings_are_noise (h : LooksRandom (unif (Strings w D)) F (.pure 0) S ε) (short : l ≤ D) :
    ∃ χ : Law F2, χ.mass 1 ≤ w / 2 ^ l ∧ LooksRandom (unif (Strings w l)) F χ S ε := by
  induction short using Nat.decreasingInduction with
  | self => exact ⟨.pure 0, by rw [Law.mass_pure, ite_eq_right zero_ne_one]; positivity, h⟩
  | of_succ i _ ih =>
    obtain ⟨χ, rate, h⟩ := ih
    obtain ⟨χ', rate', h'⟩ := h.drop_longest
    have halves : (w : ℝ) / 2 ^ (i + 1) = w / 2 ^ i / 2 := by rw [pow_succ, div_div]
    exact ⟨χ', by linarith, h'⟩

end VariableDensity
