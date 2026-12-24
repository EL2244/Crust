import Shared.Complexity.WordRAM.Fast.Int
import Shared.Complexity.WordRAM.Fast.Lists

/-!
# Some routines for the word RAM

The shared library's `Fast T f` says that a word RAM computes `f` in time `T`, up to logarithmic factors. To its rules we add exact
division and greedy coloring.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset

/-- `Instant f`: the function `f` is computed in polylogarithmic time. -/
scoped notation "Instant" => Fast fun _ => 0

variable {Y : Type} [Stored Y] {V W : Y → Type} [∀ y, Stored (V y)] [∀ y, Stored (W y)] {T T' n L : Y → ℕ}

/-- An argument `y` together with the value `f y`, which has been computed already. -/
abbrev With (f : ∀ y, V y) := {p : Σ y, V y // p.2 = f p.1}

/-- First compute `f`, and then use it to compute `g`, in a time that is also within the bound. -/
theorem fast_with {f : ∀ y, V y} {g : ∀ p : With f, W p.1.1} (hf : Fast T f) (hg : Fast (fun p : With f => T' p.1.1) g)
    (time : Within T T') : Fast T fun y => g ⟨⟨y, f y⟩, rfl⟩ :=
  have first : Fast T fun y => (⟨⟨y, f y⟩, rfl⟩ : With f) := by fast
  (hg.comp (T' := fun y => T y + T' y) (first.mono fun _ => Nat.le_add_right ..) fun _ => Nat.le_add_left ..).within
    (Within.self.add time)

/-- Division of integers without remainder. -/
theorem fast_exactQuotient {z : Y → ℤ} (hn : Fast T n) (h : Fast T fun y => n y * z y) (pos : ∀ y, 0 < n y) : Fast T z :=
  ((h.intToNat.divNat hn).difference (h.negInt.intToNat.divNat hn)).congr fun y => by
    have cancel (z : ℤ) : (n y * z).toNat / n y = z.toNat := by
      rcases le_total 0 z with le | le
      · rw [Int.toNat_mul (Int.natCast_nonneg _) le, Int.toNat_natCast, Nat.mul_div_cancel_left _ (pos y)]
      · rw [Int.toNat_of_nonpos le, Int.toNat_of_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) le), Nat.zero_div]
    rw [← mul_neg, cancel, cancel, Int.toNat_sub_toNat_neg]

/-- **Greedy coloring.** If all degrees are below `L`, each vertex in turn finds one of `L` colors that no earlier neighbor has. -/
theorem exists_fast_coloring {adj : ∀ y, Fin (n y) → Fin (n y) → Bool} (hn : Instant n) (hL : Instant L) (hadj : Instant adj)
    (degree : ∀ y u, #{v | adj y u v = true} < L y) :
    ∃ χ : Y → ℕ → ℕ, Fast (fun y => n y * (L y + L y * n y + 1)) χ ∧
      ∀ y (u : Fin (n y)), χ y u < L y ∧ ∀ v < u, adj y u v = true → χ y v ≠ χ y u := by
  let free (p : Σ y, Fin (n y) × (ℕ → ℕ)) : ℕ :=
    ((List.range (L p.1)).find? fun c => ∀ v, adj p.1 p.2.1 v = true → p.2.2 v ≠ c).getD 0
  have hfree : Fast (fun p : Σ y, Fin (n y) × (ℕ → ℕ) => L p.1 + L p.1 * n p.1) free := by
    dsimp only [free]
    fast <;> simp
  have pick (y u χ) : free ⟨y, u, χ⟩ < L y ∧ ∀ v, adj y u v = true → χ v ≠ free ⟨y, u, χ⟩ := by
    obtain ⟨c, hc, unused⟩ := exists_mem_notMem_of_card_lt_card (t := range (L y))
      ((card_image_le (f := fun v : Fin (n y) => χ v)).trans_lt ((degree y u).trans_eq (card_range _).symm))
    dsimp only [free]
    cases found : List.find? _ _ with
    | none => exact absurd (by simpa using unused) (List.find?_eq_none.1 found c (by simpa using hc))
    | some c => exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some found), by simpa using List.find?_some found⟩
  let Proper (y : Y) (s : ℕ × (ℕ → ℕ)) := s.1 ≤ n y ∧ (∀ u, s.2 u ≤ L y) ∧
    ∀ u : Fin (n y), u < s.1 → s.2 u < L y ∧ ∀ v < u, adj y u v = true → s.2 v ≠ s.2 u
  have hpick := hfree.comp
    (T' := fun p : {p : Σ _ : Y, ℕ × (ℕ → ℕ) // Proper p.1 p.2 ∧ p.2.1 < n p.1} => L p.1.1 + L p.1.1 * n p.1.1)
    (φ := fun p => ⟨p.1.1, ⟨p.1.2.1, p.2.2⟩, p.1.2.2⟩) (by fast) fun _ => le_rfl
  obtain ⟨f, hf, last⟩ := Fast.while (T := fun y => n y * (L y + L y * n y + 1)) (β := fun _ => ℕ × (ℕ → ℕ))
    (start := fun _ => (0, fun _ => 0)) Proper (fun y s => s.1 < n y)
    (fun y s _ lt => (s.1 + 1, Function.update s.2 s.1 (free ⟨y, ⟨s.1, lt⟩, s.2⟩)))
    (fun y _ => L y + L y * n y) (fun y s => (n y - s.1) * (L y + L y * n y + 1)) (by fast)
    (by exact ((hn.pair hL).mono fun _ => Nat.zero_le _).small_one fun _ _ _ _ fits _ h =>
      ⟨h.1.trans fits.1, fun u => (h.2.1 u).trans fits.2⟩)
    (by fast) (by exact .pair (by fast) (.update (by fast) (by fast) hpick)) (by simp [Proper]) .self
    (by
      rintro y ⟨t, χ⟩ ⟨-, small, proper⟩ (lt : t < n y)
      have new := pick y ⟨t, lt⟩ χ
      refine ⟨⟨lt, fun u => ?_, fun u (hu : u < t + 1) => ?_⟩, ?_⟩
      · simp only [Function.update_apply]
        split_ifs
        exacts [new.1.le, small u]
      · obtain earlier | rfl := Nat.lt_succ_iff_lt_or_eq.1 hu
        · refine ⟨by simpa [earlier.ne] using (proper u earlier).1, fun v hv => ?_⟩
          simpa [earlier.ne, (Nat.lt_trans hv earlier).ne] using (proper u earlier).2 v hv
        · exact ⟨by simpa using new.1, fun v hv => by simpa [Nat.ne_of_lt hv] using new.2 v⟩
      · dsimp only
        rw [show n y - t = n y - (t + 1) + 1 by omega, Nat.add_one_mul]
        omega)
  exact ⟨_, hf.snd, fun y u => (last y).1.2.2 u (u.2.trans_le (not_lt.1 (last y).2))⟩

end CliqueCounting
