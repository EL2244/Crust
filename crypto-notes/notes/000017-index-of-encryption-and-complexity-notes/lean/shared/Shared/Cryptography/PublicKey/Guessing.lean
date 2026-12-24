import Shared.Cryptography.Indist

/-! # Pseudorandom keys: guessing a bit, one-time pads, and keys that almost agree -/

noncomputable section
namespace Cryptography
open Complexity

variable {X X' Y Ω : Type} [Bits X] [Bits X'] [Bits Y] [Finite Y] {S : ℕ} {ε δ : ℝ}

/-- A bit that looks uniform cannot be guessed. -/
theorem PseudorandomGiven.hard_to_guess {μ : Law (X × F2)} (h : PseudorandomGiven μ (S + 1) ε) :
    Unpredictable μ S (1 / 2 + ε) := fun A hA => by
  have close := h (fun p => A p.1 + p.2 + 1)
    ((hA.comp_proj IsProj.id.fst).op (· + · + 1) (IsProj.id.snd.hasCirc (s := 0)))
  have test (a b : F2) : a + b + 1 = 1 ↔ a = b := by decide +revert
  have blind (a : F2) : ((unif F2).pr fun b => a = b) = 1 / 2 := by
    rcases F2.eq_zero_or_one a with rfl | rfl <;> simp [Law.pr_eq, ex_unif_F2]
  simp only [test, Law.pr_prod, blind, Law.ex_const] at close
  linarith [(abs_le.1 close).2]

/-- A bit that cannot be guessed looks uniform (Yao). -/
theorem Unpredictable.looks_uniform {μ : Law (X × F2)} (h : Unpredictable μ (S + 1) (1 / 2 + ε)) :
    PseudorandomGiven μ S ε := fun D hD => by
  have guess (c : F2) : |(μ.pr fun p => D (p.1, c) = p.2) - 1 / 2| ≤ ε := by
    have circ : HasCirc (fun x => D (x, c)) S := hD.comp_proj (by fun_prop)
    have right := h _ (circ.mono S.le_succ)
    have wrong := h _ (circ.op (· + ·) ((IsProj.const 1).hasCirc (s := 0)))
    have flip (a b : F2) : a + 1 = b ↔ ¬a = b := by decide +revert
    simp only [flip, Law.pr_not] at wrong
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have key : 2 * ((μ.pr fun p => D p = 1) - ((μ.map Prod.fst).prod (unif F2)).pr fun p => D p = 1) =
      (μ.pr fun p => D (p.1, 1) = p.2) - μ.pr fun p => D (p.1, 0) = p.2 := by
    simp only [Law.pr_eq, Law.ex_prod, Law.ex_map, ex_unif_F2, ← Law.ex_sub, ← Law.ex_const_mul]
    refine μ.ex_congr fun ⟨x, y⟩ => ?_
    rcases F2.eq_zero_or_one y with rfl | rfl <;> rcases F2.eq_zero_or_one (D (x, 0)) with h0 | h0 <;>
      rcases F2.eq_zero_or_one (D (x, 1)) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  obtain ⟨_, _⟩ := abs_le.1 (guess 0)
  obtain ⟨_, _⟩ := abs_le.1 (guess 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A pseudorandom key hides a message that is added to it. -/
theorem PseudorandomGiven.one_time_pad [AddCommGroup Y] [LinearBits Y] {μ : Law (X × Y)} (h : PseudorandomGiven μ S ε)
    (m : Y) : (μ.map fun p => (p.1, p.2 + m)) ≈[S, ε] (μ.map Prod.fst).prod (unif Y) := by
  have shifted := Indist.map_shift h (f := fun p : X × Y => (p.1, p.2 + m)) (by fun_prop)
  rw [← law_add_right m]
  exact shifted

/-- The key may be replaced by one that almost always equals it, and the view by a part of it. -/
theorem PseudorandomGiven.of_agree [Nonempty Y] {ρ : Law Ω} {V : Ω → X} {k k' : Ω → Y} {f : X → X'}
    (h : PseudorandomGiven (ρ.map fun ω => (V ω, k ω)) S ε) (hf : IsProj f) (agree : (ρ.pr fun ω => k' ω ≠ k ω) ≤ δ) :
    PseudorandomGiven (ρ.map fun ω => (f (V ω), k' ω)) S (δ + ε) :=
  ((close_map_map ρ (fun ω => (f (V ω), k' ω)) fun ω => (f (V ω), k ω)).mono
    ((ρ.pr_mono fun _ ne eq => ne (by rw [eq])).trans agree)).indist.trans
    (Indist.map_proj h ((hf.comp IsProj.id.fst).prodMk IsProj.id.snd))

end Cryptography
