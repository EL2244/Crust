import Shared.Cryptography.Pseudorandom.Basic

/-! # Yao's theorem: a string whose next bit cannot be predicted is pseudorandom -/

noncomputable section
namespace Cryptography
open Complexity

variable {X : Type} [Bits X] {m S : ℕ} {ε : ℝ}

/-- The case of one bit. The predictor tries a value `r` and lets the test say whether to keep it. -/
private theorem one_bit {μ : Law (X × F2)} (h : Unpredictable μ (S + 1) (1 / 2 + ε)) : PseudorandomGiven μ S ε := by
  intro D hD
  have guess (r c : F2) : (μ.pr fun v => D (v.1, r) + c = v.2) ≤ 1 / 2 + ε :=
    h (fun x => D (x, r) + c)
      ((hD.comp_proj (IsProj.id.prodMk (IsProj.const r))).op (· + ·) ((IsProj.const c).hasCirc (s := 0)))
  have ideal : (((μ.map Prod.fst).prod (unif F2)).pr fun v => D v = 1) * 2 =
      (μ.pr fun v => D (v.1, 0) = 1) + μ.pr fun v => D (v.1, 1) = 1 := by
    rw [Law.pr_prod', ex_unif_F2, div_mul_cancel₀ _ two_ne_zero]
    rfl
  have keep : (μ.pr fun v => D (v.1, 0) + 1 = v.2) + (μ.pr fun v => D (v.1, 1) + 0 = v.2) +
      ((μ.pr fun v => D (v.1, 0) = 1) + μ.pr fun v => D (v.1, 1) = 1) =
      (μ.ex fun _ => 1) + (μ.pr fun v => D v = 1) + μ.pr fun v => D v = 1 := by
    simp only [Law.pr_eq, ← Law.ex_add]
    refine congrArg μ.ex (funext fun ⟨x, b⟩ => ?_)
    have two : (1 + 1 : F2) = 0 := rfl
    rcases F2.eq_zero_or_one b with rfl | rfl <;> rcases F2.eq_zero_or_one (D (x, 0)) with h0 | h0 <;>
      rcases F2.eq_zero_or_one (D (x, 1)) with h1 | h1 <;> simp [h0, h1, two, add_assoc]
  have flip (r : F2) : (μ.pr fun v => D (v.1, r) + 1 = v.2) = 1 - μ.pr fun v => D (v.1, r) + 0 = v.2 := by
    simp only [← Law.pr_not, show ∀ a b : F2, a + 1 = b ↔ ¬a + 0 = b by decide]
  rw [Law.ex_const] at keep
  rw [abs_le]
  constructor <;> linarith [guess 0 0, guess 0 1, guess 1 0, guess 1 1, flip 0, flip 1]

/-- If no bit of `y` can be predicted from `x` and the earlier bits, then `y` looks uniform given `x`. -/
theorem pseudorandomGiven_of_nextBit {μ : Law (X × Str m)}
    (h : ∀ i : Fin m, Unpredictable (μ.map fun v => ((v.1, keepFirst i v.2), v.2 i)) (S + 1) (1 / 2 + ε)) :
    PseudorandomGiven μ S (m * ε) := by
  let H (i : ℕ) := (unif (Str m)).bind fun u => μ.map fun v => (v.1, fun j : Fin m => if j.val < i then v.2 j else u j)
  have first : H 0 = (μ.map Prod.fst).prod (unif (Str m)) := Law.ext' fun φ => Law.ex_comm _ _ _
  have last : H m = μ := by simp [H]
  suffices H 0 ≈[S, m * ε] H m by rw [first, last] at this; exact this.symm
  refine Indist.chain fun i hi => ?_
  let Φ (u : Str m) (w : (X × Str m) × F2) : X × Str m :=
    (w.1.1, fun j => if j.val < i then w.1.2 j else if j = ⟨i, hi⟩ then w.2 else u j)
  have step := Indist.bind (unif (Str m)) fun u => Indist.map_proj (one_bit (h ⟨i, hi⟩)) (f := Φ u) (by
    unfold Φ
    fun_prop)
  have before : H i = (unif (Str m)).bind fun u => μ.bind fun v => law fun b => Φ u ((v.1, keepFirst i v.2), b) := by
    refine (unif_bind_update (K := fun _ : Fin m => F2) ⟨i, hi⟩ _).trans (congrArg (unif (Str m)).bind (funext fun u => ?_))
    refine (Law.bind_comm _ _ _).trans (congrArg μ.bind (funext fun v => ?_))
    refine law_congr fun b => congrArg (Prod.mk (β := Str m) v.1) (funext fun j => ?_)
    simp +contextual [Φ, keepFirst, Function.update_apply]
  have after : H (i + 1) = (unif (Str m)).bind fun u => μ.map fun v => Φ u ((v.1, keepFirst i v.2), v.2 ⟨i, hi⟩) := by
    refine congrArg (unif (Str m)).bind (funext fun u => congrArg μ.map (funext fun v => ?_))
    refine congrArg (Prod.mk (β := Str m) v.1) (funext fun j => ?_)
    simp only [Φ, keepFirst, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | exact congrArg v.2 (Fin.ext ‹_›)
  rw [before, after]
  exact step.symm

/-- **If no bit can be predicted from the earlier ones, then the string is pseudorandom.** -/
theorem pseudorandom_of_nextBit {μ : Law (Str m)}
    (h : ∀ i : Fin m, Unpredictable (μ.map fun y => (keepFirst i y, y i)) (S + 1) (1 / 2 + ε)) :
    Pseudorandom μ S (m * ε) := by
  have := Indist.map_proj (f := Prod.snd) (pseudorandomGiven_of_nextBit (μ := μ.map fun y => ((), y)) fun i A hA =>
    h i (fun y => A ((), y)) (hA.comp_proj ((IsProj.const ()).prodMk IsProj.id))) IsProj.id.snd
  rwa [Law.prod_map_snd] at this

end Cryptography
