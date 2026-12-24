import ShallowCiphers.Background.Depth
import ShallowCiphers.Statements

/-! # The universal formula (Lemma 9.6)

One shallow function evaluates every formula of a given depth from its description. So the description of a pseudorandom
formula is a short key for its table. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {μ : ℕ}

/-- A description has the coefficients of an affine function for each leaf, and a truth table for each gate. -/
def DescriptionBit (μ : ℕ) : ℕ → Type
  | 0 => Option (Fin μ)
  | e + 1 => F2 × F2 ⊕ Bool × DescriptionBit μ e

instance DescriptionBit.fintype : (e : ℕ) → Fintype (DescriptionBit μ e)
  | 0 => inferInstanceAs (Fintype (Option (Fin μ)))
  | e + 1 => letI := DescriptionBit.fintype e; (inferInstance : Fintype (F2 × F2 ⊕ Bool × DescriptionBit μ e))

theorem DescriptionBit.card (μ e : ℕ) : Fintype.card (DescriptionBit μ e) + 4 = 2 ^ e * (μ + 5) := by
  induction e with
  | zero => simp [Fintype.card_congr (α := DescriptionBit μ 0) (β := Option (Fin μ)) (Equiv.refl _)]
  | succ e ih =>
    rw [Fintype.card_congr (α := DescriptionBit μ (e + 1)) (β := F2 × F2 ⊕ Bool × DescriptionBit μ e) (Equiv.refl _)]
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_bool, pow_succ]
    linarith

/-- Evaluates the formula of depth e that has the given description. -/
def universal : (e : ℕ) → (DescriptionBit μ e → F2) × Str μ → F2
  | 0, p => ∑ i : Option (Fin μ), p.1 i * i.elim 1 p.2
  | e + 1, p =>
    let child (side : Bool) := universal e (fun i => p.1 (.inr (side, i)), p.2)
    p.1 (.inl (child false, child true))

theorem hasDepth_universal (e : ℕ) : HasDepth (universal (μ := μ) e) (μ.log2 + 2 + 12 * e) := by
  have key {e : ℕ} (i : DescriptionBit μ e) : IsProj fun p : (DescriptionBit μ e → F2) × Str μ => p.1 i := by fun_prop
  induction e with
  | zero =>
    exact (HasDepth.sum (ι := Option (Fin μ)) (k := μ.log2 + 1) (by simpa using Nat.lt_log2_self) fun i =>
      HasDepth.gate (d := 0) (· * ·) (.of_proj (key (e := 0) i))
        (.of_proj (.elim i (.const 1) IsProj.id.snd))).mono (by omega)
  | succ e ih =>
    have gate := hasDepth_any fun y : F2 × F2 ⊕ Bool → F2 => y (.inl (y (.inr false), y (.inr true)))
    have whole := gate.comp_pi (e := μ.log2 + 2 + 12 * e) (f := fun p : (DescriptionBit μ (e + 1) → F2) × Str μ =>
      Sum.elim (fun row => p.1 (.inl row)) fun side => universal e (fun i => p.1 (.inr (side, i)), p.2)) <| by
        rintro (row | side)
        · exact .of_proj (key (e := e + 1) (.inl row))
        · exact ih.comp_proj ((IsProj.pi fun i => key (e := e + 1) (.inr (side, i))).prodMk IsProj.id.snd)
    have six : Fintype.card (F2 × F2 ⊕ Bool) = 6 := by simp
    rw [six] at whole
    exact whole

theorem universal_computes {e : ℕ} {f : Table μ} (h : HasDepth f e) : ∃ w, ∀ x, universal e (w, x) = f x := by
  have join {e : ℕ} (op : F2 → F2 → F2) {f g : Table μ} : (∃ w, ∀ x, universal e (w, x) = f x) →
      (∃ w, ∀ x, universal e (w, x) = g x) → ∃ w, ∀ x, universal (e + 1) (w, x) = op (f x) (g x) :=
    fun ⟨w, left⟩ ⟨w', right⟩ => ⟨Sum.elim (fun row => op row.1 row.2) fun i => cond i.1 w' w i.2,
      fun x => congrArg₂ op (left x) (right x)⟩
  induction h with
  | gate op _ _ left right => exact join op left right
  | @leaf f e wire =>
    induction e with
    | succ e ih => exact join (fun a _ => a) ih ih
    | zero =>
      rcases wire with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨fun j : Option (Fin μ) => if j = some i.1 then 1 else 0, fun x =>
          (Finset.sum_eq_single (some i.1) (fun j _ ne => by simp [ne]) (by simp)).trans (by simp; rfl)⟩
      · exact ⟨fun j : Option (Fin μ) => if j = none then c else 0, fun x =>
          (Finset.sum_eq_single none (fun j _ ne => by simp [ne]) (by simp)).trans (by simp)⟩

theorem formulas_have_short_keys : Statements.FormulasHaveShortKeys := by
  intro formulas c
  obtain ⟨d, random⟩ := formulas c
  refine ⟨12 * d + 3, ?_⟩
  filter_upwards [random, eventually_ge_atTop 3, tendsto_log2.eventually_ge_atTop 1] with μ ⟨D, shallow, random⟩ large log
  let number := Fintype.equivFin (DescriptionBit μ (d * μ.log2))
  have short : Fintype.card (DescriptionBit μ (d * μ.log2)) ≤ μ ^ (12 * d + 3) :=
    calc _ ≤ 2 ^ (d * μ.log2) * (μ + 5) := by rw [← DescriptionBit.card]; omega
      _ ≤ μ ^ d * μ ^ 2 := Nat.mul_le_mul (two_pow_mul_log2_le (by omega) d) (by nlinarith)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  let Φ (p : Str (Fintype.card (DescriptionBit μ (d * μ.log2))) × Str μ) := universal _ (fun i => p.1 (number i), p.2)
  have depth : HasDepth Φ (μ.log2 + 2 + 12 * (d * μ.log2)) := (hasDepth_universal _).comp_proj (by fun_prop)
  choose! description computes using fun f drawn => universal_computes (shallow f drawn)
  refine ⟨_, short, Φ, depth.mono (by linarith), D.map fun f j => description f (number.symm j), ?_⟩
  rwa [Law.map_map, D.map_congr_support (g := id) fun f drawn => funext fun x => by simpa [Φ] using computes f drawn x]

end ShallowCiphers
