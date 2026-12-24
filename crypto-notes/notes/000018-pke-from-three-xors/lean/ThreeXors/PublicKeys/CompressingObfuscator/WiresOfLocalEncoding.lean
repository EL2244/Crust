import ThreeXors.Background.RandomizedEncodings.PerfectEncodings
import ThreeXors.Compression.Decoding.TableOfCellProgram
import Foundations.Circuit.Gates
import Foundations.Circuit.Local
import Foundations.Math.Rank
import Foundations.Program.Vectors

/-! # Local encodings

A cell program can apply only the polynomial γ(v) = v₁v₂v₃ + v₄ + v₅. So we need randomized encodings that are γ-local
(`Wires`): every output bit is γ of five arguments, each an input bit, a coin or a constant. An encoding whose bits have
small branching programs can be made γ-local with no loss in security (`exists_wires_of_hasProgs`). This is Step 3 in
the proof of Lemma 14.4. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- A γ-local map with inputs in `X`, `r` coins and `e` output bits. It is given by the five arguments of each output
bit, and an argument is an input bit, a coin or a constant. -/
abbrev Wires (X : Type) [Bits X] (r e : ℕ) : Type := Fin e → Fin 5 → Idx X ⊕ Fin r ⊕ F2

/-- The local encoding of `x` with the coins `ρ`. -/
def Wires.enc {X : Type} [Bits X] {r e : ℕ} (w : Wires X r e) (x : X) (ρ : V r) : V e :=
  fun j => cubic fun a => (w j a).elim (bit · x) (Sum.elim ρ id)

/-- Reads a γ-local map of the pair (input, coins) as a local encoding. -/
def Wires.ofWires {X : Type} [Bits X] {r e : ℕ} (c : Fin e → Fin 5 → Idx (X × V r) ⊕ F2) : Wires X r e :=
  fun j a => (c j a).elim (Sum.elim .inl fun i => .inr (.inl i.1)) fun b => .inr (.inr b)

/-- This change of notation does not change the map. -/
theorem Wires.enc_ofWires {X : Type} [Bits X] {r e : ℕ} (c : Fin e → Fin 5 → Idx (X × V r) ⊕ F2) (x : X) (ρ : V r)
    (j : Fin e) : (ofWires c).enc x ρ j = cubic fun a => wire (c j a) (x, ρ) := by
  refine congrArg cubic (funext fun a => ?_)
  unfold ofWires
  obtain (_ | _) | _ := c j a <;> rfl

/-- Every encoding that is γ-local in its input and coins has a list of arguments. -/
private theorem exists_wires_of_cubicLocal {X : Type} [Bits X] {r e : ℕ} {E : X → V r → V e}
    (h : IsCubicLocal fun p : X × V r => E p.1 p.2) : ∃ w : Wires X r e, w.enc = E := by
  choose v hv value using fun j : Fin e => h ⟨j, ()⟩
  choose w hw using fun j a => mem_inputs_iff.1 (hv j ⟨a, ()⟩)
  refine ⟨.ofWires w, ?_⟩
  funext x ρ j
  exact (Wires.enc_ofWires ..).trans
    ((congrArg cubic (funext fun a => congrFun (hw j a) (x, ρ))).trans (value j (x, ρ)).symm)

/-- An encoding of `g` whose bits have small branching programs gives a γ-local one of polynomial size that hides as
much. It is the perfect encoding of Lemma 12.36, applied to the given encoding. -/
theorem exists_wires_of_hasProgs {X Y : Type} [Bits X] [Bits Y] {g : X → Y} {r₀ e₀ M S : ℕ} {δ : ℝ}
    {E₀ : X → V r₀ → V e₀} {dec₀ : V e₀ → Y} (two : 2 ≤ M) (hX : len X ≤ M) (lens₀ : r₀ + e₀ ≤ M)
    (circ₀ : HasCirc dec₀ M) (prog : HasProgs (fun p : X × V r₀ => E₀ p.1 p.2) M)
    (correct₀ : ∀ x ρ, dec₀ (E₀ x ρ) = g x) (hides : ∀ x x', g x = g x' → law (E₀ x) ≈[S, δ] law (E₀ x')) :
    ∃ (r e : ℕ) (w : Wires X r e) (dec : V e → Y), r + e ≤ M ^ 81 ∧ HasCirc dec (M ^ 81) ∧
      (∀ x ρ, dec (w.enc x ρ) = g x) ∧ ∀ x x', g x = g x' → law (w.enc x) ≈[S, δ] law (w.enc x') := by
  have hr : r₀ ≤ M := by omega
  have he : e₀ ≤ M := by omega
  -- Encode the map (input, coins) ↦ `E₀` perfectly, and count the coins of `E₀` among the new coins.
  obtain ⟨r, e, E, lens, perfect, cubic⟩ := prog.exists_cubicLocal (M := M ^ 2) (by monomial_bound two)
    (by simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; monomial_bound two)
    (by simp only [len_fun, len_F2, Fintype.card_fin]; monomial_bound two) (by monomial_bound two)
  rw [← pow_mul] at lens perfect
  obtain ⟨w, hw⟩ := exists_wires_of_cubicLocal (E := fun x (ρ : V (r₀ + r)) => E (x, left ρ) (right ρ))
    (cubic.comp_proj (f := fun p : X × V (r₀ + r) => ((p.1, left p.2), right p.2)) (by fun_prop))
  -- Decode twice. A perfect encoding of indistinguishable strings is indistinguishable.
  obtain ⟨dec, circ, perfect⟩ := perfect
  refine ⟨_, _, w, fun y => dec₀ (dec y), ?_, (circ₀.comp circ).mono ?_, fun x ρ => ?_, fun x x' same => ?_⟩
  · rw [add_assoc, add_comm]
    exact add_le_pow_succ two lens (hr.trans (pow_one M).ge)
  · rw [add_comm]
    exact add_le_pow_succ two le_rfl (pow_one M).ge
  · simp only [hw, perfect.correct, correct₀]
  · rw [hw]
    exact perfect.indist_append (hides x x' same)

end Pke.Keys
