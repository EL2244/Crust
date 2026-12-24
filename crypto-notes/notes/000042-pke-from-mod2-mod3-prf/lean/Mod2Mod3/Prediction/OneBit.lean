import Mod2Mod3.Cubes.Basic
import Mod2Mod3.Prediction.Basic
import Shared.Cryptography.Indist
import Shared.Probability.Part

/-! # One output bit is hard to predict

If every bit of the value could be predicted well, then so could the whole value. The paper makes the position of the bit a
part of the input; since attackers are not uniform, we can simply fix a hard position. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography Finset

variable {Ω X Y Coins : Type} [Finite Ω] [Nonempty Ω] [Bits X] [Bits Y] [Finite Coins] [Nonempty Coins] {Z t : ℕ} {δ : ℝ}
  {F : Ω → X → Y} {input : Ω → Coins → X}

/-- A predictor may ignore some of its examples, so we can assume that it is given exactly Z of them. -/
theorem exists_predictor (easy : ¬MildlyUnpredictable F input Z δ) :
    ∃ A : (Fin Z → X × Y) × X → Y, HasCirc A Z ∧ ((unif Ω).ex fun ω => error A (F ω) (input ω)) < δ := by
  by_contra none
  refine easy fun ι _ few A small => not_lt.1 fun good => ?_
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin Z) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have fewer := law_comp_fst (Ξ := Coins) (fun _ => law_restrict (Ω := Coins) e.injective) id
  refine none ⟨fun w => A (fun i => w.1 (e i), w.2), small.comp_proj (by fun_prop), lt_of_eq_of_lt ?_ good⟩
  exact congrArg _ <| funext fun ω => congrArg (·.pr fun c =>
    A (examplesAt (F ω) fun i => input ω (c.1 i), input ω c.2) ≠ F ω (input ω c.2)) fewer

/-- Lemma 10.11, for values that t gates can assemble from their bits. -/
theorem MildlyUnpredictable.exists_bit_of_decode {decode : (Idx Y → F2) → Y} (cheap : HasCirc decode t)
    (decodes : ∀ y, decode (bits y) = y) (pos : 0 < len Y) (h : MildlyUnpredictable F input (len Y * Z + t) (len Y * δ)) :
    ∃ j : Idx Y, MildlyUnpredictable (fun ω x => bit j (F ω x)) input Z δ := by
  by_contra easy
  choose A small good using fun j => exists_predictor (not_exists.1 easy j)
  let all (w : (Fin Z → X × Y) × X) (j : Idx Y) := A j (fun i => ((w.1 i).1, bit j (w.1 i).2), w.2)
  have all_small : HasCirc all (Fintype.card (Idx Y) * Z) := .pi_const fun j => (small j).comp_proj (by fun_prop)
  have positions : (univ : Finset (Idx Y)).Nonempty := card_pos.1 (by rwa [card_univ, card_idx])
  refine lt_irrefl (len Y * δ) ?_
  calc _ ≤ (unif Ω).ex fun ω => error (fun w => decode (all w)) (F ω) (input ω) :=
        h (Fin Z) (by rw [Fintype.card_fin]; exact (Nat.le_mul_of_pos_left Z pos).trans (Nat.le_add_right ..)) _
          ((cheap.comp all_small).mono (by rw [card_idx, add_comm]))
    _ ≤ (unif Ω).ex fun ω => ∑ j, error (A j) (fun x => bit j (F ω x)) (input ω) :=
        Law.ex_mono _ fun ω => le_trans (Law.pr_mono _ fun c wrong => not_forall.1 fun right =>
          wrong ((congrArg decode (funext right)).trans (decodes _))) (Law.pr_exists_le ..)
    _ < ∑ _j : Idx Y, δ := by rw [Law.ex_sum]; exact sum_lt_sum_of_nonempty positions fun j _ => good j
    _ = _ := by rw [sum_const, card_univ, card_idx, nsmul_eq_mul]

/-- Lemma 10.11, for values that are strings of bits. -/
theorem MildlyUnpredictable.exists_bit [AddCommGroup Y] [LinearBits Y] (pos : 0 < len Y)
    (h : MildlyUnpredictable F input (len Y * Z) (len Y * δ)) :
    ∃ j : Idx Y, MildlyUnpredictable (fun ω x => bit j (F ω x)) input Z δ := by
  have free : HasCirc (fun v : Idx Y → F2 => (bitsEquiv Y).symm v) 0 :=
    hasCirc_bits.1 (IsProj.id.hasCirc.congr fun v => funext fun j => bit_bitsEquiv_symm j v)
  exact exists_bit_of_decode free (bitsEquiv Y).symm_apply_apply pos h

/-- Lemma 10.11, for residues modulo 3. -/
theorem MildlyUnpredictable.exists_bit_F3 {F : Ω → X → F3} (h : MildlyUnpredictable F input (2 * Z + 24) (2 * δ)) :
    ∃ j : Idx F3, MildlyUnpredictable (fun ω x => bit j (F ω x)) input Z δ := by
  classical
  exact exists_bit_of_decode (t := 24) ((HasCirc.table (Function.invFun (bits (α := F3)))).mono (by simp [card_idx]))
    (Function.leftInverse_invFun Faithful.inj) (by simp) (by simpa using h)

end Mod2Mod3
