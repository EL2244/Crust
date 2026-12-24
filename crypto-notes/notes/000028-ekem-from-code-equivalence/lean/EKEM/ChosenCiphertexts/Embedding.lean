import EKEM.ChosenCiphertexts.Embedding.FirstCode
import EKEM.FourCodes.Rates.Scrambling
import EKEM.Scheme.Keys

/-! # The embedded key in the first and the last hybrid (Section 13, Step 5) -/

noncomputable section
namespace EKEM
open QuadraticSpace

namespace Embedding

theorem straighten_corner {C : Submodule F Word} (hC : C.SelfDual) (θ : Word) :
    straighten (corner (withPad C θ)) = straightener (red cornerFrame C) := by
  rw [corner, show (withPad C θ).map (.fst F Word F) = C from (Submodule.map_comp ..).symm.trans C.map_id]
  exact (straightener_spec (isFrame_cornerFrame.selfDual_red hC)).1

theorem move_second (b : Isometries Block) (C : Submodule F Word) (θ : Word) :
    move 1 id b (withPad C θ) = withPad (wordIsometry 1 1 b • C) (wordIsometry 1 1 b θ) := move_withPad 1 1 b C θ

variable (seed : List Bool) (f : Embedded → ℝ)

/-- The value of `f` at the honest key with the first code `C₀` and the mask `g`. -/
def honest (C₀ : Padded) (g : Mask n) : ℝ :=
  (solution fun M : _ × _ => Admissible M.1 ∧ graph M.1 M.2 = C₀).elim 0 fun M =>
    ((makeKey seed C₀ g).map (·.pk)).elim 0 fun pk => f ⟨M, pk, C₀, graph pk.T pk.t⟩

/-- If the four codes are scrambled copies of one, then the embedded key is an honest one. -/
theorem embed_scramble (blind : ∀ M pk C₀ C₁ (g₀ g₁ : Mask n) (a : Isometries Block),
      f ⟨M, pk, move g₀ a id C₀, move g₁ a id C₁⟩ = f ⟨M, pk, C₀, C₁⟩)
    (s : Scrambler) {P : Padded} {X : Square} (hX : X = scramble s fun _ _ => P) {b : Isometries Block}
    (hb : straighten (corner (X false false)) = b) :
    (embed seed X).elim 0 f = honest seed f (move 1 id b (X false false)) (s.1 false true * (s.1 false false)⁻¹) := by
  have below (j : Bool) (a : Isometries Block) : move 1 id a (X true j) =
      move (s.1 true j * (s.1 false j)⁻¹) ⇑(s.2.1 true * (s.2.1 false)⁻¹) id (move 1 id a (X false j)) := by
    simp only [hX, scramble, ← Orthogonal.coe_one (K := F) (V := Block), move_move, one_mul, inv_mul_cancel_right]
  have beside : X false true = move (s.1 false true * (s.1 false false)⁻¹) id ⇑(s.2.2 true * (b * s.2.2 false)⁻¹)
      (move 1 id b (X false false)) := by
    simp only [hX, scramble, ← Orthogonal.coe_one (K := F) (V := Block), move_move, one_mul, inv_mul_cancel_right]
  have key := congrArg (fun C => (makeKey seed C 1).map (·.pk)) beside
  simp only [makeKey_move seed (move 1 id b _), one_mul] at key
  rw [honest, ← key, embed, hb]
  cases solution fun M : _ × _ => Admissible M.1 ∧ graph M.1 M.2 = move 1 id b (X false false) with
  | none => rfl
  | some M =>
    cases made : makeKey seed (X false true) 1 with
    | none => rfl
    | some sk =>
      obtain ⟨valid, -, second⟩ := makeKey_spec made
      simp only [Option.bind_some, Option.map_some, Option.elim_some, second]
      rw [below, show ⇑sk.a = valid.toIsometry from rfl, below, blind]

end Embedding
open Embedding

/-- In `Hyb₀` the embedded key is an honest one, for every observer that cannot see masks on the two lower codes, or a
common isometry of their first block. -/
theorem honest_le_embed_hybrid_zero {seed : List Bool} (_ : seed.length = 512) (f : Embedded → ℝ)
    (nonneg : ∀ e, 0 ≤ f e) (le_one : ∀ e, f e ≤ 1)
    (blind : ∀ M pk C₀ C₁ (g₀ g₁ : Mask n) (a : Isometries Block),
      f ⟨M, pk, move g₀ a id C₀, move g₁ a id C₁⟩ = f ⟨M, pk, C₀, C₁⟩) :
    (uniformMatrix.ex fun T => (unif (Fin R → F)).ex fun t => (unif (Mask n)).ex fun g =>
      (makeKey seed (graph T t) g).elim 0 fun sk => f ⟨(T, t), sk.pk, graph T t, graph sk.pk.T sk.pk.t⟩) ≤
        ((hybrid 0).ex fun X => (embed seed X).elim 0 f) + 1 / 2 ^ 900 := by
  let φ (C : Submodule F Word) := (unif Word).ex fun θ => (unif (Mask n)).ex (honest seed f (withPad C θ))
  have bounds (C₀ g) : honest seed f C₀ g ∈ Set.Icc 0 1 := by
    unfold honest
    cases solution (α := _ × _) _ <;> cases makeKey seed C₀ g <;> simp [nonneg, le_one]
  -- The hybrid gives an honest key for a straightened uniform code.
  have embedded : ((hybrid 0).ex fun X => (embed seed X).elim 0 f) =
      (randomSelfDual Word).ex fun C => φ (straightening C • C) := by
    let ψ (s : Scrambler) := wordIsometry (s.1 false false) (s.2.1 false) (s.2.2 false)
    rw [ex_hybrid, ← (Law.ex_congr (unif Scrambler) fun s =>
      invariant_randomSelfDual (ψ s) fun C => φ (straightening C • C)).trans (Law.ex_const ..),
      Law.ex_comm (unif Scrambler)]
    refine Law.ex_congr_support _ fun C hC => ?_
    have hC (s) := (ψ s).selfDual_smul.2 (mem_support_randomSelfDual.1 hC)
    have masked (θ) : scrambled (fun X => (embed seed X).elim 0 f) (fun _ _ => withPad C θ) =
        (unif Scrambler).ex fun s => (unif (Mask n)).ex
          (honest seed f (withPad (straightening (ψ s • C) • ψ s • C) ((straightening (ψ s • C) * ψ s) θ))) := by
      let t (g : Mask n) : Scrambler := (fun _ j => if j then g else 1, 1)
      rw [← (Law.ex_congr (unif (Mask n)) fun g => scrambled_scramble _ (t g) _).trans (Law.ex_const ..)]
      refine (Law.ex_comm ..).trans (Law.ex_congr _ fun s => ?_)
      refine Eq.trans (Law.ex_congr _ fun g => ?_) ((ex_unif_comp (law_mul_left (s.1 false true)) _).trans
        (ex_unif_comp (law_mul_right (s.1 false false)⁻¹) _))
      have first : scramble (s * t g) (fun _ _ => withPad C θ) false false = withPad (ψ s • C) (ψ s θ) :=
        (move_withPad ..).trans (by simp [t, ψ])
      have corner := straighten_corner (hC s) (ψ s θ)
      rw [← first] at corner
      beta_reduce
      rw [scramble_scramble, embed_scramble seed f blind _ rfl corner, first, move_second]
      simp [t, straightening]
    simp only [padIndex, ite_true, masked]
    rw [Law.ex_comm]
    refine Law.ex_congr _ fun s => Eq.trans ?_
      (ex_unif_comp (law_bijective (straightening (ψ s • C) * ψ s).bijective) _)
    rw [unif_pi]
    exact Law.ex_pi_apply (fun _ : Fin 3 => unif Word) 0 fun θ => (unif (Mask n)).ex
      (honest seed f (withPad _ ((straightening (ψ s • C) * ψ s) θ)))
  -- The real game gives one for the code of a uniform matrix.
  have real (T) (hT : T ∈ uniformMatrix.support) : ((unif (Fin R → F)).ex fun t => (unif (Mask n)).ex fun g =>
      (makeKey seed (graph T t) g).elim 0 fun sk => f ⟨(T, t), sk.pk, graph T t, graph sk.pk.T sk.pk.t⟩) =
        φ (matrixCode T) := by
    have admissible : Admissible T := ((Law.mem_support_cond (pr_unif_pos ⟨0, by simp [Admissible]⟩)).1 hT).2
    refine Eq.trans (Law.ex_congr _ fun t => Law.ex_congr _ fun g => ?_)
      (ex_withPad_matrixCode T fun C₀ => (unif (Mask n)).ex (honest seed f C₀)).symm
    rw [honest, solution_eq_some (a := (T, t)) ⟨admissible, rfl⟩
      fun M h => Prod.ext_iff.2 (graph_injective h.2)]
    cases makeKey seed (graph T t) g <;> rfl
  have close := (abs_sub_le_iff.1 (close_straightened.abs_ex_sub_le (φ := φ)
    (fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => (bounds ..).1)
    fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (bounds ..).2)).2
  rw [Law.ex_congr_support _ real, embedded, ← sub_le_iff_le_add']
  exact close.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega)))

/-- In `Hyb₂` the pad of the first lower code hides any message. -/
theorem embed_hybrid_two (seed : List Bool) (K : Message) :
    ((hybrid 2).map fun X => (embed seed X).map fun e => { e with C₀ := withMessage K e.C₀ }) =
      (hybrid 2).map (embed seed) := by
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_map, ex_hybrid, scrambled, Law.ex_comm _ (unif Scrambler)]
  refine Law.ex_congr _ fun s => Law.ex_congr_support _ fun C hC => ?_
  let ψ (i j : Bool) := wordIsometry (s.1 i j) (s.2.1 i) (s.2.2 j)
  have shift (C θ) : withMessage K (withPad C θ) = withPad C (θ + (0, 0, -messageVector K)) := Submodule.ext fun c => by
    rw [mem_withMessage, mem_withPad, mem_withPad, map_add, LinearMap.add_apply, ← eq_add_neg_iff_add_eq]
    simp [form_prod, form_comm (messageVector K)]
  -- Adding `δ` to the third pad has the same effect.
  obtain ⟨δ, hδ⟩ := (straightening (ψ false false • C) * ψ true false).bijective.2 (0, 0, -messageVector K)
  refine Eq.trans ?_ (ex_unif_comp (law_add_right (Pi.single 2 δ : Fin 3 → Word)) _)
  refine Law.ex_congr _ fun θ => congrArg φ ?_
  have corner := straighten_corner ((ψ false false).selfDual_smul.2 (mem_support_randomSelfDual.1 hC))
  simp only [ψ, straightening, Orthogonal.mul_apply] at corner hδ
  simp [-wordIsometry_apply, embed, scramble, padIndex, move_withPad, corner, move_second, Option.map_bind,
    Function.comp_def, shift, hδ]

end EKEM
