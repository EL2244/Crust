import ThreeXors.KinderWorld
import ThreeXors.KinderWorld.FromLpn
import Shared.Cryptography.OneWay.FromKeyAgreement

/-! # Tests of the statements

`Consistent` and `FromGoldreich` show that the assumptions can be met. Here broken pads and labels fail them, and the conclusion is not to
be had for free. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

/-- A pad whose key is always 0 is not pseudorandom: its product has low rank, and at most half of all matrices do. -/
theorem pad_needs_its_key {k M N r T : ℕ} {ε : ℝ} (thin : 4 * r < N) (test : HasCirc (rankTest (N := N)) T)
    {pad : Law (Pad k (Fin (M + 1) → Mat N) (Left N r × Right (M + 1) N r))} (known : ∀ p ∈ pad.support, p.key = 0)
    (h : Pseudorandom (pad.map (Pad.view product)) T ε) : 1 / 2 ≤ ε := by
  have close := h.accept (D := fun y => rankTest (y.2 0)) (test.comp_proj (by fun_prop)) 0
  have always : (pad.map (Pad.view product)).pr (fun y => rankTest (y.2 0) = 0) = 1 :=
    Law.pr_eq_one_iff (μ := pad) |>.2 fun p drawn => by
      simpa [Pad.view, known p drawn, combine] using rankTest_product thin p.factors 0 0
  have member : ((unif ((Fin k → Fin (M + 1) → Mat N) × (Fin (M + 1) → Mat N))).pr fun y => rankTest (y.2 0) = 0) =
      (unif (Mat N)).pr (rankTest · = 0) := by
    rw [← pr_unif_comp (law_apply (K := fun _ : Fin (M + 1) => Mat N) 0), Law.pr, ex_unif_pair]
    exact Law.ex_const _ ((unif (Fin (M + 1) → Mat N)).pr fun y => rankTest (y 0) = 0)
  have not_both (A : Mat N) (low : rankTest (A + 1) = 0) : ¬rankTest A = 0 := fun low' => by
    have sum := Matrix.rank_add_le A (A + 1)
    rw [add_same_left, Matrix.rank_one, Fintype.card_fin] at sum
    simp only [rankTest, ite_eq_left_iff, one_ne_zero, imp_false, not_not] at low low'
    omega
  have half := (pr_unif_comp (law_add_right (1 : Mat N)) (rankTest · = 0)).symm.trans_le ((unif (Mat N)).pr_mono not_both)
  rw [Law.pr_not] at half
  rw [always, member] at close
  linarith [le_of_abs_le close]

/-- If the selected label of c₀ can be computed from g alone, then comparing it with the label for 1 finds c₀. -/
theorem labels_need_hidden_bits {h k s : ℕ} {p : ℝ} (H : HintProblem h k) {f : Str H.codeLength → Str k} (easy : HasCirc f s)
    (ignores : ∀ g c, H.eval g c 0 = f g) (hard : Unpredictable H.game (s + 2 * k) p) : 1 - 1 / 2 ^ k ≤ p := by
  have size := (IsProj.hasCirc (s := 0) (f := fun y : Str H.codeLength × (Fin (h + 1) → F2 → Str k) => y.2 0 1)
    (by fun_prop)).eqTest (easy.comp_proj IsProj.id.fst)
  refine le_trans (H.draw.const_le_ex fun ⟨g, c⟩ => ?_) (hard _ (size.mono (by simp)))
  have rare := pr_eq_of_unif (law_apply (K := fun _ : Fin (h + 1) => Str k) 0) (f g)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at rare
  rw [← rare, ← Law.pr_not]
  refine Law.pr_mono (unif (Fin (h + 1) → Str k)) fun other differs => ?_
  obtain hidden | hidden := zero_or_one (c 0) <;> simp [select, hidden, ignores, differs]

/-- Pads and labels imply that one-way functions exist. -/
theorem kind_world_has_one_way_functions (pads : LowRankPadsExist) (labels : HardHintProblemsExist) :
    OneWayFunctionExists Polynomially := (pads_and_labels_give_encryption pads labels).oneWayFunctionExists

end ThreeXors.KinderWorld
