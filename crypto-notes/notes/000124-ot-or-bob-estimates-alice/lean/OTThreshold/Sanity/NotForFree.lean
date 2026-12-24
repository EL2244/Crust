import Shared.Complexity.Classes.Amplification
import Shared.Complexity.Machines.SpaceCounting
import Shared.Complexity.PolyTime.Circuit.Netlist
import OTThreshold.Background.Hidden
import OTThreshold.Interaction.Generated
import OTThreshold.PlainCommunication

/-! # OT does not exist by a slip of the definitions

Many of the theorems conclude that infinitely-often OT exists. That conclusion implies `P ≠ PSPACE`. For polynomial space is
enough to count the executions that fit a view, and so to make the best guess, and by Lemma 9.4 no protocol is an OT against
the best guesses. -/

noncomputable section
namespace OTThreshold.Sanity
open Complexity Cryptography

variable {V : Type}

/-- The best guess is the value that comes with the view more often. -/
theorem adv_eq_of_likelier (μ : Law (V × F2)) :
    adv μ = μ.ex fun p => bitSign p.2 * bitSign (if μ.mass (p.1, 1) ≤ μ.mass (p.1, 0) then 0 else 1 : F2) := by
  classical
  rw [isCondMean_condMean μ fun v => bitSign (if μ.mass (v, 1) ≤ μ.mass (v, 0) then 0 else 1 : F2)]
  refine μ.ex_congr_support fun ⟨v, y⟩ mem => ?_
  have seen : 0 < μ.pr (·.1 = v) := Law.pr_pos_iff.2 ⟨_, mem, rfl⟩
  have lead : μ.mass (v, 0) - μ.mass (v, 1) = condMean μ v * μ.pr (·.1 = v) := by
    simp only [Law.mass, Law.pr_eq, ← Law.ex_sub, ← Law.ex_const_mul]
    refine .trans (μ.ex_congr fun ⟨u, y⟩ => ?_) ((isCondMean_condMean μ fun u => if u = v then 1 else 0).trans
      (μ.ex_congr fun p => by split_ifs <;> simp [*]))
    rcases F2.eq_zero_or_one y with rfl | rfl <;> by_cases same : u = v <;> simp [same]
  simp only [← sub_nonneg (b := μ.mass (v, 1)), lead, mul_nonneg_iff_of_pos_right seen]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.1 h)]

theorem pdec_of_spaceDec (collapse : P = PSPACE) {p : ℕ × List Bool → Prop} (h : SpaceDec enc p) : PDec enc p := by
  let read (w : List Bool) : ℕ × List Bool := ((w.takeWhile fun b => b).length, (w.dropWhile fun b => b).tail)
  have easy : {w | p (read w)} ∈ P := collapse ▸ mem_PSPACE_iff.2 (h.pull read (show PTime enc read by unfold read; ptime))
  exact ((mem_P_iff.1 easy).pdec.pull (fun a : ℕ × List Bool => List.replicate a.1 true ++ false :: a.2)
    (show PTime enc _ by ptime)).congr fun a => by simp [read]

/-- If `P = PSPACE`, then efficient parties guess as well as unlimited ones. -/
theorem exists_best_predictor [Coded V] (collapse : P = PSPACE) {μ : ℕ → Law (V × F2)} (hμ : Samplable μ) :
    ∃ f : Predictor V, ∀ κ, adv (μ κ) = f.ex κ (μ κ) fun y t => y * t := by
  obtain ⟨n, g, hn, hg, draws⟩ := hμ
  let run (κ : ℕ) (r : List Bool) := g κ fun i => F2.ofBool (r.getD i false)
  let fits (y : F2) (a : ℕ × List Bool) (r : List Bool) := encode (run a.1 r).1 = a.2 ∧ (run a.1 r).2 = y
  have counts (y : F2) := SpaceDec.count (e := enc) (r := fits y) (m := fun a => n a.1)
    (PDec.space (by unfold fits run; ptime [hg.call, hn.call])) (by ptime [hn.call])
  have decides := pdec_of_spaceDec collapse <| ((counts 1).pair (counts 0)).test (fun _ c => c.1.val ≤ c.2.val) (by polytime)
  have mass (κ : ℕ) (v : V) (y : F2) : (μ κ).mass (v, y) = coinProb (n κ) (fits y (κ, encode v)) := by
    have bits : (law fun (r : Fin (n κ) → Bool) i => F2.ofBool (r i)) = unif (Str (n κ)) := law_bijective <|
      Function.bijective_iff_has_inverse.2 ⟨fun r i => F2.toBool (r i), fun _ => by simp, fun _ => by simp⟩
    rw [coinProb_eq_pr, draws, law, ← bits]
    exact (unif _).pr_congr (E := fun r : Fin (n κ) → Bool => (g κ fun i => F2.ofBool (r i)) = (v, y)) fun r => by
      simp [fits, run, encode_injective.eq_iff, Prod.ext_iff]
  have likelier : PDec (ext enc fun _ : ℕ => V) fun p => (μ p.1).mass (p.2, 1) ≤ (μ p.1).mass (p.2, 0) :=
    (decides.pull (fun p : Σ _ : ℕ, V => (p.1, encode p.2)) (show PTime _ _ by ptime)).congr fun p => by
      rw [mass, mass, coinProb, coinProb, div_le_div_iff_of_pos_right (by positivity), Nat.cast_le]
  refine ⟨.ofBit (X := fun κ v => if (μ κ).mass (v, 1) ≤ (μ κ).mass (v, 0) then 0 else 1)
    (efficient_iff.2 (.ite likelier (.const _) (.const _))), fun κ => ?_⟩
  simp only [Predictor.ex_mul, Predictor.mean_ofBit, adv_eq_of_likelier]

theorem P_ne_PSPACE_of_ioOTExists (h : IoOTExists) : P ≠ PSPACE := fun collapse => by
  obtain ⟨I, hI, π, hπ, ot⟩ := h
  have views := hπ.generated.samplable
  obtain ⟨f, hf⟩ := exists_best_predictor (V := View Unit) collapse (μ := fun κ => (π κ).source.forSender)
    (by dsimp only [Source.forSender]; efficient [views.call, hπ.outB.call])
  obtain ⟨g, hg⟩ := exists_best_predictor (V := View Unit × F2) collapse (μ := fun κ => (π κ).source.forReceiver)
    (by dsimp only [Source.forReceiver]; efficient [views.call, hπ.outA.call, hπ.outB.call])
  have weak := ot.isWeakOTOn
  obtain ⟨κ, -, small⟩ := exists_of_eventually hI
    ((((weak.sender f).add (weak.receiver g)).add (weak.error.const_mul zero_le_two)).eventually_le_add one_half_pos)
  linarith [(isPlain_source (π κ)).one_le_defects, hf κ, hg κ]

end OTThreshold.Sanity
