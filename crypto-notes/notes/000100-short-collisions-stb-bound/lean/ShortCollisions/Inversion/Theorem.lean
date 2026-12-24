import ShortCollisions.Inversion.Online
import ShortCollisions.Selection.Game
import Shared.Cryptography.Ideal.Simulation

/-!
# Inverting one of many images

A run queries its `D` points, executes the adversary on their images, and queries the output to see which image it has inverted. The
advice is traded for `S` such runs, and `online_le` bounds the chance of one more.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype Cryptography

namespace Inversion
variable {N M S T D : ℕ} [NeZero N] [NeZero M]

/-- **From an inverter with advice to offline runs and a selector.** -/
theorem exists_selector (hS : 1 ≤ S) (hT : 1 ≤ T) (targets : D ≤ T)
    (A : Adversary (Fin M → Fin N) (Fin M) (Fin N) (Fin D → Fin N) (Fin M) S T) {L : ℝ}
    (pos : 0 < (inversionGame N M D).success A) (hL : exp (-L) ≤ ((inversionGame N M D).success A / 2) ^ 2 / 4) :
    ∃ (off : Offline (randomFunction (Fin M) (Fin N)) S (3 * T) L) (sel : Selector (Fin M) (Fin N) (Fin D)),
      (∀ F y i, (sel y).result F (3 * T) = some i → ∃ x, (sel y).Asks F (3 * T) x ∧ F x = y i) ∧
      (inversionGame N M D).success A / 2 / 2 ≤
        off.law.ex fun F => (unif (Fin D → Fin M)).pr fun a => (sel fun i => F (a i)).result F (3 * T) ≠ none := by
  classical
  -- One more query shows which image the adversary has inverted, if any.
  let checked (z y) : QueryAlg (Fin M) (Fin N) (Option (Fin D)) :=
    (A.online z y).bind fun x => (QueryAlg.query x).map (Function.partialInv y)
  have few (z y) : (checked z y).AtMost (T + (0 + 1)) := (A.atMost z y).bind fun x => (QueryAlg.atMost_query x).map _
  let wins (z) (F : Fin M → Fin N) (a : Fin D → Fin M) : Prop := (checked z fun i => F (a i)).run F ≠ none
  -- Guess the advice.
  obtain ⟨z, moment⟩ := guess_advice (fun z F => (unif (Fin D → Fin M)).pr (wins z F)) (fun _ _ => Law.pr_nonneg _ _) A.advice pos.le
    ((unif (Fin M → Fin N)).ex_mono fun F => (unif (Fin D → Fin M)).pr_mono fun a (won : ∃ i, _ = F (a i)) => by
      simp only [wins, checked, QueryAlg.run_bind, QueryAlg.run_map, QueryAlg.run_query]
      exact fun h => Option.some_ne_none _ ((dite_eq_left (won.imp fun _ => Eq.symm)).symm.trans h))
  -- The selector is that algorithm. A run computes the images of its points and passes them to it.
  have evaluate (a : Fin D → Fin M) : HasQueries (fun (F : Fin M → Fin N) i => F (a i)) D :=
    (HasQueries.pi fun i => .query (a i)).mono (by simp)
  choose images cheap spec using evaluate
  choose run whole using fun a => Strategy.exists_of_atMost (((cheap a).bind (few z)).mono (show _ ≤ 3 * T by omega))
  choose sel part using fun y => Strategy.exists_of_atMost ((few z y).mono (show _ ≤ 3 * T by omega))
  have outcome (F a) : wins z F a ↔ (run a).result F (3 * T) ≠ none := by rw [(whole a F).1, QueryAlg.run_bind, spec]
  obtain ⟨off, helps⟩ := exists_offline (T := 3 * T) (randomFunction (Fin M) (Fin N)) run (wins z) (half_pos pos) hS
    (fun F F' a view won => (outcome F' a).2 (Strategy.result_eq view ▸ (outcome F a).1 won)) moment
    (by linarith [(inversionGame N M D).success_le_one A]) hL
  refine ⟨off, sel, fun F y i selected => ⟨(A.online z y).run F, (part y F).2 _ (by simp [checked]), ?_⟩, ?_⟩
  · simp only [(part y F).1, checked, QueryAlg.run_bind, QueryAlg.run_map, QueryAlg.run_query] at selected
    obtain ⟨found, chosen⟩ := Option.dite_none_right_eq_some.1 selected
    exact Option.some.inj chosen ▸ found.choose_spec.symm
  · simpa only [fun y F => (part y F).1] using helps

end Inversion

/-- **The bound on inverting one of `D ≤ T` images.** -/
theorem inversion_bound : InversionBound := by
  refine ⟨2 ^ 72, fun N M S T D _ _ ⟨_, hS, hD, targets⟩ => ?_⟩
  obtain ⟨hL, values, inputs⟩ := Selection.sizes N M
  generalize lg (4 * N * M) = L at *
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  have pos : 0 < min (M : ℝ) N := lt_min (Nat.cast_pos.2 (Nat.pos_of_neZero M)) hN
  have leM := min_le_left (M : ℝ) N
  have leN := min_le_right (M : ℝ) N
  generalize min (M : ℝ) N = m at *
  have hT := hD.trans targets
  have guessing : S * T / m ≤ L ^ 5 * ((S + D) * T / m) :=
    le_trans (by gcongr; simp) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
  -- There is nothing to prove unless `S T` is well below `min M N` and the adversary wins with probability above `1 / N`.
  rcases le_total m (2 ^ 10 * (S * (3 * T))) with large | sparse
  · have : 1 / (3 * 2 ^ 10) ≤ S * T / m := by rw [le_div_iff₀ pos]; linarith
    exact (Game.advantage_le_one _ _ _).trans (by linarith)
  refine Game.advantage_le _ (by positivity) fun A => ?_
  have inverse : (0 : ℝ) < 1 / N := by positivity
  rcases le_total ((inversionGame N M D).success A) (1 / N) with tiny | real
  · have : (1 / N : ℝ) ≤ S * T / m := div_le_div₀ (by positivity) (by exact_mod_cast Nat.mul_pos hS hT) pos leN
    linarith
  have square : exp (2 * L) = exp L * exp L := by rw [two_mul, exp_add]
  have grows : exp L ≤ exp (2 * L) := exp_le_exp.2 (by linarith)
  -- Trade the advice for offline runs.
  obtain ⟨off, sel, honest, helps⟩ := Inversion.exists_selector (L := 2 * L) hS hT targets A (inverse.trans_le real) <|
    calc exp (-(2 * L)) ≤ 1 / (4 * N * (4 * N)) := by rw [exp_neg, square, ← one_div]; gcongr
      _ = (1 / N / 2) ^ 2 / 4 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have sparseN : 2 ^ 10 * (S * (3 * T)) ≤ N := by exact_mod_cast sparse.trans leN
  have sparseM : 2 ^ 10 * (S * (3 * T)) ≤ M := by exact_mod_cast sparse.trans leM
  have fewer : (D : ℝ) ≤ N := Nat.cast_le.2 (by nlinarith)
  -- Bound the chance of the online run.
  have online := Inversion.online_le (L := 2 * L)
    ⟨hS, by omega, by rwa [card_fin], by rw [card_fin]; linarith, by rw [card_fin]; linarith⟩ (by linarith)
    (by rw [card_fin]; omega) (by rw [card_fin, card_fin, square]; gcongr <;> linarith) (by rw [card_fin]; omega) off honest
  simp only [card_fin] at online
  calc _ ≤ 4 * (2 ^ 62 * (2 * L) ^ 5 * ((S + D) * (3 * T : ℕ)) * (1 / M + 1 / N)) := by linarith
    _ ≤ 4 * (2 ^ 62 * (2 * L) ^ 5 * ((S + D) * (4 * T)) * (1 / m + 1 / m)) := by
        push_cast; gcongr; norm_num
    _ = _ := by ring

end ShortCollisions
