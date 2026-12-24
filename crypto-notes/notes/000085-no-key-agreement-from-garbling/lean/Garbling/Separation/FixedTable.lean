import Garbling.Separation.Format
import Garbling.Separation.Planting
import Garbling.Separation.Rare
import Shared.LinearAlgebra.Growth

/-!
# The attack on a fixed table (Lemma 7.5)

At the security parameter `κ` we make the attack fail on at most a fraction `1 / κ²` of the tables. On almost every
table it then works for all large `κ`.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Filter Shared

/-- A deterministic eavesdropper of polynomial cost with all four kinds of query. Her advice is a number. She asks
nothing at `κ = 0`, where a reduction may call her for free. -/
structure AdvisedEve where
  degree : ℕ
  algorithm (κ advice : ℕ) (transcript : List (List Bool)) : QueryAlg EveQuery Answer (List Bool)
  cost : ∀ κ advice tr, (algorithm κ advice tr).CostsAtMost EveQuery.length ((κ + 2) ^ degree * κ)

/-- Her guess at the key, when the oracle is `O`. -/
def AdvisedEve.run (eve : AdvisedEve) (O : EveQuery → Answer) (advice : ℕ → ℕ) (κ : ℕ) (tr : List (List Bool)) :
    List Bool := (eve.algorithm κ (advice κ) tr).run O

variable {A B M K : Type} {mode : Mode} {F : Format} {c k : ℕ}

/-- Lemma 7.5 for one protocol of cost `n`. The parameter `w` sets the accuracy, and the advice `j` is below `w²`. -/
theorem attack_on_most_tables (attack : AllProtocolsBroken mode F fun n => c * n ^ k)
    {P : OracleProtocol Query Answer A B M K} {n w : ℕ} (npos : 0 < n) (pos : 0 < w) (cheap : Cheap P Query.length n)
    (messages : P.messages ≤ n) :
    ∃ eve : ℕ → List M → QueryAlg EveQuery Answer K,
      (∀ j tr, (eve j tr).CostsAtMost EveQuery.length (w * w * n + c * (4 * (w * w * n)) ^ k)) ∧
      ∀ gap > 0, (randomTable mode).real
        {H | ¬∃ j < w * w, FindsKey (execution P (oracle F H)) (fun tr => (eve j tr).run (eveOracle F H)) gap} ≤
          4 / w / gap := by
  have tpos := Nat.mul_pos pos pos
  have n_le := Nat.le_mul_of_pos_left n tpos
  have w_le := (Nat.le_mul_self w).trans (Nat.le_mul_of_pos_right (w * w) npos)
  -- Attack the repeated protocol, with enough of the table drawn to cover every query.
  have parties : ProtocolCost (repeated P (w * w)) Query.length (4 * (w * w * n)) := fun O a ha b hb =>
    ((cheap.repeated _).protocolCost O a ha b hb).trans (by omega)
  obtain ⟨E, cost : EveCost E (c * (4 * (w * w * n)) ^ k), breaks⟩ :=
    attack _ _ _ _ _ _ (by omega) parties (messages.trans (by omega))
  obtain ⟨N, long⟩ := exists_gt (4 * (w * w * n + c * (4 * (w * w * n)) ^ k))
  rw [breaksWithLoss_iff (L := N) parties cost (by omega) (by omega)] at breaks
  obtain ⟨eve, eveCost, finds⟩ := exists_eavesdroppers pos cheap cost (breaks.mono (by gcongr; omega))
  refine ⟨fun j => eve ⟨j % (w * w), Nat.mod_lt _ tpos⟩, fun j => eveCost _, fun gap gpos => ?_⟩
  -- Whether one of the eavesdroppers succeeds does not depend on the rest of the table.
  have depends : DependsOn (fun H =>
      ∀ j, ¬FindsKey (execution P (oracle F H)) (fun tr => (eve j tr).run (eveOracle F H)) gap) (queriesUpTo N) := by
    intro H H' same
    have guesses (j tr) := ((local_eve (F := F) (eveCost j tr)).mono (n := N) (by omega)).dependsOn same
    simp only [execution_dependsOn (F := F) cheap.protocolCost (by omega) same, guesses]
  refine le_trans (MeasureTheory.measureReal_mono ?_) ((randomTable_real depends).trans_le (finds gap gpos))
  exact fun H fails j h => fails ⟨j, j.2, by simpa only [Nat.mod_eq_of_lt j.2]⟩

/-- **Lemma 7.5.** Take a protocol of polynomial cost that calls the five algorithms. There is an eavesdropper who, on
almost every table `H` and with suitable advice, finds the key when the protocol runs on `P_H`. -/
theorem attack_on_fixed_table {L : Language lengths} (attack : AllProtocolsBroken mode (format L) fun n => c * n ^ k)
    (P : ℕ → StringProtocol Call) {d : ℕ} (cost : ∀ κ, ProtocolCost (P κ) (Call.wires lengths) ((κ + 2) ^ d))
    (messages : ∀ κ, (P κ).messages ≤ (κ + 2) ^ d) :
    ∃ eve : AdvisedEve, ∀ᵐ H ∂randomTable mode, ∃ advice, PolyBounded advice ∧ ∀ᶠ κ in atTop,
      FindsKey (execution (P κ) (ofTable L H)) (eve.run (eveOracle (format L) H) advice κ) (1 / (κ + 2 : ℝ) ^ d) := by
  obtain ⟨w, w_poly, w_eq⟩ : ∃ w, PolyBounded w ∧ ∀ κ, w κ = 4 * (κ + 2) ^ d * (κ + 1) ^ 2 :=
    ⟨_, by fun_prop, fun _ => rfl⟩
  choose eve eveCost finds using fun κ => attack_on_most_tables attack (P := compile (P κ) algorithm)
    (n := 8 * (κ + 2) ^ d) (w := w κ) (by positivity) (by rw [w_eq]; positivity)
    ((cheap_of_protocolCost (cost κ)).compile fun call _ => algorithm_cost call) ((messages κ).trans (by omega))
  obtain ⟨degree, le⟩ := (polyBounded_iff_le_pow (f := fun κ =>
    w κ * w κ * (8 * (κ + 2) ^ d) + c * (4 * (w κ * w κ * (8 * (κ + 2) ^ d))) ^ k)).1 (by fun_prop)
  refine ⟨⟨degree, fun κ j tr => if κ = 0 then .ret [] else eve κ j tr, fun κ j tr => ?_⟩, ?_⟩
  · split_ifs with zero
    · trivial
    · exact (eveCost κ j tr).mono ((le κ).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)))
  have summable {κ : ℕ} (pos : 0 < κ) : 4 / w κ / (1 / (κ + 2 : ℝ) ^ d) ≤ 1 / (κ : ℝ) ^ 2 := by
    calc _ = 1 / (κ + 1 : ℝ) ^ 2 := by rw [w_eq]; push_cast; field_simp
      _ ≤ _ := by gcongr; simp
  filter_upwards [ae_eventually_avoids ((eventually_gt_atTop 0).mono fun κ pos =>
    (finds κ (1 / (κ + 2 : ℝ) ^ d) (by positivity)).trans (summable pos))] with H works
  obtain ⟨advice, good⟩ := (works.mono fun _ => not_not.1).choice
  refine ⟨advice, (w_poly.mul w_poly).of_eventually_le (good.mono fun _ h => h.1.le), ?_⟩
  filter_upwards [good, eventually_gt_atTop 0] with κ good pos
  have found := good.2
  rw [execution_compile] at found
  unfold AdvisedEve.run
  simp only [ite_eq_right pos.ne']
  exact found

end Garbling.Separation
