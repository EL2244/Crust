import ThreeXors.IndependentFactors.Shifts.Reduction.RealizingTheTools
import ThreeXors.IndependentFactors.Shifts.Reduction.SizesOfIndexSets
import ThreeXors.PublicKeys.KeyEncapsulation.ChainOfPrograms
import ThreeXors.ThreeObjects.HintProblem.PlantedLabelsAndChains
import Foundations.Bridge.Oracle
import Foundations.Bridge.PolySize
import Foundations.Circuit.Select
import Foundations.Math.Fold
import Foundations.Math.Loss
import Foundations.Math.TwoPow
import Foundations.Notions.ObfuscationLevels
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Bits.Padding
import Foundations.PolyTime.Calculus.Budget
import Foundations.PolyTime.Circuit.RichAdvice
import Foundations.PolyTime.Machine.Circuit
import Foundations.Prob.Beside
import Foundations.Prob.HashGiven
import Foundations.Prob.Predict
import Foundations.Prob.Shared
import Foundations.Prob.SharedCirc
import Foundations.Prob.Stream

/-! # Conditions on the numbers

In a small setting with enough chunks and coordinates (`Setting.Room`), the length Z = 2^n of a table bounds all index
sets of the reduction (`few_two_pow`, `lossBounds_two_pow`). This is the check of (Size bounds) in the proof of Theorem
27.20. The number of aggregates is at most `seedBound` (`card_seed_le`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Setting

/-- The bound on the number of aggregates, for the top level `L₀` and `nI` reference labels. The last two summands count
those of the noise factors, whose sharings have `b` stages. -/
def seedBound (c b L₀ nI : ℕ) : ℕ := 2 ^ expAggregate c * ((L₀ + 1) * nI + 1) + 196 * b + 1333

/-- There are enough chunks and coordinates to name everything. -/
structure Setting.Room (T : Setting) (τ : Lane.Tools T.σ) (u a b c e m : ℕ) : Prop where
  /-- With H chunks, 2^u is at most H^3. -/
  base : 2 ^ u ≤ Fintype.card T.C.Chunk ^ 3
  /-- So the index sets of the factor data have at most H^e elements. -/
  le : 3 * (7 * unit c + a) ≤ e
  /-- H^e also bounds the number of stacks of a branching program. This is why the circuits must be shallow. -/
  depth : (2 * (2 ^ T.t * ((T.E + 1) * Fintype.card T.DecWire) + 1) + 2) ^ (T.E + 3) ≤ Fintype.card T.C.Chunk ^ e
  /-- The basic names in the sharings of the noise factors have length at most `m`. -/
  words : ∀ t, (τ.fall t).m ≤ m
  /-- The resulting bound on all index sets is at most the length 2^n of a table. -/
  coords : (expAll c a b T.R + 5 * Lane.areas e τ.b m) * u ≤ T.n

namespace Whole

variable {S : Whole} {k u a b c e m : ℕ}

/-- The bound on the number of all aggregates, those of the noise factors included. -/
theorem card_seed_le (h : S.Bounded k c) : Fintype.card S.Seed ≤ seedBound c S.τ.b S.L₀ S.L.nI := by
  have first := Engine.card_first_aggregates_le (S := S.toEngine) h
  have lanes : Fintype.card S.lanes.Letter ≤ Fintype.card Srt * (4 + 2 + (1 + 8 * S.τ.b) + 6 * (S.τ.b + 1)) +
    2 * Fintype.card (Srt × Fin 7 × Form) + 3 * Fintype.card Frame := (S.D.coding S.τ S.ν).card_letter_le
  have form : Fintype.card Form = 5 := by
    have e : Form ≃ Fin 5 := ⟨fun | .none => 0 | .final => 1 | .coarse => 2 | .half false => 3 | .half true => 4,
      fun | 0 => .none | 1 => .final | 2 => .coarse | 3 => .half false | 4 => .half true,
      by rintro (_ | _ | _ | _ | _) <;> rfl, fun | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [card_frame, show Fintype.card Srt = 14 from by simp, show Fintype.card (Srt × Fin 7 × Form) = 490 from by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, form]] at lanes
  rw [Fintype.card_sum, seedBound]
  omega

variable (h : S.Small k u a b c) (room : S.Room S.τ u a b c e m) (short : S.ν.Short e)
include h room

omit h in
/-- A power of 2^u that `Setting.Room` allows for is at most the length of a table. -/
private theorem le_two_pow {x i : ℕ} (hx : x ≤ (2 ^ u) ^ i) (hi : i ≤ expAll c a b S.R + 5 * Lane.areas e S.τ.b m) :
    x ≤ 2 ^ S.n :=
  hx.trans ((pow_mul' ..).ge.trans (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right u hi).trans room.coords)))

omit room in
/-- The common exponent covers the constants and the bins. -/
private theorem le_expAll : 100 * c ≤ expAll c a b S.R ∧ 7 * unit c ≤ expAll c a b S.R := by
  have := h.le
  have := h.le_unit
  have : 10 * unit c + a + b ≤ expRoot c a b (S.R + 1) := expRoot_mono (by omega) a b (Nat.zero_le _)
  unfold expAll
  omega

/-- The index sets of the factor data have at most H^e elements, where H is the number of chunks. -/
theorem few_factorData_of_room : S.D.Few e := Engine.few_laneData h _ _ _ room.base room.le room.depth

include short

/-- The length of a table bounds the index sets of the hybrids. -/
theorem few_two_pow : S.Few (2 ^ S.n) :=
  Whole.few h
    ((((few_factorData_of_room h room).count_le room.words short)).trans (Nat.pow_le_pow_left h.A.codes.chunk _))
    (le_two_pow room le_rfl le_rfl)

/-- The length of a table bounds the index sets that enter the loss in realizing the gadgets. -/
theorem lossBounds_two_pow : S.LossBounds (2 ^ S.n) := by
  have := h.le
  obtain ⟨_, _⟩ := le_expAll h
  have chunk := h.A.codes.chunk
  -- The bounds for the noise factors follow from those on the factor data.
  obtain ⟨two, word, nodes, levels, sorts, words⟩ := (few_factorData_of_room h room).bounds room.words short
    (le_two_pow room (Nat.pow_le_pow_left chunk _) (by omega))
  refine ⟨two, le_two_pow room (i := c + 4) ?_ (by omega),
    fun x => le_two_pow room (Engine.cardLe_binsOfBatch h x).card_le (by omega),
    fun i hi b _ => le_two_pow room (((S.stair i).card_child_le S.ht b 0).trans
      (pow_le_pow chunk (Nat.two_pow_pos u) (h.stair i hi))) (by omega),
    fun i hi => le_two_pow room (i := 4 * c + 4) ?_ (by omega), word, nodes, levels, sorts, words⟩
  -- The number of steps of the generator family.
  · simpa only [Fintype.card_option] using
      (((h.productTypes.prod (h.A.const (α := Fin 2))).option.prod h.generatorComponents).option.mono
         (b := c + 4)).card_le
  -- The tasks and the other index sets at the top of a sharing.
  · have len := h.stair i hi
    have len' : 14 * (S.stair i).m + 7 ≤ c := le_trans (by rw [Stair.len_eq]; omega) len
    have tasks : CardLe (2 ^ u) ((S.stair i).Task S.Short S.NodeSets) _ :=
      (h.topProds hi).prod (h.nodeSets.prod h.bits)
    simpa only [Fintype.card_option, Fintype.card_sum] using
      (((h.cores.sum tasks).sum ((S.stair i).wordTopCol.cardLe h.A.chunks)).option.mono (b := 4 * c + 4)).card_le

end Whole

end Pke.IndependentFactors.Shift
