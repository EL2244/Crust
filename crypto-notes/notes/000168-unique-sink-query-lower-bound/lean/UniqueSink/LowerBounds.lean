import UniqueSink.Prediction
import UniqueSink.LowerBounds.Hardness
import UniqueSink.LowerBounds.Parameters
import UniqueSink.Jumping

/-!
# The hard cubes

Section 6 of the paper. For given parameters, take a random instance of level `L` on `4 P` blocks. Its orientation is an input
of the first problem, and its objective function is an input of the second. Every answer can be read off the output of the run,
and a vertex with a persistent coordinate is not the sink. So Proposition 5.7 is just what Proposition 6.2 needs.
-/

noncomputable section
namespace UniqueSink.Parameters
open Finset

variable {n : ℕ} (c : Parameters n)

/-- The first `4 P h 16^L` coordinates. -/
def coords : Finset (Fin n) := univ.map (Fin.castLEEmb c.fits)

theorem card_coords : #c.coords = 4 * c.P * (16 ^ c.L * c.h) := by
  rw [coords, card_map, card_univ, Fintype.card_fin]
  ring

/-- The script of an instance on these coordinates. -/
def script (I : Instance n c.L) : Script n := I.script c.h c.coords (4 * c.P)

theorem depth_lt (I : Instance n c.L) : (c.script I).depth < n := by
  have fits : 4 * c.P * 16 ^ c.L ≤ n := le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ c.h_pos)) c.fits
  have : 4 * c.P ≤ 4 * c.P * 16 ^ c.L := Nat.le_mul_of_pos_right _ (by positivity)
  have := c.P_pos
  exact I.depth_le.trans_lt (by rw [Nat.mul_sub_one]; omega)

/-- The acyclic unique sink orientation of an instance. -/
def cube (I : Instance n c.L) : (findSink n).Input :=
  ⟨(c.script I).outmap c.h, I.keepsLightBlocks.isUniqueSinkOrientation c.h, I.keepsLightBlocks.isAcyclic c.h⟩

/-- The completely unimodal function of an instance. -/
def objective (I : Instance n c.L) : (findMinimum n).Input :=
  ⟨(c.script I).value c.h, Script.isCompletelyUnimodal (c.depth_lt I) I.keepsLightBlocks c.h, Script.value_lt (c.depth_lt I) c.h⟩

/-- A query may reveal anything about the vertex, its history and its outmap, and still the sink is hard to find. -/
theorem resists {p : Problem n} (input : Instance n c.L → p.Input) (reveal : Vertex n → List Bool → Finset (Fin n) → p.Answer)
    (answers : ∀ I v, p.answer (input I) v = reveal v (history (run c.h v (c.script I) [])) ((c.script I).outmap c.h v))
    (solution : ∀ I v, p.IsSolution (input I) v → (c.script I).outmap c.h v = ∅) : Resists (law input) c.steps c.error := by
  refine HoldsOut.resists (time := releaseTime c.P) (fun t inTime v J => ?_) failure_nonneg
  refine (holds c.P_pos c.h_pos c.L c.coords _ c.card_coords le_rfl t inTime v J).map
    (fun out => reveal v out.1 {i | out.2 (fun _ => false) i ≠ v i}) fun I _ many => ⟨answers I v, fun solves => ?_⟩
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_mul_pos_left ((Nat.mul_pos c.h_pos (Nat.mul_pos four_pos c.P_pos)).trans_le many))
  have outgoing : i ∈ (c.script I).outmap c.h v :=
    Script.mem_outmap.2 (result_ne_of_persistent hi (absurd (Instance.writes I c.card_coords v i (mem_persistent.1 hi).1)))
  exact notMem_empty i (solution I v solves ▸ outgoing)

theorem cubes_resist : Resists (law c.cube) c.steps c.error :=
  c.resists c.cube (fun _ _ S => Set.indicator (S : Set (Fin n)) 1) (fun _ _ => rfl) fun _ _ => id

theorem objectives_resist : Resists (law c.objective) c.steps c.error := by
  have induces (I) : descent (c.objective I).1 = (c.script I).outmap c.h :=
    Script.descent_value (c.depth_lt I) I.keepsLightBlocks c.h
  refine c.resists c.objective
    (fun _ σ S => Fin.append (binary (2 * n) (2 ^ n * position n σ + number S)) (Set.indicator (S : Set (Fin n)) 1))
    (fun I v => congrArg (fun s : Outmap n => Fin.append _ (Set.indicator (s v : Set (Fin n)) 1)) (induces I))
    fun I v least => ?_
  rw [← induces]
  exact filter_false_of_mem fun i _ => not_lt.2 (least _)

/-- The other side: `n ^ (L + 1)` jumps solve each of these cubes. -/
theorem cube_yields (I : Instance n c.L) (v : Vertex n) : ∃ k ≤ n ^ (c.L + 1), (c.cube I).1 ((jump (c.cube I).1)^[k] v) = ∅ :=
  ⟨_, Nat.pow_le_pow_left (card_finset_fin_le c.coords) _, I.jump_reaches_sink c.h_pos c.card_coords (by
    rw [card_coords, mul_assoc]
    exact Nat.le_mul_of_pos_right 4 (Nat.mul_pos c.P_pos (Nat.mul_pos (by positivity) c.h_pos))) v⟩

end UniqueSink.Parameters
