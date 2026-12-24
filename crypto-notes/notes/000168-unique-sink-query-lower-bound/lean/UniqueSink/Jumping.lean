import UniqueSink.Construction
import UniqueSink.UniqueSinks

/-!
# Jumping to the target solves every instance

Proposition 7.1: from any vertex, repeatedly replacing `v` by its target reaches the sink in at most `m ^ (L + 1)` steps.

Where the paper counts prefixes of histories, we follow the walk through the script. In a phase it jumps as it would in the
decoy. If it ever does anything else, then either the first write is refused and the walk ends, or it lands on the phase's
first block, and from then on it jumps as it would in the next phase. So a phase costs only two steps more than its decoy.
-/

namespace UniqueSink
open Finset

/-! ## Iterating a map -/

section Iteration
variable {α : Type} {t t' : α → α} {M N : ℕ} {v : α}

/-- From `v`, the map reaches a fixed point within `N` steps. -/
def Settles (t : α → α) (N : ℕ) (v : α) : Prop := t.IsFixedPt (t^[N] v)

theorem Settles.mono (settles : Settles t M v) (le : M ≤ N) : Settles t N v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  rwa [Settles, Function.iterate_add_apply, Function.iterate_fixed settles]

theorem Settles.before (settles : Settles t N (t v)) : Settles t (N + 1) v := settles

/-- If the walk follows that of `t'` until it is within `M` steps of its end, then it is at most `M` steps longer. -/
theorem Settles.follow (region : α → Prop) (follows : ∀ v, region v → t v = t' v ∧ region (t v) ∨ Settles t M v)
    (inside : region v) (settles : Settles t' N v) : Settles t (M + N) v := by
  induction N generalizing v with
  | zero => exact (follows v inside).elim (fun same => Settles.mono (M := 0) (same.1.trans settles) (Nat.zero_le _)) id
  | succ N ih =>
    rcases follows v inside with ⟨same, still⟩ | soon
    · exact (ih still (same ▸ settles)).before
    · exact soon.mono (Nat.le_add_right ..)

end Iteration

/-! ## Jumping in a script -/

variable {n h M N : ℕ}

/-- Wherever the script stands in a larger one, jumping to its targets reaches a fixed point within `N` steps. -/
def Script.SolvedIn (s : Script n) (h N : ℕ) : Prop :=
  ∀ sets z, (∀ S ∈ sets, Block.IsIn S z) → ∀ v, Settles (fun v => result (run h v s sets) z) N v

theorem Script.SolvedIn.mono {s : Script n} (solved : s.SolvedIn h M) (le : M ≤ N) : s.SolvedIn h N :=
  fun sets z written v => (solved sets z written v).mono le

/-- On each vertex, the script either goes on to `decoy`, always in the same state, or writes only inside `W`. -/
def Script.LeadsTo (s decoy : Script n) (h : ℕ) (W : Finset (Fin n)) : Prop :=
  ∀ sets z, (∀ S ∈ sets, Block.IsIn S z) → ∃ sets' z', (∀ S ∈ sets', Block.IsIn S z') ∧
    ∀ v, result (run h v s sets) z = result (run h v decoy sets') z' ∨ ∀ i ∉ W, ¬Writes (run h v s sets) i

theorem Phase.leadsTo (φ : Phase n) {pass : ℕ → Script n} {decoy : Script n} {k : ℕ}
    (within : ∀ j < k, (pass j).Within (φ.rest j)) : (φ.script pass decoy k).LeadsTo decoy h (φ.rest k) := by
  induction k with
  | zero => exact fun sets z written => ⟨sets, z, written, fun _ => .inl rfl⟩
  | succ k ih =>
    intro sets z written
    obtain ⟨sets', z', written', later⟩ := ih (fun j hj => within j (by omega)) _ _ (isIn_afterWrite written (φ.block k) true)
    refine ⟨sets', z', written', fun v => ?_⟩
    have outside {τ o} (rest : ∀ i ∉ φ.rest k, ¬Writes τ i) : ∀ i ∉ φ.rest (k + 1), ¬Writes ((φ.block k, o) :: τ) i :=
      fun i hi writes => (writes_cons.1 writes).elim (fun now => hi (φ.mem_block.1 now).1)
        (rest i fun left => hi (φ.rest_succ k left))
    rw [script]
    by_cases allowed : Allowed h v sets (φ.block k)
    · cases test : decide ((φ.block k).Heavy h v) <;> rw [run_of_allowed allowed test]
      · exact .inr (outside fun i => (within k (by omega)).not_writes)
      · exact (later v).imp_right outside
    · simp [run_of_refused allowed]

/-- The first block of a phase. While it is heavy the walk follows the decoy, and once it is light it stays light. -/
theorem Script.solvedIn_block (hh : 0 < h) {B : Block n} {next : Bool → Script n} {decoy : Script n} {W : Finset (Fin n)}
    (disjoint : ∀ i ∈ B.coords, i ∉ W) (ifLight : (next false).Within W) (ifHeavy : (next true).LeadsTo decoy h W)
    (later : (next false).SolvedIn h N) (inner : decoy.SolvedIn h M) : (block B next).SolvedIn h (N + (M + 2)) := by
  intro sets z written v
  let t (v : Vertex n) := result (run h v (block B next) sets) z
  have lands {v o} (allowed : Allowed h v sets B) (test : decide (B.Heavy h v) = o)
      (stays : ∀ i ∉ W, ¬Writes (run h v (next o) (afterWrite sets B o)) i) : ¬B.Heavy h (t v) := by
    refine Block.IsIn.not_heavy (fun i inB => ?_) hh
    simp only [t, run_of_allowed allowed test, result_cons, result_of_not_writes (stays i (disjoint i inB)), B.isIn_write z inB]
  -- A vertex that refuses the block jumps to `z`, which has no witnesses and so refuses it too.
  have refusing {v} (refused : ¬Allowed h v sets B) : Settles t 1 v := by
    have again : ¬Allowed h z sets B := fun allowed =>
      refused fun S hS => absurd (allowed S hS) (((written S hS).leaves B).not_heavy hh)
    show t (t v) = t v
    simp only [t, run_of_refused refused, result_nil, run_of_refused again]
  -- A vertex for which the block is light jumps as it would in the next phase, and the block stays light.
  have light {v} (light : ¬B.Heavy h v) : Settles t (1 + N) v := by
    refine .follow (¬B.Heavy h ·) (fun v light => ?_) light (later _ _ (isIn_afterWrite written B false) v)
    refine (em (Allowed h v sets B)).imp (fun allowed => ?_) refusing
    exact ⟨congrArg (result · z) (run_of_allowed allowed (decide_eq_false light)),
      lands allowed (decide_eq_false light) fun i => ifLight.not_writes⟩
  -- A vertex for which the block is heavy jumps as it would in the decoy, or else lands on the block.
  obtain ⟨sets', z', written', leads⟩ := ifHeavy _ _ (isIn_afterWrite written B true)
  refine Settles.mono (.follow (M := 1 + N + 1) (fun _ => True) (fun v _ => ?_) trivial (inner _ _ written' v)) (by omega)
  by_cases allowed : Allowed h v sets B
  · by_cases heavy : B.Heavy h v
    · rcases leads v with same | stays
      · exact .inl ⟨(congrArg (result · z) (run_of_allowed allowed (decide_eq_true heavy))).trans same, trivial⟩
      · exact .inr (light (lands allowed (decide_eq_true heavy) stays)).before
    · exact .inr ((light heavy).mono (by omega))
  · exact .inr ((refusing allowed).mono (by omega))

theorem solvedIn_finish (hh : 0 < h) (W : Finset (Fin n)) (y : Vertex n) : (finish W y).SolvedIn h 4 :=
  have halt : (Script.halt : Script n).SolvedIn h 1 := fun _ _ _ _ => rfl
  Script.solvedIn_block (W := ∅) (next := fun _ => .halt) (decoy := .halt) (M := 1) (N := 1) hh
    (fun i _ => notMem_empty i) trivial (fun sets z written => ⟨sets, z, written, fun _ => .inl rfl⟩) halt halt

/-- There are at most `k` phases, and each costs two steps more than its decoy. -/
theorem solvedIn_phases (hh : 0 < h) {b total k : ℕ} {secret : Name n → Secret n} {decoy : Name n → Finset (Fin n) → ℕ → Script n}
    {a : Name n} {W : Finset (Fin n)} (within : ∀ a W k, (decoy a W k).Within W)
    (inner : ∀ a W, ∀ j ≤ k, (decoy a W j).SolvedIn h M) : (phases b total secret decoy a W k).SolvedIn h (4 + k * (M + 2)) := by
  refine phases_induction within (fun _ j s => j ≤ k → s.SolvedIn h (4 + j * (M + 2)))
    (fun W _ y _ => (solvedIn_finish hh W y).mono (by omega)) (fun a W j x pass pos inside later le => ?_) le_rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 pos
  rw [Nat.succ_mul, ← add_assoc]
  exact Script.solvedIn_block hh (fun i hi => ((Phase.mem_block _).1 hi).2) (inside j (by omega))
    (Phase.leadsTo _ fun i hi => inside i (by omega)) (later j (by omega) (by omega)) (inner a W _ le)

theorem Instance.solvedIn (hh : 0 < h) {ℓ k m : ℕ} (I : Instance n ℓ) {W : Finset (Fin n)} (large : 4 ≤ m)
    (size : k * 16 ^ ℓ ≤ m) : (I.script h W k).SolvedIn h (m ^ (ℓ + 1)) := by
  induction ℓ generalizing W k with
  | zero => exact (solvedIn_finish hh _ _).mono (by simpa using large)
  | succ ℓ ih =>
    have sixteen : 16 * k * 16 ^ ℓ ≤ m := size.trans_eq' (by ring)
    refine (solvedIn_phases hh (fun _ _ _ => script_within _) fun a W j le => ih _ (le_trans (by gcongr) sixteen)).mono ?_
    have decoy : 4 ≤ m ^ (ℓ + 1) := large.trans (Nat.le_self_pow (by omega) m)
    have blocks : 16 * k ≤ m := (Nat.le_mul_of_pos_right _ (by positivity)).trans sixteen
    rw [pow_succ' m (ℓ + 1)]
    generalize m ^ (ℓ + 1) = M at decoy
    linarith [Nat.mul_le_mul_right M blocks, Nat.mul_le_mul_left k decoy, Nat.mul_le_mul large decoy, Nat.zero_le (k * M)]

/-- **Proposition 7.1.** In every instance of level `L` on `m ≥ 4` coordinates, and from any vertex, `m ^ (L + 1)` jumps end at
the sink. -/
theorem Instance.jump_reaches_sink {L k : ℕ} (hh : 0 < h) (I : Instance n L) {W : Finset (Fin n)} (size : #W = k * (16 ^ L * h))
    (large : 4 ≤ #W) (v : Vertex n) :
    (I.script h W k).outmap h ((jump ((I.script h W k).outmap h))^[#W ^ (L + 1)] v) = ∅ := by
  have jump_eq (s : Script n) : jump (s.outmap h) = s.target h := by
    funext v i
    simp only [jump, Script.mem_outmap]
    cases s.target h v i <;> cases v i <;> rfl
  have settles : Settles ((I.script h W k).target h) (#W ^ (L + 1)) v :=
    I.solvedIn hh large (by rw [size, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hh) [] _ (List.forall_mem_nil _) v
  rw [jump_eq]
  exact eq_empty_of_forall_notMem fun i out => Script.mem_outmap.1 out (congrFun settles i)

end UniqueSink
