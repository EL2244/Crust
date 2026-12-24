import UniqueSink.Definitions

/-!
# Writes, tests and refusals

Construction 3.2 computes the target of a vertex by writing blocks and testing them. A `Script` is such a procedure with
its loops unrolled: a binary tree with a block at each node. This file defines the run of a script and proves the two facts
about witness sets on which everything rests:

* a witness set survives to the end of the run (`survives_run`, Lemma 4.1);
* conversely, witness sets that would survive anyway make no difference to the run (`run_append_of_survives`, the heart of
  Lemma 5.4).

There are two small changes of bookkeeping. A heavy block becomes a witness set at once, even if its phase is then passed.
This causes no extra refusal, since only the decoy of its phase ever writes on it again. And a witness set remembers its own
bits, so the run never reads the vector that it writes on, which makes most of Lemma 5.2 true by definition.
-/

namespace UniqueSink
open Finset

variable {n h : ℕ} {u v z : Vertex n} {i : Fin n}

/-! ## Blocks -/

/-- A set of coordinates, with a bit for each. The bits outside `coords` play no part. -/
structure Block (n : ℕ) where
  coords : Finset (Fin n)
  bits : Vertex n

namespace Block

/-- The coordinates of the block at which `v` disagrees with it. -/
def witnesses (B : Block n) (v : Vertex n) : Finset (Fin n) := {i ∈ B.coords | B.bits i ≠ v i}

/-- A block is heavy for `v` if it has at least `h` witnesses, and light otherwise. -/
def Heavy (B : Block n) (h : ℕ) (v : Vertex n) : Prop := h ≤ #(B.witnesses v)

instance (B : Block n) : Decidable (B.Heavy h v) := Nat.decLe _ _

/-- The vector `z` with the block written on it. -/
def write (B : Block n) (z : Vertex n) : Vertex n := B.coords.piecewise B.bits z

/-- The part of `S` that writing `B` leaves unchanged. -/
def leaves (B S : Block n) : Block n := ⟨{i ∈ S.coords | i ∈ B.coords → B.bits i = S.bits i}, S.bits⟩

/-- The block stands written in `z`. -/
def IsIn (S : Block n) (z : Vertex n) : Prop := Set.EqOn z S.bits S.coords

variable {B S : Block n}

@[simp] theorem mem_witnesses : i ∈ B.witnesses v ↔ i ∈ B.coords ∧ B.bits i ≠ v i := mem_filter

theorem isIn_write (B : Block n) (z : Vertex n) : B.IsIn (B.write z) := fun _ => piecewise_eq_of_mem _ _ _

theorem IsIn.leaves (hS : S.IsIn z) (B : Block n) : (B.leaves S).IsIn z := fun _ hi => hS (mem_filter.1 hi).1

theorem IsIn.leaves_write (hS : S.IsIn z) (B : Block n) : (B.leaves S).IsIn (B.write z) := by
  intro i hi
  obtain ⟨inS, same⟩ := mem_filter.1 hi
  by_cases inB : i ∈ B.coords
  · exact (B.isIn_write z inB).trans (same inB)
  · exact (piecewise_eq_of_notMem _ _ _ inB).trans (hS inS)

theorem IsIn.not_heavy (hS : S.IsIn z) (pos : 0 < h) : ¬S.Heavy h z := fun heavy => by
  obtain ⟨i, hi⟩ := card_pos.1 (pos.trans_le heavy)
  exact (mem_witnesses.1 hi).2 (hS (mem_witnesses.1 hi).1).symm

theorem leaves_of_disjoint (disjoint : ∀ i ∈ S.coords, i ∉ B.coords) : B.leaves S = S := by
  rw [leaves, filter_true_of_mem fun i inS inB => absurd inB (disjoint i inS)]

end Block

/-! ## Traces -/

/-- The record of a run: its completed writes in order, each with `true` if the block was then found heavy. -/
abbrev Trace (n : ℕ) := List (Block n × Bool)

/-- The outcomes of the tests. A refusal shows as an early end. In the lexicographic order of lists, a refusal comes before
a light block and a light block before a heavy one. This is the reverse of the paper's order: here the sink comes first. -/
def history (τ : Trace n) : List Bool := τ.map Prod.snd

/-- What the writes make of the vector `z`. -/
def result (τ : Trace n) (z : Vertex n) : Vertex n := τ.foldl (fun z e => e.1.write z) z

/-- Some completed write includes the coordinate `i`. -/
def Writes (τ : Trace n) (i : Fin n) : Prop := ∃ e ∈ τ, i ∈ e.1.coords

/-- **Definition 5.1.** The coordinates of `W` at which every completed write disagrees with `v`. -/
def persistent (v : Vertex n) (τ : Trace n) (W : Finset (Fin n)) : Finset (Fin n) :=
  {i ∈ W | ∀ e ∈ τ, i ∈ e.1.coords → e.1.bits i ≠ v i}

/-- At least `h` witnesses of the block outlast the writes `τ`. -/
def Block.Survives (S : Block n) (h : ℕ) (v : Vertex n) (τ : Trace n) : Prop := h ≤ #(persistent v τ (S.witnesses v))

variable {τ τ' : Trace n} {B S : Block n} {W : Finset (Fin n)}

@[simp] theorem history_nil : history ([] : Trace n) = [] := rfl

@[simp] theorem history_cons (e : Block n × Bool) : history (e :: τ) = e.2 :: history τ := rfl

theorem history_append : history (τ ++ τ') = history τ ++ history τ' := List.map_append

@[simp] theorem not_writes_nil : ¬Writes [] i := by simp [Writes]

@[simp] theorem writes_cons {e : Block n × Bool} : Writes (e :: τ) i ↔ i ∈ e.1.coords ∨ Writes τ i := by
  simp only [Writes, List.mem_cons, exists_eq_or_imp]

@[simp] theorem writes_append : Writes (τ ++ τ') i ↔ Writes τ i ∨ Writes τ' i := by
  simp only [Writes, List.mem_append, or_and_right, exists_or]

theorem mem_persistent : i ∈ persistent v τ W ↔ i ∈ W ∧ ∀ e ∈ τ, i ∈ e.1.coords → e.1.bits i ≠ v i := mem_filter

theorem result_nil : result [] z = z := rfl

theorem result_cons (e : Block n × Bool) : result (e :: τ) z = result τ (e.1.write z) := rfl

theorem result_append : result (τ ++ τ') z = result τ' (result τ z) := List.foldl_append

theorem result_of_not_writes (untouched : ¬Writes τ i) : result τ z i = z i := by
  induction τ generalizing z with
  | nil => rfl
  | cons e τ ih =>
    rw [writes_cons, not_or] at untouched
    exact (ih untouched.2).trans (piecewise_eq_of_notMem _ _ _ untouched.1)

/-- The starting vector leaves no trace where it is overwritten. -/
theorem result_congr {z' : Vertex n} (same : ¬Writes τ i → z i = z' i) : result τ z i = result τ z' i := by
  induction τ generalizing z z' with
  | nil => exact same not_writes_nil
  | cons e τ ih => exact ih fun later => by by_cases now : i ∈ e.1.coords <;> simp_all [Block.write]

/-- A persistent coordinate ends up disagreeing with `v`, if it is written or disagrees from the start. -/
theorem result_ne_of_persistent (hi : i ∈ persistent v τ W) (start : ¬Writes τ i → z i ≠ v i) : result τ z i ≠ v i := by
  replace hi := (mem_persistent.1 hi).2
  induction τ generalizing z with
  | nil => exact start not_writes_nil
  | cons e τ ih =>
    rw [List.forall_mem_cons] at hi
    refine ih (fun later => ?_) hi.2
    by_cases now : i ∈ e.1.coords
    · simpa [Block.write, now] using hi.1 now
    · simpa [Block.write, now] using start (by simp [now, later])

namespace Block

theorem Survives.heavy (hS : S.Survives h v τ) : S.Heavy h v := le_trans hS (card_filter_le _ _)

theorem survives_nil : S.Survives h v [] ↔ S.Heavy h v := by simp [Survives, persistent, Heavy]

theorem survives_cons {o : Bool} : S.Survives h v ((B, o) :: τ) ↔ (B.leaves S).Survives h v τ := by
  have : persistent v ((B, o) :: τ) (S.witnesses v) = persistent v τ ((B.leaves S).witnesses v) := by
    ext i
    simp only [mem_persistent, mem_witnesses, leaves, mem_filter, List.forall_mem_cons]
    generalize (∀ e ∈ τ, i ∈ e.1.coords → e.1.bits i ≠ v i) = later
    cases B.bits i <;> cases S.bits i <;> cases v i <;> simp [and_assoc]
  rw [Survives, this, Survives]

/-- Writes elsewhere do no harm. -/
theorem Survives.append (hS : S.Survives h v τ') (elsewhere : ∀ i ∈ S.coords, ¬Writes τ i) : S.Survives h v (τ ++ τ') := by
  refine le_trans hS (card_le_card fun i hi => ?_)
  rw [mem_persistent] at hi ⊢
  exact ⟨hi.1, List.forall_mem_append.2 ⟨fun e he hie => absurd ⟨e, he, hie⟩ (elsewhere i (mem_witnesses.1 hi.1).1), hi.2⟩⟩

theorem Heavy.survives (hS : S.Heavy h v) (elsewhere : ∀ i ∈ S.coords, ¬Writes τ i) : S.Survives h v τ := by
  simpa using (survives_nil.2 hS).append elsewhere

end Block

/-! ## Scripts and their runs -/

/-- A script halts, or it writes a block, tests it, and goes on with `next true` if it was heavy and `next false` if not. -/
inductive Script (n : ℕ)
  | halt
  | block (B : Block n) (next : Bool → Script n)

/-- Step W2: a write is allowed if what it leaves of each witness set is heavy. -/
def Allowed (h : ℕ) (v : Vertex n) (sets : List (Block n)) (B : Block n) : Prop := ∀ S ∈ sets, (B.leaves S).Heavy h v

instance {sets : List (Block n)} : Decidable (Allowed h v sets B) := List.decidableBAll _ _

/-- Step W3: the witness sets lose the coordinates that the write changes. If the block is heavy, it joins them. -/
def afterWrite (sets : List (Block n)) (B : Block n) (heavy : Bool) : List (Block n) :=
  (if heavy then [B] else []) ++ sets.map B.leaves

/-- The run of a script on the vertex `v`, starting from a list of witness sets. It ends at the first refused write. -/
def run (h : ℕ) (v : Vertex n) : Script n → List (Block n) → Trace n
  | .halt, _ => []
  | .block B next, sets =>
    if Allowed h v sets B then
      let heavy := decide (B.Heavy h v)
      (B, heavy) :: run h v (next heavy) (afterWrite sets B heavy)
    else []

/-- The script writes only inside `W`. -/
def Script.Within (W : Finset (Fin n)) : Script n → Prop
  | halt => True
  | block B next => B.coords ⊆ W ∧ ∀ o, (next o).Within W

/-- The script never writes again on a block that it has found light. -/
def Script.KeepsLightBlocks : Script n → Prop
  | halt => True
  | block B next => (next false).Within B.coordsᶜ ∧ ∀ o, (next o).KeepsLightBlocks

/-- The largest number of writes in a run. -/
def Script.depth : Script n → ℕ
  | halt => 0
  | block _ next => max (next false).depth (next true).depth + 1

variable {s : Script n} {next : Bool → Script n} {sets extra : List (Block n)}

theorem allowed_nil : Allowed h v [] B := List.forall_mem_nil _

theorem run_of_allowed (allowed : Allowed h v sets B) {o : Bool} (test : decide (B.Heavy h v) = o) :
    run h v (.block B next) sets = (B, o) :: run h v (next o) (afterWrite sets B o) := test ▸ ite_eq_left allowed

theorem run_of_refused (refused : ¬Allowed h v sets B) : run h v (.block B next) sets = [] := ite_eq_right refused

theorem leaves_mem_afterWrite (hS : S ∈ sets) (B : Block n) (o : Bool) : B.leaves S ∈ afterWrite sets B o :=
  List.mem_append_right _ (List.mem_map_of_mem hS)

/-- The witness sets always stand written in the current vector. -/
theorem isIn_afterWrite (written : ∀ S ∈ sets, S.IsIn z) (B : Block n) (o : Bool) :
    ∀ S ∈ afterWrite sets B o, S.IsIn (B.write z) :=
  List.forall_mem_append.2
    ⟨by cases o <;> simp [Block.isIn_write], List.forall_mem_map.2 fun S hS => (written S hS).leaves_write B⟩

theorem Script.Within.mono {U : Finset (Fin n)} (within : s.Within W) (sub : W ⊆ U) : s.Within U := by
  induction s with
  | halt => trivial
  | block B next ih => exact ⟨within.1.trans sub, fun o => ih o (within.2 o)⟩

theorem Script.Within.not_writes (within : s.Within W) (outside : i ∉ W) : ¬Writes (run h v s sets) i := by
  induction s generalizing sets with
  | halt => exact not_writes_nil
  | block B next ih =>
    by_cases allowed : Allowed h v sets B
    · rw [run_of_allowed allowed rfl, writes_cons, not_or]
      exact ⟨fun inB => outside (within.1 inB), ih _ (within.2 _)⟩
    · simp [run_of_refused allowed]

theorem length_history_le (s : Script n) (sets : List (Block n)) : (history (run h v s sets)).length ≤ s.depth := by
  induction s generalizing sets with
  | halt => exact le_rfl
  | block B next ih =>
    by_cases allowed : Allowed h v sets B
    · rw [run_of_allowed allowed rfl]
      refine Nat.succ_le_succ ((ih _ _).trans ?_)
      cases decide (B.Heavy h v) <;> simp
    · simp [run_of_refused allowed]

/-- The run depends on the vertex only through its history. -/
theorem run_eq_of_history_eq (same : history (run h u s sets) = history (run h v s sets)) :
    run h u s sets = run h v s sets := by
  induction s generalizing sets with
  | halt => rfl
  | block B next ih =>
    by_cases hu : Allowed h u sets B <;> by_cases hv : Allowed h v sets B
    · rw [run_of_allowed hu rfl, run_of_allowed hv rfl] at same ⊢
      obtain ⟨test, rest⟩ := List.cons.inj same
      dsimp only at test
      rw [test] at rest ⊢
      rw [ih _ rest]
    all_goals simp_all [run]

/-- **Lemma 4.1.** Witnesses last: whatever the script does, the refusals keep `h` witnesses in each witness set. -/
theorem survives_run (s : Script n) (hS : S ∈ sets) (heavy : S.Heavy h v) : S.Survives h v (run h v s sets) := by
  induction s generalizing S sets with
  | halt => exact Block.survives_nil.2 heavy
  | block B next ih =>
    by_cases allowed : Allowed h v sets B
    · rw [run_of_allowed allowed rfl, Block.survives_cons]
      exact ih _ (leaves_mem_afterWrite hS B _) (allowed S hS)
    · rwa [run_of_refused allowed, Block.survives_nil]

/-- Extra witness sets that survive by luck never cause a refusal, so the run does not notice them. -/
theorem run_append_of_survives (lucky : ∀ S ∈ extra, S.Survives h v (run h v s sets)) :
    run h v s (sets ++ extra) = run h v s sets := by
  induction s generalizing sets extra with
  | halt => rfl
  | block B next ih =>
    by_cases allowed : Allowed h v sets B
    · simp only [run_of_allowed allowed rfl, Block.survives_cons] at lucky ⊢
      have still : Allowed h v (sets ++ extra) B := List.forall_mem_append.2 ⟨allowed, fun S hS => (lucky S hS).heavy⟩
      rw [run_of_allowed still rfl, ← ih _ (extra := extra.map B.leaves) (List.forall_mem_map.2 lucky)]
      simp [afterWrite]
    · rw [run_of_refused allowed, run_of_refused fun still => allowed (List.forall_mem_append.1 still).1]

end UniqueSink
