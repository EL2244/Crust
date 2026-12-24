import QuantumIdealCipher.Programs.Registers
import QuantumIdealCipher.Programs.Slots
import QuantumIdealCipher.Chains.Cycles

/-! # Walking along a cycle

From one vertex, a program finds the next coordinate by looking up a round entry, or by drawing its answer if the
entry is missing. The simulator completes its chains in this way. Run backwards once all the entries are there, the same
walk erases the coordinates. -/

noncomputable section
namespace QuantumIdealCipher
open Program Complexity Function Network
variable {net : Network} {σ : Shape} {C W V E ι : Type} [AddCommGroup V]

/-- Names for the words of a trace: its mask (`none`) and its coordinates. -/
abbrev Network.Coord (net : Network) : Type := Option (Fin (net.r + net.d))

/-- The coordinate that the answer of round `i` determines. -/
def Network.farCoord (net : Network) (back : Bool) (i : Fin net.r) : net.Coord :=
  some ⟨net.far back i, by unfold far; split <;> omega⟩

/-- The trace with the given key and words. -/
def Trace.ofCoords (key : net.Key) (a : net.Coord → V) : Trace net V :=
  ⟨key, a none, fun c => if h : c < net.r + net.d then a (some ⟨c, h⟩) else 0⟩

open Classical in
/-- The mask and the coordinates in `done`, with zero in place of the others. -/
def Trace.coordsIn (t : Trace net V) (done : Set ℕ) (c : net.Coord) : V :=
  c.elim t.mask fun c => if c.val ∈ done then t.x c else 0

theorem Trace.map_ofCoords {V' : Type} [AddCommGroup V'] {f : V → V'} (zero : f 0 = 0) (key : net.Key)
    (a : net.Coord → V) : (ofCoords key a).map f = ofCoords key fun c => f (a c) :=
  Trace.ext rfl rfl (funext fun c => by simp [ofCoords, apply_dite f, zero])

theorem Trace.coordsIn_congr (t : Trace net V) {done done' : Set ℕ} (h : ∀ c < net.r + net.d, c ∈ done ↔ c ∈ done') :
    t.coordsIn done = t.coordsIn done' := by
  funext c
  cases c with
  | none => rfl
  | some c => by_cases mem : c.val ∈ done' <;> simp [coordsIn, h c c.isLt, mem]

theorem Cycle.ofCoords_coordsIn [Module F2 V] {F : Oracle net.roundShape V} (Z : Cycle F) :
    Trace.ofCoords Z.key (Z.coordsIn .univ) = Z.toTrace :=
  Trace.ext rfl rfl (funext fun c => by simpa [Trace.ofCoords, Trace.coordsIn] using fun h => (Z.x_eq c h).symm)

/-- A uniform word stays uniform when a sum of the other words is added to it. -/
theorem Program.Uniform.add_others [Fintype W] [DecidableEq W] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V}
    {x : W → V} {w : W} (h : Uniform O K x (.reg w)) (a : Form W) :
    Uniform O K (update x w (x w + combine (update x w 0) a)) (.reg w) := by
  obtain ⟨f, known, values, hidden⟩ := h
  have others {U : Submodule F2 V} (mem : ∀ w', w' ≠ w → x w' ∈ U) : combine (update x w 0) a ∈ U :=
    combine_mem _ (fun w' => by by_cases same : w' = w <;> simp [same, mem]) a
  have zero : f (combine (update x w 0) a) = 0 :=
    others (U := LinearMap.ker f) fun w' other => by simp [values, Form.reg_apply, other]
  have mem (w') : x w' ∈ Submodule.span F2 (Set.range x) := Submodule.subset_span ⟨w', rfl⟩
  refine ⟨f, known, fun w' => ?_, fun e he => hidden e (Oracle.held_mono (sup_le_sup_left ?_ K) he)⟩
  · rw [← values]
    by_cases same : w' = w <;> simp [same, zero]
  · refine Submodule.span_le.2 (Set.range_subset_iff.2 fun w' => ?_)
    by_cases same : w' = w
    · simpa [same] using Submodule.add_mem _ (mem w) (others fun w' _ => mem w')
    · simpa [same] using mem w'

namespace Slots
variable [DecidableEq W] [Fintype ι] [Coded ι] (S : Slots net.roundShape C W ι) (reg : net.Coord → W)

/-- Evaluates round `i`, forwards or backwards, on the trace in the registers `reg`. -/
def step (back : Bool) (i : Fin net.r) : Program σ C W net.Key :=
  let trace (key : net.Key) : Trace net (Form W) := .ofCoords key fun c => .reg (reg c)
  S.lookUpOrDraw (fun key => ((trace key).round i).point back) 0 (reg (net.farCoord back i)) ;;
  xorInto (fun _ : Unit => reg (net.farCoord back i)) fun key _ _ => (trace key).offset i back

/-- Given a key and two levels `lo ≤ hi`, evaluates the rounds between these levels, forwards or backwards. -/
def walk (back : Bool) : Program σ C W (net.Key × ℕ × ℕ) :=
  each (List.finRange net.r) fun k =>
    let i := if back then k.rev else k
    .when (fun e _ => e.2.1 ≤ i.val ∧ i.val < e.2.2) ((S.step reg back i).call Prod.fst)

theorem price_walk {M : Type} [AddCommMonoid M] (a b : M) (c : TestKind → ℕ → M) (back : Bool) :
    (S.walk (σ := σ) reg back).price a b c = net.r • (c .equality (Fintype.card ι) + b) := by
  rw [walk, price_each_eq (m := c .equality (Fintype.card ι) + b), List.length_finRange]
  simp [price, step, price_lookUpOrDraw, price_xorInto]

variable [Fintype W] [Module F2 V] {S reg} {O : Oracle σ V} {K : Submodule F2 V} {F : Oracle net.roundShape V}
  {Z : Cycle F} {state : (net.Coord → V) → C × (W → V)} {slot : ι → Option (net.Round V)} {done : Set ℕ} {back : Bool}
  {i : Fin net.r}

/-- One step, if the registers are to hold `final` afterwards. They hold a vertex of `Z`, whatever is in the register
that the step fills. -/
theorem step_runs_of_vertex (h : Varies state reg) (slots : ∀ a, S.entry (state a) = slot)
    (sound : ∀ i w, slot i = some w → w ∈ F.entries) {final : net.Coord → V}
    (vertex : ∀ v, (Trace.ofCoords Z.key (update final (net.farCoord back i) v)).AgreeAt Z.toTrace (near back i))
    (value : final (net.farCoord back i) = Z.x (net.far back i))
    (fresh : (∀ k, slot k ≠ some (Z.round i)) → Uniform O K (state final).2 (.reg (reg (net.farCoord back i)))) :
    (S.step reg back i).Runs O K Z.key (state (update final (net.farCoord back i) 0)) (state final) := by
  unfold step
  generalize net.farCoord back i = target at *
  let trace : Trace net (Form W) := .ofCoords Z.key fun c => .reg (reg c)
  have shows (a : net.Coord → V) : trace.map (combine (state a).2) = .ofCoords Z.key a := by
    simp [trace, Trace.map_ofCoords, h.inside]
  have point (v : V) :
      ((trace.round i).point back).map (combine (state (update final target v)).2) = (Z.round i).point back := by
    rw [Entry.map_point, Trace.map_round, shows, Trace.round_point_congr (vertex v)]
  have offset (v : V) : combine (state (update final target v)).2 (trace.offset i back) = Z.offset i back := by
    rw [Trace.map_offset, shows, Trace.offset_congr (vertex v)]
  refine .seq (m := state (update final target (final target + Z.offset i back))) ?_ ?_
  · -- Fetch the answer.
    refine S.lookUpOrDraw_runs F (by rw [← h.update, update_idem]) ?_ (point _) (point _) (by rw [slots, slots])
      (fun w ⟨k, hk⟩ => sound k w (slots _ ▸ hk)) fun missing => ?_
    · rw [h.inside, update_self, F.answer_point (Z.round_mem i), Trace.round_answer, value]
    · rw [F.entryAt_point (Z.round_mem i)] at missing
      have uniform := (fresh fun k hk => missing ⟨k, by rw [slots, hk]⟩).add_others (trace.offset i back)
      have rest := offset 0
      rw [h.update] at rest ⊢
      rwa [rest, h.inside] at uniform
  · -- Add the offset.
    simpa only [update_eq_self] using xorInto_runs (O := O) (K := K) (e := Z.key) (h.single final target)
      (forms := fun key _ _ => (Trace.ofCoords key fun c => Form.reg (reg c)).offset i back)
      (a := fun _ => final target + Z.offset i back) (b := fun _ => final target) _ (fun _ _ => offset _)
      fun _ => (add_add_cancel_right _ _).symm

/-- A step adds one coordinate of `Z` to those in `done`. -/
theorem step_runs (h : Varies state reg) (slots : ∀ a, S.entry (state a) = slot)
    (sound : ∀ i w, slot i = some w → w ∈ F.entries)
    (vertex : ∀ c, near back i ≤ c → c < near back i + net.d → c ∈ done) (new : net.far back i ∉ done)
    (fresh : (∀ k, slot k ≠ some (Z.round i)) →
      Uniform O K (state (Z.coordsIn (insert (net.far back i) done))).2 (.reg (reg (net.farCoord back i)))) :
    (S.step reg back i).Runs O K Z.key (state (Z.coordsIn done))
      (state (Z.coordsIn (insert (net.far back i) done))) := by
  have start : Z.coordsIn done = update (Z.coordsIn (insert (net.far back i) done)) (net.farCoord back i) 0 := by
    funext c
    obtain _ | c := c
    · rfl
    · simp only [farCoord, Trace.coordsIn, update_apply, Option.elim_some, Option.some.injEq, Fin.ext_iff]
      grind
  rw [start]
  refine step_runs_of_vertex h slots sound (fun v => ⟨rfl, fun _ => rfl, fun c low high => ?_⟩) ?_ fresh
  · have inside : c < net.r + net.d := by grind [near]
    have other : c ≠ net.far back i := fun same => new (same ▸ vertex c low high)
    simp [Trace.ofCoords, inside, farCoord, Trace.coordsIn, other, vertex c low high]
  · simp [farCoord, Trace.coordsIn]

/-- The walk starts from a vertex among the coordinates `done`, and finds the further coordinates of `Z` that make up
`done'`. Those that it has to draw must be uniform when it draws them. -/
theorem walk_runs (h : Varies state reg) (slots : ∀ a, S.entry (state a) = slot)
    (sound : ∀ i w, slot i = some w → w ∈ F.entries) {lo hi : ℕ} (bound : hi ≤ net.r) {done' : Set ℕ}
    (vertex : ∀ c, (if back then hi else lo) ≤ c → c < (if back then hi else lo) + net.d → c ∈ done)
    (new : ∀ c, net.far back lo ≤ c → c < net.far back hi → c ∉ done)
    (result : ∀ c, c ∈ done' ↔ c ∈ done ∨ net.far back lo ≤ c ∧ c < net.far back hi)
    (fresh : ∀ i : Fin net.r, lo ≤ i → i < hi → (∀ k, slot k ≠ some (Z.round i)) →
      ∀ part ⊆ done', net.far back i ∈ part →
        Uniform O K (state (Z.coordsIn part)).2 (.reg (reg (net.farCoord back i)))) :
    (S.walk reg back).Runs O K (Z.key, lo, hi) (state (Z.coordsIn done)) (state (Z.coordsIn done')) := by
  -- The coordinates that have been found after `k` iterations.
  let found (k : ℕ) : Set ℕ :=
    {c | c ∈ done ∨ (net.far back lo ≤ c ∧ c < net.far back hi) ∧ if back then net.r ≤ c + k else c < k + net.d}
  have mem_found (k c) : c ∈ found k ↔ _ := Set.mem_ofPred
  clear_value found
  have first : done = found 0 := Set.ext fun c => by grind [far]
  have last : done' = found net.r := Set.ext fun c => by grind [far]
  rw [first, last]
  refine Runs.upTo (fun k => state (Z.coordsIn (found k))) fun k => ?_
  dsimp only
  generalize round : (if back then k.rev else k) = i
  replace round : if back then i.val + k.val + 1 = net.r else i.val = k.val := by grind
  by_cases active : lo ≤ i.val ∧ i.val < hi
  · have next : found (k + 1) = insert (net.far back i) (found k) := Set.ext fun c => by grind [far]
    have within : found (k + 1) ⊆ done' := fun c hc => (result c).2 (((mem_found _ c).1 hc).imp_right And.left)
    refine .when_true (decide_eq_true active) ?_ (decide_eq_true active)
    rw [next] at within ⊢
    exact step_runs h slots sound (fun c => by grind [far, near]) (by grind [far])
      fun missing => fresh i active.1 active.2 missing _ within (Set.mem_insert _ _)
  · rw [show found (k + 1) = found k from Set.ext fun c => by grind [far]]
    exact .when_false (mt of_decide_eq_true active)

end Slots
end QuantumIdealCipher
