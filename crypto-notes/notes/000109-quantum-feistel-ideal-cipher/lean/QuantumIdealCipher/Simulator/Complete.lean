import QuantumIdealCipher.Programs.Walk
import QuantumIdealCipher.Chains.Fresh

/-! # Completing a chain

This takes the place of `SimComplete` (Procedure 12.11). From the first vertex of a window, the simulator walks to one
end of the network and asks the cipher for the other end. It then walks on from both sides until every coordinate is
known. The `d` rounds where the two walks meet are never evaluated: their entries are whatever closes the cycle.

The meeting place is chosen so that no short arc through the window can reach it. Then every entry that a walk misses
has a fresh coordinate on its far side (`FreshBeyond.drawsFresh`), so the walks may draw these coordinates. -/

noncomputable section
namespace QuantumIdealCipher
open Program Complexity Function Network Submodule
variable {net : Network} {C W V ι : Type} [DecidableEq W] [Fintype ι] [Coded ι]

/-- Asks the cipher for one end of the trace in the registers `reg`, given the other. -/
def cross (reg : net.Coord → W) (back : Bool) : Program net.cipherShape C W net.Key :=
  askAll [()] (fun key _ _ => some ((Trace.ofCoords key fun c => Form.reg (reg c)).cipher.point back))
    fun l => reg (some ⟨net.outer (!back) + l.2, Nat.add_lt_add_of_le_of_lt (outer_le _) l.2.isLt⟩)

/-- Completes the cycle with a given key, of which `reg` holds the vertex of a given level. -/
def Slots.complete (S : Slots net.roundShape C W ι) (reg : net.Coord → W) : Program net.cipherShape C W (net.Key × ℕ) :=
  .when (fun e _ => e.2 ≤ net.d + 1)
    ((S.walk reg true).call (fun e => (e.1, 0, e.2)) ;;
      (cross reg false).call Prod.fst ;;
      (S.walk reg false).call (fun e => (e.1, e.2, e.2 + net.d + 3)) ;;
      (S.walk reg true).call fun e => (e.1, e.2 + 2 * net.d + 3, net.r)) ;;
  .when (fun e _ => net.d + 1 < e.2)
    ((S.walk reg false).call (fun e => (e.1, e.2, net.r)) ;;
      (cross reg true).call Prod.fst ;;
      (S.walk reg true).call (fun e => (e.1, e.2 - 1, e.2)) ;;
      (S.walk reg false).call fun e => (e.1, 0, e.2 - 1 - net.d))

theorem Slots.price_complete {M : Type} [AddCommMonoid M] (a b : M) (c : TestKind → ℕ → M)
    (S : Slots net.roundShape C W ι) (reg : net.Coord → W) :
    (S.complete reg).price a b c = 2 • a + 6 • net.r • (c .equality (Fintype.card ι) + b) := by
  simp only [Slots.complete, price, Slots.price_walk, cross, price_askAll, List.length_singleton]
  generalize net.r • (c .equality (Fintype.card ι) + b) = walk
  abel

variable [Fintype W] [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K U : Submodule F2 V} {Z : Cycle F}
  {reg : net.Coord → W} {state : (net.Coord → V) → C × (W → V)} {done done' : Set ℕ} {back : Bool} {c : ℕ}
  {R : Set (net.Round V)} {S : Slots net.roundShape C W ι} {i : Fin net.r}

/-! ## Crossing the cipher -/

/-- The coordinate `c` is part of the cipher's answer to a query in the given direction. -/
abbrev Network.InAnswer (net : Network) (back : Bool) (c : ℕ) : Prop :=
  net.outer (!back) ≤ c ∧ c < net.outer (!back) + net.d

theorem Network.outer_cases (net : Network) (back : Bool) :
    net.outer back = 0 ∧ net.outer (!back) = net.r ∨ net.outer back = net.r ∧ net.outer (!back) = 0 := by
  cases back <;> simp [outer]

/-- `cross` adds the coordinates of the answer, after which both ends are there. -/
theorem cross_runs (h : Varies state reg) (start : ∀ c < net.r + net.d, c ∈ done ↔ c ∈ done' ∧ ¬ net.InAnswer back c)
    (ends : ∀ c < net.r + net.d, c < net.d ∨ net.r ≤ c → c ∈ done') :
    (cross reg back).Runs F.cipher K Z.key (state (Z.coordsIn done)) (state (Z.coordsIn done')) := by
  have := net.bounds
  have := net.outer_cases back
  have point (part : Set ℕ) (sub : ∀ c < net.r + net.d, c ∈ done → c ∈ part) :
      ((Trace.ofCoords Z.key fun c => Form.reg (reg c)).cipher.point back).map (combine (state (Z.coordsIn part)).2) =
        Z.cipher.point back := by
    rw [Entry.map_point, Trace.map_cipher, Trace.map_ofCoords (map_zero _), Trace.cipher_point_eq_iff]
    refine ⟨rfl, fun _ => by simp [Trace.ofCoords, h.inside, Trace.coordsIn], fun c _ _ => ?_⟩
    have inside : c < net.r + net.d := by omega
    have present : c ∈ part := sub c inside ((start c inside).2 ⟨ends c inside (by omega), by omega⟩)
    simp [Trace.ofCoords, h.inside, Trace.coordsIn, inside, present]
  refine .seq (m := state (Z.coordsIn done')) ⟨h.control _ _, ?_⟩ rfl
  dsimp only
  rw [point done fun _ _ => id, point done' fun c inside mem => ((start c inside).1 mem).1]
  refine ⟨rfl, fun w => ?_⟩
  obtain outside | ⟨_ | c, rfl⟩ := (em (∃ c, reg c = w)).symm
  · simp [not_exists.1 outside, h.outside w (not_exists.1 outside) (Z.coordsIn done') (Z.coordsIn done)]
  · simp [h.inside, h.injective.eq_iff, Trace.coordsIn]
  simp only [h.inside, h.injective.eq_iff, Option.some.injEq, Fin.ext_iff, F.cipher.answer_point Z.cipher_mem]
  by_cases answer : net.InAnswer back c
  · obtain ⟨l, hl⟩ : ∃ l : Fin net.d, net.outer (!back) + l = c :=
      ⟨⟨c - net.outer (!back), by omega⟩, Nat.add_sub_cancel' answer.1⟩
    rw [Finset.sum_eq_single l (fun l' _ other => ite_eq_right fun _ => other (Fin.ext (by omega))) (by simp), ite_eq_left hl]
    simp [Trace.coordsIn, start c c.2, ends c c.2 (by omega), answer, hl]
  · rw [Finset.sum_eq_zero fun (l : Fin net.d) _ => ite_eq_right (by omega), add_zero]
    have unchanged : c.val ∈ done ↔ c.val ∈ done' := (start c c.2).trans (and_iff_left answer)
    by_cases found : c.val ∈ done' <;> simp [Trace.coordsIn, unchanged, found]

/-- A fresh coordinate in the middle stays fresh when the cipher is asked for the far end. -/
theorem Cycle.Fresh.across (h : Z.Fresh U done c) (mask : Z.mask ∈ U) (middle : net.d ≤ c ∧ c < net.r) (back : Bool)
    (rest : ∀ c' < net.r + net.d, ¬ net.InAnswer back c' → c' ∈ done) : Z.Fresh U .univ c := by
  have := net.bounds
  have := net.outer_cases back
  obtain ⟨f, known, values, hidden⟩ := h
  have mem {c'} (hc : c' ∈ done) : Z.x c' ∈ U ⊔ span F2 (Z.x '' done) := mem_sup_right (subset_span ⟨c', hc, rfl⟩)
  have point : (Z.cipher.point back).In (U ⊔ span F2 (Z.x '' done)) :=
    cipher_point_in_iff.2 ⟨mem_sup_left mask, fun c' _ _ => mem (rest c' (by omega) (by omega))⟩
  have all : U ⊔ span F2 (Z.x '' .univ) ≤ F.cipher.learn (U ⊔ span F2 (Z.x '' done)) (Z.cipher.point back) := by
    refine sup_le (le_sup_left.trans Oracle.le_learn) (span_le.2 ?_)
    rintro _ ⟨c', -, rfl⟩
    by_cases answer : net.InAnswer back c'
    · exact x_mem_learn answer.1 answer.2
    obtain inside | beyond := Nat.lt_or_ge c' (net.r + net.d)
    · exact Oracle.le_learn (mem (rest c' inside answer))
    · simp [Z.x_eq c' beyond]
  -- The cipher's table gains only the entry of `Z`, in which `c` does not occur.
  refine ⟨f, known, values, fun e held => ?_⟩
  obtain rfl | old := Oracle.held_learn (O := F.cipher) net.bounds.1 point ▸ Oracle.held_mono all held
  · rw [F.cipher.entryAt_point Z.cipher_mem]
    exact (Marks.of_values (by omega) (fun _ => known mask) fun c' _ => values c').cipher_in middle.1 middle.2
  · exact hidden e old

/-! ## Drawing coordinates -/

omit [Fintype W] in
/-- A fresh coordinate is uniform, if all the other registers hold words of `U`. -/
theorem Cycle.Fresh.uniform (fresh : Z.Fresh U done c) (h : Varies state reg) (hK : K ≤ U) (mask : Z.mask ∈ U)
    (others : ∀ w, (state 0).2 w ∈ U) {part : Set ℕ} (sub : part ⊆ done) (mem : c ∈ part) (inside : c < net.r + net.d) :
    Uniform F.cipher K (state (Z.coordsIn part)).2 (.reg (reg (some ⟨c, inside⟩))) := by
  obtain ⟨f, known, values, hidden⟩ := fresh
  have word (w : W) : f ((state (Z.coordsIn part)).2 w) = Form.reg (reg (some ⟨c, inside⟩)) w ∧
      (state (Z.coordsIn part)).2 w ∈ U ⊔ span F2 (Z.x '' done) := by
    by_cases inGroup : ∃ c, reg c = w
    · obtain ⟨_ | c', rfl⟩ := inGroup <;> simp only [h.inside, Form.reg_apply, h.injective.eq_iff]
      · exact ⟨known mask, mem_sup_left mask⟩
      by_cases found : c'.val ∈ part
      · have : Z.x c' ∈ U ⊔ span F2 (Z.x '' done) := mem_sup_right (subset_span ⟨c'.val, sub found, rfl⟩)
        simpa [Trace.coordsIn, found, values, Fin.ext_iff] using this
      · simp [Trace.coordsIn, found, Fin.ext_iff, show c'.val ≠ c from fun same => found (same ▸ mem)]
    · rw [h.outside w (not_exists.1 inGroup) _ 0, Form.reg_apply, ite_eq_right (Ne.symm (not_exists.1 inGroup _))]
      exact ⟨known (others w), mem_sup_left (others w)⟩
  have le : K ⊔ span F2 (Set.range (state (Z.coordsIn part)).2) ≤ U ⊔ span F2 (Z.x '' done) :=
    sup_le (hK.trans le_sup_left) (span_le.2 (Set.range_subset_iff.2 fun w => (word w).2))
  exact ⟨f, fun v hv => known (hK hv), fun w => (word w).1, fun e held => hidden e (Oracle.held_mono le held)⟩

/-- When `complete` starts from level `i`, it evaluates round `j` to find the coordinate `c`: backwards, or forwards. -/
abbrev Network.Evaluates (net : Network) (i j c : ℕ) : Prop :=
  c = j ∧ (j < i ∧ i ≤ j + net.d + 1 ∨ i ≤ net.d + 1 ∧ i + 2 * net.d + 3 ≤ j) ∨
    c = j + net.d ∧ (i ≤ j ∧ (j < i + net.d + 3 ∨ net.d + 1 < i) ∨ j + net.d + 1 < i)

/-- Whenever `complete` misses an entry of `Z` in `R`, the coordinate that it draws is fresh, at a time when all is
known but the end that it asks of the cipher. -/
def Cycle.DrawsFresh (Z : Cycle F) (U : Submodule F2 V) (R : Set (net.Round V)) (i : ℕ) : Prop :=
  ∀ j : Fin net.r, Z.round j ∉ R → ∀ c, net.Evaluates i j c →
    Z.Fresh U {c | i ≤ net.d + 1 ∧ c < net.r ∨ net.d + 1 < i ∧ net.d ≤ c} c

/-- This holds if the entries lie on a short arc through the window. -/
theorem Cycle.FreshBeyond.drawsFresh {α : Arc net} {H : Set (net.Cipher V)} (h : Z.FreshBeyond α K R H)
    (window : ∀ j : Fin net.r, net.InWindow i j → Z.round j ∈ R) : Z.DrawsFresh (K ⊔ spanOf R ⊔ spanOf H) R i := by
  have := net.bounds
  have := h.short
  obtain ⟨e, he⟩ : ∃ e : Fin net.r, e = i + net.d + 1 ∨ e + net.r = i + net.d + 1 := by
    obtain lt | le := Nat.lt_or_ge (i + net.d + 1) net.r
    exacts [⟨⟨_, lt⟩, .inl rfl⟩, ⟨⟨i + net.d + 1 - net.r, by omega⟩, .inr (Nat.sub_add_cancel le)⟩]
  have first : α.HasRound i := (h.rounds i).1 (window i (by omega))
  have last : α.HasRound e := (h.rounds e).1 (window e (by omega))
  have leaves : α.LeavesEnd {c | i ≤ net.d + 1 ∧ c < net.r ∨ net.d + 1 < i ∧ net.d ≤ c} := by
    obtain wraps | ⟨_, room⟩ | ⟨_, room⟩ :
        α.Wraps ∨ i ≤ net.d + 1 ∧ α.last + net.d < net.r ∨ net.d + 1 < i ∧ net.d < α.first := by omega
    · exact .inl wraps
    · exact .inr (.inl ⟨room, fun c (_ : _ ∨ _) => by omega⟩)
    · exact .inr (.inr ⟨room, fun c (_ : _ ∨ _) => by omega⟩)
  intro j missing c evaluates
  have off : ¬ α.HasRound j := mt (h.rounds j).2 missing
  exact h.fresh c (by omega) (by omega) _ leaves

/-! ## The whole cycle -/

/-- Whatever the registers `reg` hold, the slots show the true entries `R`, and all other words lie in `U`. -/
structure Slots.Surroundings (S : Slots net.roundShape C W ι) (reg : net.Coord → W)
    (state : (net.Coord → V) → C × (W → V)) (Z : Cycle F) (K U : Submodule F2 V) (R : Set (net.Round V)) : Prop where
  varies : Varies state reg
  slots : ∀ a, S.entry (state a) = S.entry (state 0)
  entries : S.entries (state 0) = R
  sound : R ⊆ F.entries
  known : K ≤ U
  mask : Z.mask ∈ U
  others : ∀ w, (state 0).2 w ∈ U

/-- Proves a claim about which coordinates have been found. -/
local macro "positions" : tactic => `(tactic| (
  simp only [far, InAnswer, Network.outer, Set.subset_def, Set.mem_ofPred_eq, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  and_intros <;> omega))

namespace Slots.Surroundings

/-- One walk, from the coordinates `done` to the coordinates `done'`. -/
theorem walk (h : S.Surroundings reg state Z K U R) {lo hi : ℕ} {all : Set ℕ}
    (fresh : ∀ j : Fin net.r, lo ≤ j → j < hi → Z.round j ∉ R → Z.Fresh U all (net.far back j)) (sub : done' ⊆ all)
    (positions : hi ≤ net.r ∧
      (∀ c, (if back then hi else lo) ≤ c → c < (if back then hi else lo) + net.d → c ∈ done) ∧
      (∀ c, net.far back lo ≤ c → c < net.far back hi → c ∉ done) ∧
      ∀ c, c ∈ done' ↔ c ∈ done ∨ net.far back lo ≤ c ∧ c < net.far back hi) :
    (S.walk reg back).Runs F.cipher K (Z.key, lo, hi) (state (Z.coordsIn done)) (state (Z.coordsIn done')) := by
  obtain ⟨bound, vertex, new, result⟩ := positions
  refine walk_runs h.varies h.slots (fun k _ hk => h.sound (h.entries.subset ⟨k, hk⟩)) bound vertex new result ?_
  intro j low high absent part within mem
  have missing : Z.round j ∉ R := fun present => (h.entries.superset present).elim absent
  exact (fresh j low high missing).uniform h.varies h.known h.mask h.others (within.trans sub) mem _

/-- **`complete` finds the whole cycle**, from the vertex of level `i`. -/
theorem complete_runs (h : S.Surroundings reg state Z K U R) (fresh : Z.DrawsFresh U R i) :
    (S.complete reg).Runs F.cipher K (Z.key, i) (state (Z.coordsIn {c | i ≤ c ∧ c < i + net.d}))
      (state (Z.coordsIn .univ)) := by
  have := net.bounds
  rw [Z.coordsIn_congr (done := .univ) (done' := {c | c < net.r + net.d}) (by simp)]
  obtain low | high := le_or_gt i.val (net.d + 1)
  · have middle {j} (missing : Z.round j ∉ R) (c) (hc : net.Evaluates i j c ∧ net.d ≤ c ∧ c < net.r) :=
      (fresh j missing c hc.1).across h.mask hc.2 false (by positions)
    refine .seq (.when_true (decide_eq_true low) ?_ (decide_eq_true low)) (.when_false (by simpa using low))
    -- Back to the plaintext,
    refine Runs.seq (h.walk (back := true) (lo := 0) (hi := i) (done' := {c | c < i + net.d})
      (fun j _ _ missing => fresh j missing j (by omega)) (by positions) (by positions)) ?_
    -- across to the ciphertext,
    refine Runs.seq (cross_runs (done' := {c | c < i + net.d ∨ net.r ≤ c ∧ c < net.r + net.d}) h.varies
      (by positions) (by positions)) ?_
    -- forwards from the window, as far as a short arc could reach,
    refine Runs.seq (h.walk (back := false) (lo := i) (hi := i + net.d + 3)
      (done' := {c | c < i + 2 * net.d + 3 ∨ net.r ≤ c ∧ c < net.r + net.d})
      (fun j _ _ missing => middle missing (j + net.d) (by omega)) (Set.subset_univ _) (by positions)) ?_
    -- and back from the ciphertext to meet it.
    exact h.walk (back := true) (lo := i + 2 * net.d + 3) (hi := net.r)
      (fun j _ _ missing => middle missing j (by omega)) (Set.subset_univ _) (by positions)
  · have middle {j} (missing : Z.round j ∉ R) (c) (hc : net.Evaluates i j c ∧ net.d ≤ c ∧ c < net.r) :=
      (fresh j missing c hc.1).across h.mask hc.2 true (by positions)
    refine .seq (.when_false (by simpa using high)) (.when_true (decide_eq_true high) ?_ (decide_eq_true high))
    -- On to the ciphertext,
    refine Runs.seq (h.walk (back := false) (lo := i) (hi := net.r) (done' := {c | i ≤ c ∧ c < net.r + net.d})
      (fun j _ _ missing => fresh j missing (j + net.d) (by omega)) (by positions) (by positions)) ?_
    -- across to the plaintext,
    refine Runs.seq (cross_runs (done' := {c | c < net.d ∨ i ≤ c ∧ c < net.r + net.d}) h.varies
      (by positions) (by positions)) ?_
    -- back from the window, as far as a short arc could reach,
    refine Runs.seq (h.walk (back := true) (lo := i - 1) (hi := i)
      (done' := {c | c < net.d ∨ i - 1 ≤ c ∧ c < net.r + net.d})
      (fun j _ _ missing => middle missing j (by omega)) (Set.subset_univ _) (by positions)) ?_
    -- and forwards from the plaintext to meet it.
    exact h.walk (back := false) (lo := 0) (hi := i - 1 - net.d)
      (fun j _ _ missing => middle missing (j + net.d) (by omega)) (Set.subset_univ _) (by positions)

end Slots.Surroundings
end QuantumIdealCipher
