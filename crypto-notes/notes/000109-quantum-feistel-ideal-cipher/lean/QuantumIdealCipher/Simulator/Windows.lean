import QuantumIdealCipher.Programs.Cells
import QuantumIdealCipher.Programs.Walk
import QuantumIdealCipher.Chains.Subspaces

/-! # Finding a long chain by equality tests

The simulator knows some round entries, and for each pair of them in the first two or the last two rounds it knows the
cipher entry of their cycle. These are the outer pairs of Definition 12.9. It tries every way of forming a window from
its entries, where the paper's `SimDetect`, a variant of `Detect` (Procedure 12.5), follows edges. A window has at most
four entries, so with `s` slots this takes `O(s⁴)` tests.

To treat both constructions and every position of the window alike, a guess also says how the coordinates are computed
from the words of these entries. There are only constantly many ways to do that. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
variable {net : Network} {V V' ι : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']

/-! ## Outer pairs -/

/-- The cipher point of two entries, if they belong to the first two or the last two rounds under one key. -/
def outerPoint (first second : Option (net.Round V)) : Option (Point net.cipherShape V) :=
  first.bind fun w => second.bind fun w' =>
    if w'.tag.1.val = w.tag.1 + 1 ∧ w'.tag.2 = w.tag.2 ∧ (w.tag.1.val = 0 ∨ w.tag.1 + 2 = net.r) then
      some ((Trace.ofPair w w').cipher.point (w.tag.1.val ≠ 0))
    else none

theorem map_outerPoint (f : V →ₗ[F2] V') (first second : Option (net.Round V)) :
    (outerPoint first second).map (Point.map f) =
      outerPoint (first.map (Entry.map f)) (second.map (Entry.map f)) := by
  rcases first with _ | w
  · rfl
  rcases second with _ | w'
  · rfl
  simp only [outerPoint, Option.bind_some, Option.map_some, apply_ite (Option.map _), Option.map_none,
    Entry.map_point, Trace.map_cipher, Trace.map_ofPair]
  rfl

/-- On a trace, it is the point at the nearer end. -/
theorem outerPoint_round (t : Trace net V) {i j : Fin net.r} (next : j.val = i + 1)
    (outer : i.val = 0 ∨ i + 2 = net.r) :
    outerPoint (some (t.round i)) (some (t.round j)) = some (t.cipher.point (i.val ≠ 0)) := by
  refine (ite_eq_left ⟨next, rfl, outer⟩).trans (congrArg some (Trace.cipher_point_eq_iff.2 ?_))
  show (Trace.ofPair (t.round i) (t.round j)).AgreeAt t (net.outer (i.val ≠ 0))
  have middle := t.agreeAt_ofPair next
  have before := (Trace.agreeAt_succ_iff (Trace.round_ofPair_left (w := t.round i) (i := i) rfl)).1 (next ▸ middle)
  have after := (Trace.agreeAt_succ_iff (Trace.round_ofPair_right (w := t.round i) next rfl)).2 middle
  by_cases first : i.val = 0
  · simpa [Network.outer, first] using before
  · rwa [Network.outer, ite_eq_left (decide_eq_true first), ← show j.val + 1 = net.r by omega]

/-- For true entries it is computed from their words. -/
theorem outerPoint_in {F : Oracle net.roundShape V} {U : Submodule F2 V} {w w' : net.Round V} (hw : w ∈ F.entries)
    (hw' : w' ∈ F.entries) (known : w.In U) (known' : w'.In U) {z : Point net.cipherShape V}
    (point : outerPoint (some w) (some w') = some z) : z.In U := by
  obtain ⟨⟨next, key, outer⟩, -⟩ := Option.ite_none_right_eq_some.1 point
  obtain ⟨Z, first, second⟩ := Cycle.exists_of_pair hw hw' next (Prod.ext rfl key)
  generalize w.tag.1 = i, w'.tag.1 = j at next outer first second
  subst first second
  obtain rfl := Option.some.inj ((outerPoint_round Z.toTrace next outer).symm.trans point)
  have middle := Cycle.vertexIn_of_rounds next known known'
  rw [Cycle.cipher_point_in_iff]
  by_cases zero : i.val = 0
  · simpa [Network.outer, zero] using (Cycle.vertexIn_succ_iff known).1 (next ▸ middle)
  · simpa only [Network.outer, decide_eq_true_eq, ite_eq_left zero, show j.val + 1 = net.r by omega] using
      (Cycle.vertexIn_succ_iff known').2 middle

/-! ## Candidates -/

/-- Round number `k` of the window that begins with round `start`. -/
def windowRound (start : Fin net.r) (k : Fin (net.d + 2)) : Fin net.r := Fin.ofNat _ (start + k)

theorem windowRound_val (start : Fin net.r) (k : Fin (net.d + 2)) :
    (windowRound start k).val = start + k ∨ windowRound start k + net.r = start + k := by
  have := net.bounds
  rw [windowRound, Fin.val_ofNat]
  by_cases h : start.val + k < net.r
  · exact .inl (Nat.mod_eq_of_lt h)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem inWindow_iff {start j : Fin net.r} : net.InWindow start j ↔ ∃ k, windowRound start k = j := by
  have := net.bounds
  constructor
  · intro inside
    obtain ⟨k, hk⟩ : ∃ k : Fin (net.d + 2), j.val = start + k ∨ j + net.r = start + k := by
      obtain straight | wrapped := inside
      · exact ⟨⟨j - start, by omega⟩, by dsimp only; omega⟩
      · exact ⟨⟨j + net.r - start, by omega⟩, by dsimp only; omega⟩
    have := windowRound_val start k
    exact ⟨k, Fin.ext (by omega)⟩
  · rintro ⟨k, rfl⟩
    have := windowRound_val start k
    omega

/-- A property of levels that passes across the rounds of a window, and across the cipher if the window wraps around,
spreads from the first vertex of the window to the others. -/
theorem along_window {P : ℕ → Prop} {start : Fin net.r}
    (step : ∀ j : Fin net.r, net.InWindow start j → (P (j + 1) ↔ P j))
    (cipher : net.r < start + net.d + 2 → P net.r → P 0) (first : P start) {j : Fin net.r}
    (inside : net.InWindow start j) : P j := by
  have straight (l : ℕ) (low : start ≤ l) (high : l ≤ start + net.d + 2) (hl : l ≤ net.r) : P l :=
    (along_rounds hl (fun j _ _ => step j (by omega)) low le_rfl).2 first
  obtain ⟨low, high⟩ | wrapped := inside
  · exact straight j low high.le j.2.le
  · have plaintext : P 0 := cipher (by omega) (straight net.r start.2.le (by omega) le_rfl)
    exact (along_rounds j.2.le (fun j _ _ => step j (by omega)) (Nat.zero_le _) le_rfl).2 plaintext

/-- The words of a window, with those of the cipher entry if it wraps around, give all its vertices. -/
theorem Cycle.vertexIn_of_window {F : Oracle net.roundShape V} {Z : Cycle F} {U : Submodule F2 V} {start j : Fin net.r}
    (rounds : ∀ j : Fin net.r, net.InWindow start j → (Z.round j).In U)
    (cipher : net.r < start + net.d + 2 → Z.cipher.In U) (inside : net.InWindow start j) : Z.VertexIn U j := by
  have step (j : Fin net.r) (hj : net.InWindow start j) := vertexIn_succ_iff (rounds j hj)
  refine along_window step (fun wraps _ => (cipher_in_iff.1 (cipher wraps)).1) ?_ inside
  refine (step start (by omega)).1 ?_
  by_cases last : start.val + 1 = net.r
  · exact last.symm ▸ (cipher_in_iff.1 (cipher (by omega))).2
  · exact vertexIn_of_rounds (j := ⟨start + 1, by omega⟩) rfl (rounds start (by omega))
      (rounds _ (show net.InWindow start (start + 1) by omega))

/-- A window that wraps around has the first two rounds or the last two. -/
theorem exists_outer_pair {start : Fin net.r} (wraps : net.r < start + net.d + 2) :
    ∃ i j : Fin net.r, j.val = i + 1 ∧ (i.val = 0 ∨ i + 2 = net.r) ∧ net.InWindow start i ∧ net.InWindow start j := by
  have := net.bounds
  by_cases net.r ≤ start + net.d
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨net.r - 2, by omega⟩, ⟨net.r - 1, by omega⟩, by dsimp only; omega⟩

/-- The words of the round entries in a window, and of one cipher entry. -/
abbrev Network.WindowWord (net : Network) : Type := Fin (net.d + 2) × net.roundShape.Part ⊕ net.cipherShape.Part

/-- A guess at a window: its first round, its slots, the two of them that lead to the cipher entry, and how to express
its coordinates by the words of these entries. Only the number of choices for the slots grows with the table. -/
abbrev Candidate (net : Network) (ι : Type) : Type :=
  Fin net.r × (Fin (net.d + 2) → ι) × (Fin (net.d + 2) × Fin (net.d + 2)) × (net.Coord → Form net.WindowWord)

set_option synthInstance.maxSize 512 in
instance [Fintype ι] : Fintype (Candidate net ι) := inferInstance

namespace Candidate
variable (guess : Candidate net ι) (slot : ι → Option (net.Round V)) (cipher : ι × ι → Option (net.Cipher V))

/-- The outer pair of the guess. -/
def pair : ι × ι := (guess.2.1 guess.2.2.1.1, guess.2.1 guess.2.2.1.2)

/-- Its key is that of its first entry. -/
def key (tag : ι → Option net.roundShape.Tag) : net.Key := (tag (guess.2.1 0)).elim default Prod.snd

/-- The words of its entries. -/
def word : net.WindowWord → V := Sum.elim (fun k => wordOf (slot (guess.2.1 k.1)) k.2) (wordOf (cipher guess.pair))

/-- The coordinates that it computes from these words. -/
def trace : Trace net V :=
  .ofCoords (guess.key fun i => (slot i).map Entry.tag) fun c => combine (guess.word slot cipher) (guess.2.2.2 c)

/-- The guess is right: its trace has the entries of its slots, and the cipher entry too if the window wraps around. -/
def Right : Prop :=
  (∀ k, slot (guess.2.1 k) = some ((guess.trace slot cipher).round (windowRound guess.1 k))) ∧
    (net.r < guess.1 + net.d + 2 → cipher guess.pair = some (guess.trace slot cipher).cipher)

theorem map_word (f : V →ₗ[F2] V') (k : net.WindowWord) :
    f (guess.word slot cipher k) =
      guess.word (fun i => (slot i).map (Entry.map f)) (fun π => (cipher π).map (Entry.map f)) k := by
  cases k <;> exact map_wordOf f _ _

theorem map_trace (f : V →ₗ[F2] V') :
    (guess.trace slot cipher).map f =
      guess.trace (fun i => (slot i).map (Entry.map f)) fun π => (cipher π).map (Entry.map f) := by
  simp only [trace, Trace.map_ofCoords f.map_zero, map_combine, map_word, Option.map_map]
  rfl

variable {guess slot cipher} {F : Oracle net.roundShape V}

/-- A right guess is a window of a cycle. -/
theorem Right.exists_cycle (h : guess.Right slot cipher) (rounds : ∀ i w, slot i = some w → w ∈ F.entries)
    (ciphers : ∀ π e, cipher π = some e → e ∈ F.cipher.entries) :
    ∃ Z : Cycle F, Z.AgreeAt (guess.trace slot cipher) guess.1 ∧
      ∀ k, slot (guess.2.1 k) = some (Z.round (windowRound guess.1 k)) := by
  obtain ⟨inSlots, inCipher⟩ := h
  generalize guess.trace slot cipher = t at *
  obtain ⟨Z, first⟩ := Cycle.exists_agreeAt F t guess.1.isLt.le
  have step (j : Fin net.r) (inside : net.InWindow guess.1 j) : Z.AgreeAt t (j + 1) ↔ Z.AgreeAt t j := by
    obtain ⟨k, rfl⟩ := inWindow_iff.1 inside
    exact Trace.agreeAt_succ_iff_of_mem (Z.round_mem _) (rounds _ _ (inSlots k))
  have across (wraps : net.r < guess.1 + net.d + 2) (ciphertext : Z.AgreeAt t net.r) : Z.AgreeAt t 0 := by
    have point : Z.cipher.point true = t.cipher.point true := Trace.cipher_point_eq_iff.2 ciphertext
    refine (Trace.cipher_eq_iff.1 ?_).1
    rw [← F.cipher.entryAt_point Z.cipher_mem true, point, F.cipher.entryAt_point (ciphers _ _ (inCipher wraps))]
  refine ⟨Z, first, fun k => ?_⟩
  have agree : Z.AgreeAt t (windowRound guess.1 k) := along_window step across first (inWindow_iff.2 ⟨k, rfl⟩)
  rw [inSlots k, Trace.round_eq_of_agreeAt (back := false) (Z.round_mem _) (rounds _ _ (inSlots k)) agree]

/-- Some sums of the words `x` give every vertex of a cycle that lies in their span. -/
theorem exists_forms {W : Type} [Fintype W] (Z : Cycle F) (x : W → V) : ∃ forms : net.Coord → Form W,
    ∀ l ≤ net.r, Z.VertexIn (.span F2 (Set.range x)) l →
      Z.AgreeAt (.ofCoords Z.key fun c => combine x (forms c)) l := by
  let form := Function.invFun (combine x)
  have spec {v : V} (mem : v ∈ Submodule.span F2 (Set.range x)) : combine x (form v) = v :=
    Function.invFun_eq ((Submodule.mem_span_range_iff_exists_fun F2).1 mem)
  refine ⟨fun c => form (c.elim Z.mask (Z.x ·)), fun l _ vertex => ⟨rfl, fun _ => (spec vertex.mask).symm, ?_⟩⟩
  intro c low high
  simp [Trace.ofCoords, show c < net.r + net.d by omega, spec (vertex.x c low high)]

/-- Every window of a cycle can be guessed. -/
theorem exists_right (ciphers : ∀ π, cipher π = (outerPoint (slot π.1) (slot π.2)).map F.cipher.entryAt) {Z : Cycle F}
    {start : Fin net.r} {w : Fin (net.d + 2) → ι} (inSlots : ∀ k, slot (w k) = some (Z.round (windowRound start k))) :
    ∃ rest, Right (start, w, rest) slot cipher := by
  obtain ⟨π, inCipher⟩ :
      ∃ π : Fin (net.d + 2) × Fin (net.d + 2), net.r < start + net.d + 2 → cipher (w π.1, w π.2) = some Z.cipher := by
    by_cases wraps : net.r < start + net.d + 2
    · obtain ⟨i, j, next, outer, hi, hj⟩ := exists_outer_pair wraps
      obtain ⟨k, rfl⟩ := inWindow_iff.1 hi
      obtain ⟨k', rfl⟩ := inWindow_iff.1 hj
      refine ⟨(k, k'), fun _ => ?_⟩
      rw [ciphers, inSlots, inSlots, outerPoint_round _ next outer, Option.map_some, Oracle.entryAt_point Z.cipher_mem]
    · exact ⟨0, fun yes => absurd yes wraps⟩
  -- Every vertex of the window lies in the span `U` of its words.
  let U := Submodule.span F2 (Set.range (word (start, w, π, 0) slot cipher))
  have rounds (j : Fin net.r) (inside : net.InWindow start j) : (Z.round j).In U := by
    obtain ⟨k, rfl⟩ := inWindow_iff.1 inside
    exact fun p => Submodule.subset_span ⟨.inl (k, p), congrArg (wordOf · p) (inSlots k)⟩
  have ends (wraps : net.r < start + net.d + 2) : Z.cipher.In U :=
    fun p => Submodule.subset_span ⟨.inr p, congrArg (wordOf · p) (inCipher wraps)⟩
  obtain ⟨forms, computes⟩ := exists_forms Z (word (start, w, π, 0) slot cipher)
  have agree {l : ℕ} (hl : l ≤ net.r) (vertex : Z.VertexIn U l) :
      Z.AgreeAt (trace (start, w, π, forms) slot cipher) l :=
    { computes l hl vertex with key := by simp [trace, Trace.ofCoords, key, inSlots] }
  refine ⟨(π, forms), fun k => (inSlots k).trans ?_, fun wraps => (inCipher wraps).trans ?_⟩
  · have inside : net.InWindow start (windowRound start k) := inWindow_iff.2 ⟨k, rfl⟩
    have before := Cycle.vertexIn_of_window rounds ends inside
    have after := (Cycle.vertexIn_succ_iff (rounds _ inside)).2 before
    rw [Trace.round_congr (agree (by omega) before) (agree (by omega) after)]
  · obtain ⟨plaintext, ciphertext⟩ := Cycle.cipher_in_iff.1 (ends wraps)
    rw [Trace.cipher_eq_iff.2 ⟨agree (by omega) plaintext, agree le_rfl ciphertext⟩]

end Candidate
end QuantumIdealCipher
