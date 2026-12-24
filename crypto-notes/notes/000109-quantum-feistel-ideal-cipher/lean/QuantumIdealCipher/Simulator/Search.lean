import QuantumIdealCipher.Simulator.Windows

/-! # Choosing the next cycle to complete

The slots `log (j, ·)` hold the cycles completed so far. The search returns the first window that lies on none of them.
It is a function of the tags and of one batch of equality tests, so a program can compute it and erase it again. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
variable {net : Network} {V V' ι κ : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V']

/-- The words of the vertex of level `i`, with zero in place of the others. -/
def Trace.vertex (t : Trace net V) (i : ℕ) (c : net.Coord) : V :=
  c.elim (if net.d = 1 then t.mask else 0) fun c => if i ≤ c.val ∧ c.val < i + net.d then t.x c else 0

theorem Trace.map_vertex (f : V →ₗ[F2] V') (t : Trace net V) (i : ℕ) (c : net.Coord) :
    f (t.vertex i c) = (t.map f).vertex i c := by
  cases c <;> simp [vertex, apply_ite f]

theorem Cycle.vertex_eq {F : Oracle net.roundShape V} {Z : Cycle F} {t : Trace net V} {i : ℕ} (h : Z.AgreeAt t i) :
    t.vertex i = Z.coordsIn {c | i ≤ c ∧ c < i + net.d} := by
  funext c
  cases c with
  | none => rcases net.d_eq with d | d <;> simp [Trace.vertex, Trace.coordsIn, d, h.mask, Z.mask_eq]
  | some c =>
    simp only [Trace.vertex, Trace.coordsIn, Option.elim_some, Set.mem_ofPred_eq]
    split_ifs with hc
    exacts [(h.x c hc.1 hc.2).symm, rfl]

namespace Search

/-- The tests check each word of each guess, and compare any two slots. -/
abbrev Test (net : Network) (ι : Type) : Type := Candidate net ι × net.WindowWord ⊕ ι × ι × net.roundShape.Part

variable (log : κ × Fin net.r → ι) (slot : ι → Option (net.Round V)) (cipher : ι × ι → Option (net.Cipher V))

/-- The sum that a test compares with zero. -/
def tested : Test net ι → V :=
  Sum.elim
    (fun g => g.1.word slot cipher g.2 +
      Sum.elim (fun k => ((g.1.trace slot cipher).round (windowRound g.1.1 k.1)).word k.2)
        (g.1.trace slot cipher).cipher.word g.2)
    fun k => wordOf (slot k.1) k.2.2 + wordOf (slot k.2.1) k.2.2

theorem map_tested (f : V →ₗ[F2] V') (test : Test net ι) :
    f (tested slot cipher test) =
      tested (fun i => (slot i).map (Entry.map f)) (fun π => (cipher π).map (Entry.map f)) test := by
  rcases test with ⟨guess, k | p⟩ | k
  · simp only [tested, Sum.elim_inl, map_add, Candidate.map_word, ← Candidate.map_trace, ← Trace.map_round]
    rfl
  · simp only [tested, Sum.elim_inl, Sum.elim_inr, map_add, Candidate.map_word, ← Candidate.map_trace,
      ← Trace.map_cipher]
    rfl
  · simp only [tested, Sum.elim_inr, map_add, map_wordOf]

variable [Fintype κ] [Fintype ι] [DecidableEq ι] [Coded ι]

/-- The first right guess that is not in the log, and its key, from the tags and the outcomes of the tests. -/
def find (tag : ι → Option net.roundShape.Tag) (cipherTag : ι × ι → Option net.Key) (equal : Test net ι → Bool) :
    Option (Candidate net ι × net.Key) :=
  Option.map (fun g => (g, g.key tag)) <| (allOf (Candidate net ι)).find? fun g =>
    ((∀ k, tag (g.2.1 k) = some (windowRound g.1 k, g.key tag) ∧ ∀ p, equal (.inl (g, .inl (k, p)))) ∧
      (net.r < g.1 + net.d + 2 → cipherTag g.pair = some (g.key tag) ∧ ∀ p, equal (.inl (g, .inr p)))) ∧
    ¬ ∃ j, ∀ k, tag (log (j, windowRound g.1 k)) = tag (g.2.1 k) ∧
      ∀ p, equal (.inr (log (j, windowRound g.1 k), g.2.1 k, p))

open Classical in
/-- What the search returns on given entries. -/
def result : Option (Candidate net ι × net.Key) :=
  find log (fun i => (slot i).map Entry.tag) (fun π => (cipher π).map Entry.tag)
    fun test => tested slot cipher test = 0

open Classical in
/-- The tests mean what they should. -/
theorem result_eq : result log slot cipher = Option.map (fun g => (g, g.key fun i => (slot i).map Entry.tag))
    ((allOf (Candidate net ι)).find? fun g =>
      g.Right slot cipher ∧ ¬ ∃ j, ∀ k, slot (log (j, windowRound g.1 k)) = slot (g.2.1 k)) := by
  refine congrArg _ (congrArg (List.find? · _) (funext fun g => decide_eq_decide.2 ?_))
  simp only [Candidate.Right, eq_iff_wordOf (V := V), tested, Sum.elim_inl, Sum.elim_inr, xor_eq_zero,
    decide_eq_true_eq]
  rfl

variable {log slot cipher} {F : Oracle net.roundShape V}

/-- A program makes the tests on sums of its registers, and finds what the search returns on their values. -/
theorem find_outcome {σ : Shape} {O : Oracle σ V} {K : Submodule F2 V} {W : Type} [Fintype W] [DecidableEq W]
    {x : W → V} {slot' : ι → Option (net.Round (Form W))} {cipher' : ι × ι → Option (net.Cipher (Form W))}
    (rounds : ∀ i, (slot' i).map (Entry.map (combine x)) = slot i)
    (ciphers : ∀ π, (cipher' π).map (Entry.map (combine x)) = cipher π) :
    find log (fun i => (slot' i).map Entry.tag) (fun π => (cipher' π).map Entry.tag)
      (fun test => Program.outcome O K .equality x (tested slot' cipher' test)) = result log slot cipher := by
  obtain rfl := funext rounds
  obtain rfl := funext ciphers
  simp only [result, Option.map_map]
  refine congrArg _ (funext fun test => Bool.eq_iff_iff.2 ?_)
  rw [Program.outcome_equality, @decide_eq_true_eq _ (Classical.propDecidable _), ← map_tested]

/-- The guess gives the key of `Z`, and the first vertex of a window of `Z` among the entries `R`. -/
structure Found (Z : Cycle F) (R : Set (net.Round V)) (t : Trace net V) (start : Fin net.r) (key : net.Key) : Prop where
  key : key = Z.key
  vertex : Z.AgreeAt t start
  window : ∀ j : Fin net.r, net.InWindow start j → Z.round j ∈ R

/-- What the search returns is on a cycle that is not in the log. -/
theorem of_result_some (rounds : ∀ i w, slot i = some w → w ∈ F.entries)
    (ciphers : ∀ π e, cipher π = some e → e ∈ F.cipher.entries) {guess : Candidate net ι} {key : net.Key}
    (h : result log slot cipher = some (guess, key)) :
    ∃ Z : Cycle F, Found Z {w | ∃ i, slot i = some w} (guess.trace slot cipher) guess.1 key ∧
      ¬ ∃ j, ∀ i, slot (log (j, i)) = some (Z.round i) := by
  classical
  rw [result_eq] at h
  obtain ⟨_, found, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
  have accepted := List.find?_some found
  obtain ⟨right, new⟩ := of_decide_eq_true accepted
  obtain ⟨Z, agree, inSlots⟩ := right.exists_cycle rounds ciphers
  refine ⟨Z, ⟨agree.key.symm, agree, fun j inside => ?_⟩, fun ⟨j, logged⟩ => new ⟨j, fun k => ?_⟩⟩
  · obtain ⟨k, rfl⟩ := inWindow_iff.1 inside
    exact ⟨_, inSlots k⟩
  · rw [logged, inSlots]

/-- If it returns nothing, every window is part of a cycle in the log. -/
theorem of_result_none (ciphers : ∀ π, cipher π = (outerPoint (slot π.1) (slot π.2)).map F.cipher.entryAt)
    (h : result log slot cipher = none) {Z : Cycle F} {start : Fin net.r}
    (window : ∀ j : Fin net.r, net.InWindow start j → ∃ i, slot i = some (Z.round j)) :
    ∃ j : κ, ∀ i : Fin net.r, net.InWindow start i → slot (log (j, i)) = some (Z.round i) := by
  classical
  choose w inSlots using fun k => window (windowRound start k) (inWindow_iff.2 ⟨k, rfl⟩)
  obtain ⟨rest, right⟩ := Candidate.exists_right ciphers inSlots
  rw [result_eq, Option.map_eq_none_iff, List.find?_eq_none] at h
  obtain ⟨j, logged⟩ := not_not.1 fun new => h (start, w, rest) (mem_allOf _) (decide_eq_true ⟨right, new⟩)
  refine ⟨j, fun i inside => ?_⟩
  obtain ⟨k, rfl⟩ := inWindow_iff.1 inside
  exact (logged k).trans (inSlots k)

end Search
end QuantumIdealCipher
