import RangeAvoidance.Tree

/-!
# Longer blocks (Lemma 6.5)

Feeding `G` into itself stretches its output to any polynomial length. From a string that the longer function misses, we
take first preimages for as long as we can, and get stuck at a string that `G` misses.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

section
variable {N B : ℕ} (G : Str N → Str (N + 1))

/-- Apply `G` to the first `N` bits. -/
def grow (l : List F2) : List F2 := List.ofFn (G (ofList N l)) ++ l.drop N

/-- Replace the first `N + 1` bits by their first preimage, if they have one. -/
def shrink (l : List F2) : List F2 := (first (G · = ofList (N + 1) l)).elim l fun x => List.ofFn x ++ l.drop (N + 1)

/-- `G`, stretched to `B` bits. -/
def stretch (B : ℕ) (x : Str N) : Str B := ofList B ((grow G)^[B - N] (List.ofFn x))

/-- The string at which the shrinking of a block gets stuck. -/
def stuckAt (y : Str B) : Str (N + 1) := ofList (N + 1) ((shrink G)^[B - N] (List.ofFn y))

variable {G}

theorem exists_grow_eq (k : ℕ) {l : List F2} (len : l.length = N + k) (h : ofList (N + 1) ((shrink G)^[k] l) ∈ Set.range G) :
    ∃ x : Str N, (grow G)^[k] (List.ofFn x) = l := by
  induction k generalizing l with
  | zero => exact ⟨ofList N l, ofFn_ofList len⟩
  | succ k ih =>
    cases found : first (G · = ofList (N + 1) l) with
    | none =>
      rw [Function.iterate_fixed (by rw [shrink, found]; rfl)] at h
      exact h.elim fun x hx => (first_eq_none.1 found x hx).elim
    | some x =>
      rw [Function.iterate_succ_apply, shrink, found] at h
      obtain ⟨x₀, eq⟩ := ih (by simp; omega) h
      refine ⟨x₀, ?_⟩
      rw [Function.iterate_succ_apply', eq, Option.elim_some, grow, ofList_ofFn_append, List.drop_left' List.length_ofFn,
        (first_eq_some.1 found).1]
      refine Eq.trans (congrArg (· ++ _) (List.ext_getElem (by simp; omega) fun i hi _ => ?_)) (l.take_append_drop (N + 1))
      have : i < l.length := by rw [List.length_ofFn] at hi; omega
      rw [List.getElem_ofFn]
      simp [ofList, this]

theorem stuckAt_notMem (le : N ≤ B) {y : Str B} (missed : y ∉ Set.range (stretch G B)) : stuckAt G y ∉ Set.range G := fun h =>
  let ⟨x, eq⟩ := exists_grow_eq (B - N) (by rw [List.length_ofFn]; omega) h
  missed ⟨x, by rw [stretch, eq, ofList_ofFn]⟩

end

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N B : α → ℕ} {G : ∀ a, Ω → Str (N a) → Str (N a + 1)}

theorem Evaluates.stretch (hG : Evaluates e G K) (hB : PTime e B) : Evaluates e (fun a ω => stretch (G a ω) (B a)) K := by
  have hN := hG.inputs
  have len (a ω) (x : Str (N a)) (i) : ((grow (G a ω))^[i] (List.ofFn x)).length = N a + i := by
    induction i with
    | zero => exact List.length_ofFn
    | succ i ih => rw [Function.iterate_succ_apply', grow, List.length_append, List.length_ofFn, List.length_drop]; omega
  refine ⟨hN, hB, Computes.apply (f := fun (p : Σ a, Str (N a)) ω => (grow (G p.1 ω))^[B p.1 - N p.1] (List.ofFn p.2)) ?_
    (fun p => ofList (B p.1)) (by ptime)⟩
  refine .iterate (f := fun (p : Σ a, Str (N a)) ω => grow (G p.1 ω)) (fun p l => l.length ≤ N p.1 + B p.1) ?_ (by ptime)
    (by ptime) ((Bounded.const F2).list (by ptime)) fun p ω i le => by rw [len]; omega
  have hG' := (hG.weaken (ι := fun a => Str (N a))).weaken (ι := fun _ => List F2)
  have value := hG'.on (x := fun q : Σ _ : Σ a, Str (N a), List F2 => ofList (N q.1.1) q.2) (by ptime)
  exact value.apply (fun q y => List.ofFn y ++ q.2.drop (N q.1.1)) (by ptime)

theorem Evaluates.stuckAt {y : ∀ a, Str (B a)} (hG : Evaluates e G K) (hB : PTime e B) (hy : PTime e y) :
    Computes e K.merlin fun a ω => stuckAt (G a ω) (y a) := by
  have hN := hG.inputs
  have len (a ω i) : ((shrink (G a ω))^[i] (List.ofFn (y a))).length ≤ N a + B a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', shrink]
      cases first _ with
      | none => exact ih
      | some x => rw [Option.elim_some, List.length_append, List.length_ofFn, List.length_drop]; omega
  refine Computes.apply (f := fun a ω => (shrink (G a ω))^[B a - N a] (List.ofFn (y a))) ?_ (fun a => ofList (N a + 1))
    (by ptime)
  refine .iterate (f := fun a ω => shrink (G a ω)) (fun a l => l.length ≤ N a + B a) ?_ (by ptime) (by ptime)
    ((Bounded.const F2).list (by ptime)) fun a ω i _ => len a ω i
  exact (hG.weaken.preimage (.of_ptime (f := fun p : Σ _ : α, List F2 => ofList (N p.1 + 1) p.2) (by ptime))).apply
    (fun p o => o.elim p.2 fun x => List.ofFn x ++ p.2.drop (N p.1 + 1)) (by ptime)

end RangeAvoidance
