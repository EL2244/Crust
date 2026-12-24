import QuantumIdealCipher.Programs.Rules
import Shared.Complexity.PolyTime.Calculus.Coded

/-! # Slots, and looking up an answer

A slot is a place from which a program can read an entry. It may be empty, and several slots may show the same
entry. The routine `lookUpOrDraw` samples an oracle lazily, with the slots as its memory. -/

noncomputable section
namespace QuantumIdealCipher
open Program Complexity
variable {σ τ : Shape} {C W V E ι : Type} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V]
  [Fintype ι] [Coded ι]

omit [Fintype ι] in
theorem find?_allOf_eq [Finite ι] {P : ι → Bool} {a : ι} (h : ∀ i, P i ↔ i = a) : (allOf ι).find? P = some a := by
  cases found : (allOf ι).find? P with
  | none => exact absurd ((h a).2 rfl) (List.find?_eq_none.1 found a (mem_allOf a))
  | some i => rw [(h i).1 (List.find?_some found)]

/-- The tag of each slot, if it is occupied, and its words as sums of registers. -/
structure Slots (τ : Shape) (C W ι : Type) where
  tag : C → ι → Option τ.Tag
  word : C → ι → τ.Part → Form W

namespace Slots
variable (S : Slots τ C W ι)

/-- The entry that a slot shows in a given state. -/
def entry (state : C × (W → V)) (i : ι) : Option (Entry τ V) :=
  (S.tag state.1 i).map fun tag => ⟨tag, fun p => combine state.2 (S.word state.1 i p)⟩

/-- The entries that the slots show. -/
def entries (state : C × (W → V)) : Set (Entry τ V) := {e | ∃ i, S.entry state i = some e}

omit [DecidableEq W] [Fintype ι] [Coded ι] in
theorem entry_eq_some {state : C × (W → V)} {i : ι} {e : Entry τ V} :
    S.entry state i = some e ↔ S.tag state.1 i = some e.tag ∧ ∀ p, combine state.2 (S.word state.1 i p) = e.word p := by
  cases h : S.tag state.1 i <;> simp [entry, h, Entry.ext_iff, funext_iff]

/-- Puts in `target` word `l` of the answer of the first slot that matches a point, or a fresh word if no slot does. -/
def lookUpOrDraw (point : E → Point τ (Form W)) (l : Fin τ.width) (target : W) : Program σ C W E :=
  let search (e : E) (c : C) (equal : ι × τ.Arg → Bool) : Option ι :=
    (allOf ι).find? fun i => S.tag c i = some (point e).tag ∧ ∀ a, equal (i, a)
  .observe .equality (fun e c k => S.word c k.1 (τ.asked (point e).back k.2) + (point e).word k.2) search search <|
    .assign
      (fun e c => Function.update Form.reg target (e.2.elim 0 fun i => S.word c i (τ.answered (point e.1).back l)))
      (fun _ _ => Function.update Form.reg target 0) ;;
    .when (fun e _ => e.2.isNone) (.draw target)

omit [Fintype W] in
theorem price_lookUpOrDraw {M : Type} [AddCommMonoid M] (a b : M) (c : TestKind → ℕ → M)
    (point : E → Point τ (Form W)) (l : Fin τ.width) (target : W) :
    (S.lookUpOrDraw (σ := σ) point l target).price a b c =
      c .equality (Fintype.card ι * (τ.keyWords + τ.width)) + b := by
  simp [lookUpOrDraw, price]

omit [DecidableEq W] [Fintype ι] [Coded ι] in
/-- Equality tests tell whether a slot matches a point. -/
theorem matches_iff {O : Oracle σ V} {K : Submodule F2 V} {state : C × (W → V)} {point : Point τ (Form W)}
    {z : Point τ V} (value : point.map (combine state.2) = z) (i : ι) :
    (S.tag state.1 i = some point.tag ∧
        ∀ a, outcome O K .equality state.2 (S.word state.1 i (τ.asked point.back a) + point.word a)) ↔
      ∃ w, S.entry state i = some w ∧ w.Matches z := by
  subst value
  cases tag : S.tag state.1 i <;>
    simp [outcome, entry, tag, Entry.Matches, Entry.point, Point.map, funext_iff, xor_eq_zero]

/-- If the slots hold entries of `F`, then `lookUpOrDraw` fetches the answer of `F`, provided that this answer is
uniform when it is missing from the slots. -/
theorem lookUpOrDraw_runs {O : Oracle σ V} {K : Submodule F2 V} (F : Oracle τ V) {point : E → Point τ (Form W)}
    {l : Fin τ.width} {target : W} {e : E} {s t : C × (W → V)} {z : Point τ V}
    (before : s = (t.1, Function.update t.2 target 0)) (after : t.2 target = F.answer z l)
    (point_before : (point e).map (combine s.2) = z) (point_after : (point e).map (combine t.2) = z)
    (same : S.entry s = S.entry t) (sound : S.entries t ⊆ F.entries)
    (fresh : F.entryAt z ∉ S.entries t → Uniform O K t.2 (.reg target)) :
    (S.lookUpOrDraw point l target).Runs O K e s t := by
  classical
  refine .observe ((allOf ι).find? fun i => ∃ w, S.entry t i = some w ∧ w.Matches z)
    (by simp only [S.matches_iff point_before, same]) ?_ (by simp only [S.matches_iff point_after])
  have clears (x : W → V) (i : W) : combine x (Function.update Form.reg target 0 i) = Function.update x target 0 i := by
    by_cases h : i = target <;> simp [h]
  cases found : (allOf ι).find? fun i => ∃ w, S.entry t i = some w ∧ w.Matches z with
  | none =>
    have missing : F.entryAt z ∉ S.entries t := fun ⟨i, hi⟩ =>
      List.find?_eq_none.1 found i (mem_allOf i) (decide_eq_true ⟨_, hi, F.entryAt_matches z⟩)
    exact .seq (m := s) (.assign rfl (by simp [clears, before]) (by simp [clears, before]))
      (.when_true rfl ⟨before, fresh missing⟩ rfl)
  | some i =>
    obtain ⟨w, shows, hz⟩ : ∃ w, S.entry t i = some w ∧ w.Matches z := by simpa using List.find?_some found
    obtain rfl := F.eq_entryAt (sound ⟨i, shows⟩) hz
    have value := (S.entry_eq_some.1 (same ▸ shows : S.entry s i = _)).2 (τ.answered z.back l)
    have back : (point e).back = z.back := congrArg Point.back point_before
    refine .seq (m := t) (.assign (by rw [before]) (fun j => ?_) (by simp [clears, before])) (.when_false (by simp))
    by_cases h : j = target
    · simp [h, after, back, value, Oracle.entryAt]
    · simp [h, before]

end Slots
end QuantumIdealCipher
