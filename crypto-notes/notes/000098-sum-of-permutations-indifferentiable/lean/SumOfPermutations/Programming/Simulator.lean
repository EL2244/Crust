import SumOfPermutations.Programming.Tables
import SumOfPermutations.Constructions.Translations

/-!
# The simulator for matchings is a program

We go through its definitions in order.
-/

noncomputable section
namespace SumOfPermutations
open Sim
variable {ι : Type 1} [Family ι] {Γ : ι → Graph} [graph : ProgrammableGraph Γ] {A K : ι → Type} [Data A] [Data K]
  {T : ∀ i, A i → List (Entry (Γ i))} {u v : ∀ i, A i → (Γ i).V} {z z' : ∀ i, A i → (Γ i).Z}

/-! ## The equations -/

theorem Pushable.sparse {p : ∀ i, A i → Poly (Unknown (Γ i))} (hT : Elementary T) (h : Pushable p) :
    Pushable fun i a => sparse (T i a) (p i a) :=
  .scale ((Drawable.ratio (c := 128) (by norm_num) hT.length .card fun _ _ => Fintype.card_pos).congr fun i a => by
    rw [Graph.L, graph.card_X, Nat.cast_ofNat]) h

/-- `program`, with the rules for polynomials and for the table. -/
local macro "pushable" " [" rules:term,* "]" : tactic =>
  `(tactic| program [Pushable.blend, Pushable.mul, Pushable.neg, Pushable.sparse, Pushable.scale, Pushable.var, Pushable.one,
    Pushable.zero, Pushable.ite, Pushable.bind, Elementary.inl, Elementary.inr, Elementary.mate, Elementary.isUsed, $rules,*])

namespace Pushable

protected theorem colorBracket (hT : Elementary T) (hz : Elementary z) (hu : Elementary u) (hv : Elementary v) :
    Pushable fun i a => colorBracket (T i a) (z i a) (u i a) (v i a) := by
  unfold colorBracket hPoly sPoly
  pushable [hT]

protected theorem vertexBracket (hT : Elementary T) (hv : Elementary v) (hz : Elementary z) (hz' : Elementary z') :
    Pushable fun i a => vertexBracket (T i a) (v i a) (z i a) (z' i a) := by
  unfold vertexBracket αPoly hPoly
  pushable [hT]

protected theorem verdict (hT : Elementary T) (hv : Elementary v) (hz : Elementary z) :
    Pushable fun i a => verdict (T i a) (v i a) (z i a) := by
  unfold verdict compound
  pushable [hT]

protected theorem rule {s : ∀ i, A i → Unknown (Γ i)} (hT : Elementary T) (hs : Elementary s) :
    Pushable fun i a => rule (T i a) (s i a) := by
  have vertex {v : ∀ i, A i → (Γ i).V} (hv : Elementary v) : Pushable fun i a => rule (T i a) (.inl (v i a)) := by
    simp only [rule]
    pushable [hT.comp, hv.comp, graph.drawY.comp (.const ()), Drawable.randomEntry, Pushable.vertexBracket,
      graph.isColor.comp, graph.color.comp, Elementary.color]
  have color {z : ∀ i, A i → (Γ i).Z} (hz : Elementary z) : Pushable fun i a => rule (T i a) (.inr (z i a)) := by
    simp only [rule]
    pushable [hT.comp, hz.comp, graph.drawV.comp (.const ()), Drawable.randomEntry, Pushable.colorBracket, Elementary.vertex,
      Elementary.color]
  have code := Elementary.decode unknownCode hs
  exact (Pushable.ite (dec := fun _ _ => instDecidableEqBool _ _) (code.fst.same (.const true)) (vertex code.snd.fst)
    (color code.snd.snd)).congr fun i a => by cases s i a <;> rfl

end Pushable

/-! ## Answering a query -/

namespace Programmable
variable {k : ∀ i, A i → K i} {q : ∀ i, A i → Ask (Γ i)} {trials calls : ∀ i, A i → ℕ}

protected theorem candidate (hk : Elementary k) (hq : Elementary q) : Programmable fun i a => candidate (k i a) (q i a) := by
  have forward {x : ∀ i, A i → (Γ i).X} (hx : Elementary x) : Programmable fun i a => candidate (k i a) (.forward (x i a)) := by
    simp only [candidate]
    program [hk.comp, hx.comp, graph.drawV.comp (.const ()), graph.color.comp, Elementary.entry]
  have inverse {y : ∀ i, A i → (Γ i).V} (hy : Elementary y) : Programmable fun i a => candidate (k i a) (.inverse (y i a)) := by
    simp only [candidate, ← coin_half, show (1 / 2 : ℝ) = (1 / 2 : ℚ) by norm_num]
    program [hk.comp, hy.comp, graph.drawX.comp (.const ()), graph.color.comp, Elementary.mate, Elementary.entry]
  have code := Elementary.decode askCode hq
  exact (Programmable.ite (dec := fun _ _ => instDecidableEqBool _ _) (code.fst.same (.const true)) (forward code.snd.fst)
    (inverse code.snd.snd)).congr fun i a => by cases q i a <;> rfl

protected theorem trial (hT : Elementary T) (hk : Elementary k) (hq : Elementary q) (hc : Elementary calls) :
    Programmable fun i a => trial (T i a) (k i a) (q i a) (calls i a) := by
  unfold trial estimate isOpen
  program [hT.comp, hc.comp, Programmable.candidate, (Pushable.verdict _ _ _).drawable, Pushable.expand, Pushable.rule,
    Elementary.isEmpty, Elementary.isUsed, Elementary.lookup, Elementary.forward, Elementary.mate, Elementary.input,
    Elementary.vertex, Elementary.color]

protected theorem search (hT : Elementary T) (hk : Elementary k) (hq : Elementary q) (ht : Elementary trials)
    (hc : Elementary calls) : Programmable fun i a => search (T i a) (k i a) (q i a) (trials i a) (calls i a) := by
  unfold search
  program [hT.comp, hk.comp, hq.comp, Programmable.trial]

open Classical in
/-- `answer`, with tests in place of its pattern matching. -/
private theorem answer_eq {Γ : Graph} {K : Type} (m : Memory Γ K) (k : K) (a : Ask Γ) : answer m k a =
    if (lookup (m.tables k) a).isSome then pure ((lookup (m.tables k) a).getD default, m) else
      search (m.tables k) k a (m.trials + 2) m.calls >>= fun r => pure (r.2.2.getD default,
        ⟨if r.2.2.isSome then Function.update m.tables k (m.tables k ++ [r.2.2.getD default]) else m.tables, r.1, r.2.1⟩) := by
  rw [answer]
  cases lookup (m.tables k) a
  · exact bind_congr fun ⟨_, _, found⟩ => by cases found <;> rfl
  · rfl

protected theorem answer [Keys K] {m : ∀ i, A i → Memory (Γ i) (K i)} (hm : Elementary m) (hk : Elementary k)
    (hq : Elementary q) : Programmable fun i a => answer (m i a) (k i a) (q i a) := by
  have code := Elementary.decode memoryCode hm
  have tables : Elementary fun i a => (m i a).tables := code.fst
  have trials : Elementary fun i a => (m i a).trials := code.snd.fst
  have table := (Keys.read _).comp (tables.pair hk)
  simp only [answer_eq]
  refine .ite ((table.lookup hq).isSome.same (.const true)) (.pure (((table.lookup hq).getD .blank).pair hm))
    ((Programmable.search table hk hq (trials.add_const 2) code.snd.snd).bind (.pure ?_))
  have result : Elementary fun i (r : A i × ℕ × ℕ × Option (Entry (Γ i))) => r.2 := Elementary.id.snd
  have found := result.snd.snd
  exact (found.getD .blank).pair (.encode memoryCode ((Elementary.ite (found.isSome.same (.const true))
    ((Keys.write _).comp ((tables.comp Elementary.id.fst).pair ((hk.comp Elementary.id.fst).pair
      ((table.comp Elementary.id.fst).append (found.getD .blank)))))
    (tables.comp Elementary.id.fst)).pair (result.fst.pair result.snd.fst)))

end Programmable

/-! ## Translating queries -/

/-- The three parts of a translation take constant time. -/
structure Translation.IsElementary {X Q R : ι → Type} [Data X] [Data Q] [Data R]
    (T : ∀ i, Translation (Γ i) (K i) (X i) (Q i) (R i)) : Prop where
  input : Elementary fun i => (T i).input
  ask : Elementary fun i => (T i).ask
  read : Elementary fun i (r : Q i × Entry (Γ i)) => (T i).read r.1 r.2

namespace Translation
variable [Keys K] {X Q R : ι → Type} [Data X] [Data Q] [Data R] {T : ∀ i, Translation (Γ i) (K i) (X i) (Q i) (R i)}

omit [Data X] [Data Q] [Data R] in
variable (T) in
theorem elementary_start : Elementary fun i (_ : Unit) => (T i).simulator.start :=
  have tables := (Keys.new (Key := K) _).comp (Elementary.emptyTable (Γ := Γ) (A := fun _ => Unit))
  .encode memoryCode ((tables.pair (Elementary.log.pair (.numeral 0 4 0))).congr fun i _ => by
    simp [memoryCode, simulator, SumOfPermutations.simulator, graph.card_X])

theorem IsElementary.answer (h : IsElementary T) :
    Programmable fun i (r : Memory (Γ i) (K i) × Q i) => (T i).simulator.answer r.1 r.2 :=
  have ask := h.ask.comp (Elementary.id (A := fun i => Memory (Γ i) (K i) × Q i)).snd
  ((Programmable.answer Elementary.id.fst ask.fst ask.snd).rename h.input).bind
    (k := fun i (r : Memory (Γ i) (K i) × Q i) (out : Entry (Γ i) × Memory (Γ i) (K i)) => pure ((T i).read r.2 out.1, out.2))
    (.pure ((h.read.comp (Elementary.id.fst.snd.pair Elementary.id.snd.fst)).pair Elementary.id.snd.snd))

end Translation
end SumOfPermutations
