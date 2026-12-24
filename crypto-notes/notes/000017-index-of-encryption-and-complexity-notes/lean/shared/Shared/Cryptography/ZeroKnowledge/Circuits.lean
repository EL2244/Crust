import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Machine.Gates
import Shared.Cryptography.Definitions.StatisticalDifference
import Shared.Cryptography.Sampling
import Shared.Probability.Entropy.Shannon

/-! # Pairs of circuits and samplable laws

The output of a given circuit can be sampled in polynomial time, and conversely a sampler can be written down as a circuit
(`PSample.exists_circuitPair`). So a reduction to Statistical Difference or to Entropy Difference only has to describe two
experiments, with outcomes in any type. -/

noncomputable section
namespace Cryptography
open Complexity

universe u
variable {α : Type u} {e : α → Tree}

/-! ## From circuits to laws -/

namespace CircuitPair
variable {C : α → CircuitPair} {b : α → F2}

@[ptime] theorem ptime_inputs (h : PTime e C) : PTime e fun a => (C a).inputs := PTree.fst h

@[ptime] theorem ptime_outputs (h : PTime e C) : PTime e fun a => (C a).outputs := (PTree.snd h).fst

@[ptime] theorem ptime_circuit (h : PTime e C) (hb : PTime e b) : PTime e fun a => (C a).circuit (b a) :=
  have both : PTime e fun a => (C a).circuit := (PTree.snd h).snd
  PTime.app _ _ both hb

@[ptime] theorem ptime_run {x : ∀ a, Str (C a).inputs} (h : PTime e C) (hb : PTime e b) (hx : PTime e x) :
    PTime e fun a => ((C a).circuit (b a)).run (x a) := by
  let G (a : α) := ((C a).circuit (b a)).2
  have tables : PTime e fun a => ((G a).op, (G a).left, (G a).right, (G a).out) := PTree.snd (ptime_circuit h hb)
  have gates : UGates e G := ⟨PTree.fst (ptime_circuit h hb), tables.fst.unlam, tables.snd.fst.unlam,
    tables.snd.snd.fst.unlam, tables.snd.snd.snd.unlam⟩
  exact PTime.subst (f := fun a => (G a).run) (gates.run (.fin (ptime_outputs h))) hx

@[ptime] theorem psample_output (h : PTime e C) (hb : PTime e b) : PSample e fun a => (C a).output (b a) :=
  PSample.law (f := fun a => ((C a).circuit (b a)).run) (.cube (ptime_inputs h)) (ptime_run h.weaken hb.weaken .var)

end CircuitPair

/-! ## From laws to circuits -/

/-- Two samplable laws on strings are the output distributions of circuits that can be written in polynomial time. -/
theorem PSample.exists_netlists {m : α → ℕ} {μ : ∀ a, F2 → Law (Str (m a))}
    (h : PSample (ext e fun _ => F2) fun p => μ p.1 p.2) :
    ∃ (n : α → ℕ) (C : ∀ a, F2 → Netlist (Fin (n a)) (Fin (m a))),
      (PTime e fun a => CircuitPair.mk (n a) (m a) (C a)) ∧ ∀ a b, law (C a b).run = μ a b := by
  have hm : PTime e m := PTime.subst (f := fun a (_ : F2) => m a) h.length (.const 0)
  obtain ⟨n, g, hn, hg, eq⟩ := h.common (Z := fun a _ => Str (m a)) (.const F2)
  obtain ⟨s, G, ⟨size, op, left, right, out⟩, run⟩ := PTime.exists_uGates (e := ext e fun _ => F2)
    (f := fun p => g p.1 p.2) hg (.fin hn.weaken) (.fin hm.weaken)
  let C (a : α) (b : F2) : Netlist (Fin (n a)) (Fin (m a)) := ⟨s ⟨a, b⟩, G ⟨a, b⟩⟩
  have tables : PTime (ext e fun _ => F2) fun p => ((G p).op, (G p).left, (G p).right, (G p).out) :=
    (PTime.lam (.fin size) op).pair <| (PTime.lam (.fin size) left).pair <|
      (PTime.lam (.fin size) right).pair (.lam (.fin hm.weaken) out)
  have hC : PTime e C := PTime.lam (.const F2) (PTree.node size tables)
  exact ⟨n, C, PTree.node hn (PTree.node hm hC), fun a b => (congrArg law (run ⟨a, b⟩)).trans (eq a b).symm⟩

section
variable {Y : Type} [Coded Y] {m : ℕ} {y y' : Y}

/-- The code of `y`, padded with zeros to `m` bits. -/
def paddedCode (m : ℕ) (y : Y) : Str m := fun i => if (encode y).getD i false then 1 else 0

/-- Padding loses nothing, since no code is a prefix of another. -/
theorem paddedCode_inj (hy : codeLength y ≤ m) (hy' : codeLength y' ≤ m) (h : paddedCode m y = paddedCode m y') :
    y = y' := by
  have pad (l : List Bool) (le : l.length ≤ m) :
      l ++ List.replicate (m - l.length) false = List.ofFn fun i : Fin m => l.getD i false := by
    refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
    by_cases lt : i < l.length <;> simp [List.getElem_append, lt]
  have same (i : Fin m) : (encode y).getD i false = (encode y').getD i false :=
    (by decide : ∀ a b : Bool, (if a then 1 else 0 : F2) = (if b then 1 else 0) → a = b) _ _ (congrFun h i)
  exact enc_injective (Tree.word_append_inj
    ((pad (encode y) hy).trans ((congrArg List.ofFn (funext same)).trans (pad (encode y') hy').symm))).1

end

/-- A map that is injective on the possible outcomes keeps the statistical distance. -/
theorem statDist_map_of_injective_on {X Y : Type*} {μ ν : Law X} {f : X → Y} {S : X → Prop} (hμ : ∀ x ∈ μ.support, S x)
    (hν : ∀ x ∈ ν.support, S x) (inj : ∀ x x', S x → S x' → f x = f x' → x = x') :
    statDist (μ.map f) (ν.map f) = statDist μ ν := by
  refine (statDist_map_le μ ν f).antisymm (statDist_le_iff.2 fun E => ?_)
  have image {ρ : Law X} (h : ∀ x ∈ ρ.support, S x) : ρ.pr E = (ρ.map f).pr fun y => ∃ x, S x ∧ f x = y ∧ E x :=
    ρ.pr_congr_support fun x hx => ⟨fun hE => ⟨x, h x hx, rfl, hE⟩, fun ⟨x', hS, eq, hE⟩ => inj x' x hS (h x hx) eq ▸ hE⟩
  rw [image hμ, image hν]
  exact close_statDist _ _ _

variable {Y : α → Type} [∀ a, Coded (Y a)] {μ ν : ∀ a, Law (Y a)}

/-- The outcomes of a samplable law have polynomial length. -/
theorem PSample.exists_codeLength_le (h : PSample e μ) :
    ∃ m : α → ℕ, PTime e m ∧ ∀ a, ∀ y ∈ (μ a).support, codeLength y ≤ m a := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := hg.codeLength.pbound.exists_forall_le (PSpace.cube hr).bounded
  obtain ⟨m, hm, le'⟩ := hb.exists_ptime
  refine ⟨m, hm, fun a y hy => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 (eq a ▸ hy)
  exact (le ⟨a, ρ⟩).trans (le' a)

/-- Two samplable laws give, in polynomial time, a pair of circuits with the same distance and the same entropy gap. -/
theorem PSample.exists_circuitPair (hμ : PSample e μ) (hν : PSample e ν) :
    ∃ C : α → CircuitPair, PTime e C ∧ (∀ a, (C a).distance = statDist (μ a) (ν a)) ∧
      ∀ a, (C a).entropyGap = (μ a).entropy - (ν a).entropy := by
  obtain ⟨m, hm, shortμ⟩ := hμ.exists_codeLength_le
  obtain ⟨m', hm', shortν⟩ := hν.exists_codeLength_le
  replace shortμ a y hy := (shortμ a y hy).trans (Nat.le_add_right _ (m' a))
  replace shortν a y hy := (shortν a y hy).trans (Nat.le_add_left _ (m a))
  have write : PTime (ext e Y) fun p => paddedCode (m p.1 + m' p.1) p.2 := by unfold paddedCode; ptime
  obtain ⟨n, C, hC, eq⟩ := PSample.exists_netlists (e := e)
    (μ := fun a b => if b = 0 then (μ a).map (paddedCode (m a + m' a)) else (ν a).map (paddedCode (m a + m' a)))
    (.ite (.eq .var (.const 0)) ((hμ.map (f := fun a => paddedCode (m a + m' a)) write).pull _ ptree_ext)
      ((hν.map (f := fun a => paddedCode (m a + m' a)) write).pull _ ptree_ext))
  refine ⟨_, hC, fun a => ?_, fun a => ?_⟩
  · simp only [CircuitPair.distance, CircuitPair.output, eq, one_ne_zero, ite_true, ite_false]
    exact statDist_map_of_injective_on (shortμ a) (shortν a) fun _ _ => paddedCode_inj
  · simp only [CircuitPair.entropyGap, CircuitPair.output, eq, one_ne_zero, ite_true, ite_false]
    rw [(μ a).entropy_map_of_injOn fun y h y' h' => paddedCode_inj (shortμ a y h) (shortμ a y' h'),
      (ν a).entropy_map_of_injOn fun y h y' h' => paddedCode_inj (shortν a y h) (shortν a y' h')]

end Cryptography
