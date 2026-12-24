import Shared.Complexity.Classes.OracleCalculus
import Shared.Complexity.PolyTime.Tactic
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.Sampling

/-!
# Randomized polynomial time with an oracle

The library's `OTime e f O` says that one machine, given the code `e a` and the oracle `O a`, computes `f a` in
polynomial time. The oracle may depend on a part of `a` that the code does not show, so the same machine serves for many
oracles. Here we add `OPPT`, which says the same about drawing from a law, with a rule for each way of building laws.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {α α' Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {e' : α' → Tree} {O : α → Q → A}
  {X Y ι : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (ι a)]
  {Z : ∀ a, X a → Type} [∀ a x, Coded (Z a x)]

/-! ## More rules for deterministic machines -/

theorem oTree_fst {g : α → Tree} (h : OTree e g O) : OTree e (fun a => (g a).fst) O := h.comp PTree.self.fst.oTree

theorem oTree_snd {g : α → Tree} (h : OTree e g O) : OTree e (fun a => (g a).snd) O := h.comp PTree.self.snd.oTree

/-- Calling a subroutine. -/
theorem oTime_call {f : ∀ a x, Z a x} {x : ∀ a, X a} (h : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1)
    (hx : PTime e x) : OTime e (fun a => f a (x a)) O :=
  h.pull (fun a => ⟨a, x a⟩) hx.ptree_ext

@[polytime] theorem oTime_listMap {f : ∀ a, X a → Y a} {l : ∀ a, List (X a)} (hl : PTime e l)
    (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OTime e (fun a => (l a).map (f a)) O :=
  OTime.map hl hf

/-- Filling in a table. -/
theorem oTime_lam [∀ a, Finite (X a)] {f : ∀ a x, Z a x} (hX : Listed e X)
    (h : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OTime e f O :=
  have entry : OTime (ext e X) (fun p => (⟨p.2, f p.1 p.2⟩ : Σ x, Z p.1 x)) fun p => O p.1 :=
    (OTree.keep h).comp (PTree.self.fst.snd.node PTree.self.snd).oTree
  (OTime.map (f := fun a x => (⟨x, f a x⟩ : Σ x, Z a x)) (l := fun a => allOf (X a)) hX entry :)

@[polytime] theorem oTime_optionMap {f : ∀ a, X a → Y a} {o : ∀ a, Option (X a)} (ho : PTime e o)
    (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OTime e (fun a => (o a).map (f a)) O :=
  ((OTime.map ho.optionToList hf).apply (fun _ l => l.head?) PTime.var.head?).congr fun a => by cases o a <;> rfl

@[polytime] theorem oTime_optionElim {f : ∀ a, X a → Y a} {y : ∀ a, Y a} {o : ∀ a, Option (X a)} (ho : PTime e o)
    (hy : PTime e y) (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    OTime e (fun a => (o a).elim (y a) (f a)) O :=
  ((oTime_optionMap ho hf).apply (fun a r => r.getD (y a)) (PTime.var.optionGetD hy.weaken)).congr fun a => by
    cases o a <;> rfl

@[polytime] theorem oTime_sumElim {f : ∀ a, X a → Y a} {g : ∀ a, ι a → Y a} {s : ∀ a, X a ⊕ ι a} (hs : PTime e s)
    (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1)
    (hg : OTime (ext e ι) (fun p => g p.1 p.2) fun p => O p.1) : OTime e (fun a => Sum.elim (f a) (g a) (s a)) O := by
  have both := ((oTime_optionMap hs.getLeft? hf).pair (oTime_optionMap hs.getRight? hg)).apply
    (fun _ r => r.1.elim r.2 fun y => some y) (by polytime)
  exact oTree_fst (both.congr (f' := fun a => some (Sum.elim (f a) (g a) (s a))) fun a => by cases s a <;> rfl)

/-! ## Randomized machines -/

/-- Given the code `e a` and the oracle `O a`, one machine draws from `μ a` in polynomial time. -/
def OPPT (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) (O : α → Q → A) : Prop :=
  ∃ (r : α → ℕ) (g : ∀ a, Str (r a) → Y a),
    PTime e r ∧ (OTime (ext e fun a => Str (r a)) (fun p => g p.1 p.2) fun p => O p.1) ∧ ∀ a, μ a = law (g a)

namespace OPPT
variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)}

theorem congr (h : OPPT e ν O) (eq : ∀ a, ν' a = ν a) : OPPT e ν' O := (funext eq : ν' = ν) ▸ h

theorem pull (h : OPPT e ν O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    OPPT e' (fun a => ν (φ a)) fun a => O (φ a) :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨fun a => r (φ a), fun a => g (φ a), hr.pull φ hφ,
    hg.pull (fun p : Σ a, Str (r (φ a)) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => Str (r a)), fun a => eq (φ a)⟩

/-- Draw without the oracle, and then compute with it. -/
theorem of_psample {f : ∀ a, X a → Y a} (h : PSample e μ) (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    OPPT e (fun a => (μ a).map (f a)) O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, fun a ρ => f a (g a ρ), hr, hf.pull (fun p : Σ a, Str (r a) => ⟨p.1, g p.1 p.2⟩) (ptree_ext.node hg),
    fun a => congrArg (·.map (f a)) (eq a)⟩

@[polytime] protected theorem pure {y : ∀ a, Y a} (h : OTime e y O) : OPPT e (fun a => Law.pure (y a)) O :=
  ⟨fun _ => 0, fun a _ => y a, .const 0, h.pull Sigma.fst ptree_ext, fun _ => (law_const _).symm⟩

@[polytime] theorem map {f : ∀ a, X a → Y a} (h : OPPT e μ O)
    (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OPPT e (fun a => (μ a).map (f a)) O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, fun a ρ => f a (g a ρ), hr, hg.bind (fun p x => f p.1 x)
    (hf.pull (fun q : Σ p : Σ a, Str (r a), X p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map X)),
    fun a => congrArg (·.map (f a)) (eq a)⟩

@[polytime] protected theorem law [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] {f : ∀ a, X a → Y a}
    (h : PSample e fun a => unif (X a)) (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    OPPT e (fun a => law (f a)) O := of_psample h hf

@[polytime] protected theorem unif [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (h : PSample e fun a => unif (X a)) :
    OPPT e (fun a => unif (X a)) O := of_psample (f := fun _ x => x) h PTime.var.oTime

/-- Over inputs of polynomial length, the coins can be flipped before the input is seen. -/
theorem common {f : ∀ a x, Law (Z a x)} (h : OPPT (ext e X) (fun p => f p.1 p.2) fun p => O p.1) (hX : Bounded e X) :
    ∃ (r : α → ℕ) (g : ∀ a, Str (r a) → ∀ x, Z a x), PTime e r ∧
      (OTime (ext (ext e fun a => Str (r a)) fun p => X p.1) (fun q => g q.1.1 q.1.2 q.2) fun q => O q.1.1) ∧
      ∀ a x, f a x = law fun ρ => g a ρ x := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := hr.pbound.exists_forall_le hX
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  have fits (p : Σ a, X a) : r p ≤ N p.1 := (le p).trans (le' _)
  refine ⟨N, fun a ρ x => g ⟨a, x⟩ fun i => ρ (Fin.castLE (fits ⟨a, x⟩) i), hN, ?_,
    fun a x => (eq ⟨a, x⟩).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm⟩
  have cut : PTime (ext (ext e X) fun p => Str (N p.1)) fun q (i : Fin (r q.1)) => q.2 (Fin.castLE (fits q.1) i) := by
    ptime
  exact (hg.pull (fun q : Σ p : Σ a, X a, Str (N p.1) => ⟨q.1, fun i => q.2 (Fin.castLE (fits q.1) i)⟩)
    (ptree_ext.node cut)).pull (fun q : Σ p : Σ a, Str (N a), X p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap

@[polytime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : OPPT e μ O)
    (hf : OPPT (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OPPT e (fun a => (μ a).bind (f a)) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le hg.size (by ptime : Bounded e fun a => Str (r a))
  obtain ⟨r', g', hr', hg', eq'⟩ := common (e := e) (O := O) (X := fun a => {x : X a // (enc x).size ≤ b a})
    (f := fun a x => f a x.1) (hf.pull (fun p : Σ a, {x : X a // (enc x).size ≤ b a} => ⟨p.1, p.2.1⟩) .self)
    ⟨b, hb, fun _ x => x.2⟩
  have first : OTime (ext e fun a => Str (r a) × Str (r' a))
      (fun p => (⟨g p.1 p.2.1, le ⟨p.1, p.2.1⟩⟩ : {x : X p.1 // (enc x).size ≤ b p.1})) fun p => O p.1 :=
    (hg.pull (e' := ext e fun a => Str (r a) × Str (r' a)) (fun p => ⟨p.1, p.2.1⟩)
      (PTree.self.fst.node PTree.self.snd.fst) :)
  refine (OPPT.law (e := e) (f := fun a (p : Str (r a) × Str (r' a)) => g' a p.2 ⟨g a p.1, le ⟨a, p.1⟩⟩) (by ptime)
    (first.bind (fun p x => g' p.1 p.2.2 x) (hg'.pull
      (fun q : Σ p : Σ a, Str (r a) × Str (r' a), {x : X p.1 // (enc x).size ≤ b p.1} => ⟨⟨q.1.1, q.1.2.2⟩, q.2⟩)
      ((PTree.self.fst.fst.node PTree.self.fst.snd.snd).node PTree.self.snd)))).congr fun a => ?_
  rw [law_prod, eq, law_bind]
  exact Law.bind_congr _ fun ρ => eq' a ⟨g a ρ, le ⟨a, ρ⟩⟩

/-- Compute first, and then draw. -/
theorem after {x : ∀ a, X a} (hx : OTime e x O) (f : ∀ a, X a → Law (Y a))
    (hf : OPPT (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OPPT e (fun a => f a (x a)) O :=
  ((OPPT.pure hx).bind hf).congr fun _ => (Law.pure_bind ..).symm

@[polytime] theorem prod (h : OPPT e μ O) (h' : OPPT e ν O) : OPPT e (fun a => (μ a).prod (ν a)) O :=
  h.bind (f := fun a x => (ν a).map fun y => (x, y))
    ((h'.pull Sigma.fst ptree_ext).map (f := fun p y => (p.2, y)) (PTime.var.weaken.pair .var).oTime)

@[polytime] theorem pi [∀ a, Finite (X a)] {f : ∀ a x, Law (Z a x)} (hX : Listed e X)
    (h : OPPT (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OPPT e (fun a => Law.pi (f a)) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h.common hX.bounded
  have coins : PTime (ext (ext e fun a => X a → Str (r a)) fun p => X p.1) fun q => q.1.2 q.2 := by ptime
  refine (OPPT.law (e := e) (f := fun a (ρ : X a → Str (r a)) x => g a (ρ x) x) (by ptime)
    (oTime_lam (hX.pull _ ptree_ext) (hg.pull (fun q : Σ p : Σ a, X a → Str (r a), X p.1 => ⟨⟨q.1.1, q.1.2 q.2⟩, q.2⟩)
      ((PTree.self.fst.fst.node coins).node PTree.self.snd)))).congr fun a => ?_
  rw [law_pi_eq_pi fun x ρ => g a ρ x, funext (eq a)]

@[polytime] theorem iid [∀ a, Finite (ι a)] (hι : Listed e ι) (h : OPPT e ν O) :
    OPPT e (fun a => (ν a).iid (ι a)) O := pi (f := fun a _ => ν a) hι (h.pull Sigma.fst ptree_ext)

@[polytime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : OPPT e ν O)
    (h' : OPPT e ν' O) : OPPT e (fun a => if c a then ν a else ν' a) O := by
  refine ((h.prod h').map (f := fun a p => if c a then p.1 else p.2) (PTime.oTime (by ptime))).congr fun a => ?_
  split_ifs
  exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

/-- Every possible output has polynomial length. -/
theorem size (h : OPPT e ν O) : ∃ b, PTime e b ∧ ∀ a, ∀ y ∈ (ν a).support, codeLength y ≤ b a := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le hg.size (by ptime : Bounded e fun a => Str (r a))
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  refine ⟨N, hN, fun a y hy => ?_⟩
  obtain ⟨ρ, rfl⟩ := (mem_support_law ..).1 (eq a ▸ hy)
  exact (codeLength_eq _).trans_le ((le ⟨a, ρ⟩).trans (le' a))

end OPPT
end OneWayHelp
