import OneWayActions.Definitions.Oracles
import Shared.Complexity.Classes.OracleClasses
import Shared.Cryptography.Efficient
import Shared.Cryptography.Approximate

/-!
# Composing machines that have an oracle

The shared library proves polynomial time with a calculus. Its `OTime e f` says that `f a` is computed, with an oracle,
from a code `e a` of the parameters. The code `ext e X` has one more parameter, of type `X a`. This file ties our
definitions to that calculus, and adds the rules for machines with coins.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {O : Oracle}

/-! ## Machines with coins -/

/-- Given the code `e a` and the oracle, one can draw exactly from `μ a` in polynomial time. -/
def OSample (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) (O : Oracle) : Prop :=
  ∃ (r : α → ℕ) (g : ∀ a, Str (r a) → Y a),
    PTime e r ∧ OTime (ext e fun a => Str (r a)) (fun p => g p.1 p.2) (fun _ => O) ∧ ∀ a, μ a = law (g a)

namespace OSample
variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)}

/-- A sampler can ignore the oracle. -/
theorem of_pSample (h : PSample e ν) : OSample e ν O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, g, hr, hg.oTime, eq⟩

theorem congr (h : OSample e ν O) (eq : ∀ a, ν' a = ν a) : OSample e ν' O := (funext eq : ν' = ν) ▸ h

/-- The parameters can be computed from others. -/
theorem pull (h : OSample e ν O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : OSample e' (fun a => ν (φ a)) O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨fun a => r (φ a), fun a => g (φ a), hr.pull φ hφ, hg.pull _ (hφ.ext_map fun a => Str (r a)), fun a => eq (φ a)⟩

/-- A sample can be processed with the oracle. -/
theorem map (h : OSample e μ O) (f : ∀ a, X a → Y a) (hf : OTime (ext e X) (fun p => f p.1 p.2) fun _ => O) :
    OSample e (fun a => (μ a).map (f a)) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  exact ⟨r, fun a ρ => f a (g a ρ), hr,
    hg.bind (fun p x => f p.1 x) (hf.pull _ ((ptree_ext (e := e) (ι := fun a => Str (r a))).ext_map X)),
    fun a => congrArg (·.map (f a)) (eq a)⟩

/-- Over inputs of polynomial length, the number of coins need not depend on the input. -/
theorem exists_common_coins {f : ∀ a, X a → Law (Y a)} (h : OSample (ext e X) (fun p => f p.1 p.2) O) (hX : Bounded e X) :
    ∃ (r : α → ℕ) (g : ∀ a, X a × Str (r a) → Y a), PTime e r ∧
      OTime (ext e fun a => X a × Str (r a)) (fun p => g p.1 p.2) (fun _ => O) ∧
      ∀ a x, f a x = law fun ρ => g a (x, ρ) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := hr.pbound.exists_forall_le hX
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  have fits (a : α) (x : X a) : r ⟨a, x⟩ ≤ N a := (le _).trans (le' _)
  have input : PTree (ext e fun a => X a × Str (N a)) fun p => ext e X ⟨p.1, p.2.1⟩ := ptree_ext.node PTime.var.fst
  have count := hr.pull _ input
  have cut : PTime (ext e fun a => X a × Str (N a)) fun p i => p.2.2 (Fin.castLE (fits p.1 p.2.1) i) := by ptime
  exact ⟨N, fun a p => g ⟨a, p.1⟩ fun i => p.2 (Fin.castLE (fits a p.1) i), hN,
    hg.pull (fun p : Σ a, X a × Str (N a) => ⟨⟨p.1, p.2.1⟩, fun i => p.2.2 (Fin.castLE (fits _ _) i)⟩) (input.node cut),
    fun a x => (eq ⟨a, x⟩).trans (law_comp (law_coordinates (Fin.castLE_injective (fits a x))) _).symm⟩

/-- Two samplers can be run on independent coins. -/
theorem prod (h : OSample e μ O) (h' : OSample e ν O) : OSample e (fun a => (μ a).prod (ν a)) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨r', g', hr', hg', eq'⟩ := h'
  have coins : PSample e fun a => unif (Str (r a) × Str (r' a)) := by ptime
  let withCoins := ext e fun a => Str (r a) × Str (r' a)
  have first := hg.pull (e' := withCoins) (fun p => ⟨p.1, p.2.1⟩) (ptree_ext.node PTime.var.fst)
  have second := hg'.pull (e' := withCoins) (fun p => ⟨p.1, p.2.2⟩) (ptree_ext.node PTime.var.snd)
  exact ((of_pSample coins).map (fun a ρ => (g a ρ.1, g' a ρ.2)) (first.pair second)).congr fun a => by
    rw [eq, eq', unif_map, law_pair]

end OSample

/-! ## The definitions, in terms of the calculus -/

namespace Oracle
variable [Coded α]

theorem computes_iff {f : ∀ a, Y a} : O.Computes f ↔ OTime enc f fun _ => O :=
  ⟨fun h => OTree.comp (PolyTimeWith.oTime h) (PTime.of_encode (e := fun a => enc (encode (f a))) PTree.self).oTime,
    fun h => (h.apply (γ := fun _ => List Bool) fun _ y => encode y).polyTimeWith⟩

theorem efficient_iff {f : ∀ a, X a → Y a} : O.Efficient f ↔ OTime (ext enc X) (fun p => f p.1 p.2) fun _ => O :=
  computes_iff

theorem draws_iff {μ : ∀ a, Law (Y a)} : O.Draws μ ↔ OSample enc μ O := by
  simp only [Draws, OSample, efficient_iff, polyTime_iff_ptime]

/-- An efficient function can be called on computed arguments. -/
theorem Efficient.call {f : ∀ a, X a → Y a} (h : O.Efficient f) ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃n : γ → α⦄ ⦃x : ∀ c, X (n c)⦄
    (hn : PTime e n) (hx : OTime e x fun _ => O) : OTime e (fun c => f (n c) (x c)) fun _ => O :=
  hx.bind (fun c x => f (n c) x) ((efficient_iff.1 h).pull _ (PTree.ext_map hn X))

/-- A sampler can be called on a computed argument. -/
theorem Draws.call {μ : ∀ a, Law (Y a)} (h : O.Draws μ) ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃n : γ → α⦄ (hn : PTime e n) :
    OSample e (fun c => μ (n c)) O :=
  (draws_iff.1 h).pull n hn

/-! ## Sampling to any precision -/

variable {μ : ∀ a, Law (X a)} {ν : ∀ a, Law (Y a)}

theorem samples_unif [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] (h : PUniform enc X) : O.Samples fun a => unif (X a) := by
  obtain ⟨ρ, hρ, close⟩ := PApprox.unif h
  exact ⟨fun p => ρ ⟨p.1, p.2⟩, draws_iff.2 (.of_pSample (hρ.pull (fun p : α × ℕ => ⟨p.1, p.2⟩) PTree.self)),
    fun a k => ⟨close ⟨a, k⟩, fun x _ => mem_support_unif x⟩⟩

theorem Samples.map (h : O.Samples μ) {f : ∀ a, X a → Y a} (hf : O.Efficient f) : O.Samples fun a => (μ a).map (f a) := by
  obtain ⟨ρ, hρ, close⟩ := h
  refine ⟨fun p => (ρ p).map (f p.1), draws_iff.2 ((draws_iff.1 hρ).map _ (hf.call (by ptime) PTime.var.oTime)),
    fun a k => ⟨(close a k).1.map _, fun y mem => ?_⟩⟩
  obtain ⟨x, hx, eq⟩ := Law.mem_support_map.1 mem
  exact Law.mem_support_map.2 ⟨x, (close a k).2 hx, eq⟩

/-- For an independent pair, ask each sampler for one more bit of precision. -/
theorem Samples.prod (h : O.Samples μ) (h' : O.Samples ν) : O.Samples fun a => (μ a).prod (ν a) := by
  obtain ⟨ρ, hρ, close⟩ := h
  obtain ⟨ρ', hρ', close'⟩ := h'
  have finer : PTime enc fun p : α × ℕ => (p.1, p.2 + 1) := by ptime
  refine ⟨fun p => (ρ (p.1, p.2 + 1)).prod (ρ' (p.1, p.2 + 1)), draws_iff.2 ((hρ.call finer).prod (hρ'.call finer)),
    fun a k => ⟨((close a _).1.prod (close' a _).1).mono ?_, fun x mem => ?_⟩⟩
  · rw [pow_succ, ← div_div, add_halves]
  · rw [Law.mem_support_prod] at mem ⊢
    exact ⟨(close a _).2 mem.1, (close' a _).2 mem.2⟩

end Oracle
end OneWayActions
