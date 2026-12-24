import StatisticalDifference.Definitions.Oracles
import Shared.Complexity.Classes.OracleClasses
import Shared.Cryptography.ZeroKnowledge.Circuits

/-!
# Sampling with an oracle

The library's `OTime e f O` says that one machine computes `f a` from the code `e a` in polynomial time, with the oracle `O a`.
`OSample` says the same of drawing from a distribution. The oracle may depend on a part of `a` that the code does not show, and
then the machine treats that part as a black box.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

variable {ι ι' Q A : Type} [Coded Q] [Coded A] {e : ι → Tree} {e' : ι' → Tree} {O : ι → Q → A} {X Y : ι → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)}

/-- A table can be filled in entry by entry. -/
theorem otime_table [∀ a, Finite (X a)] {Z : ∀ a, X a → Type} [∀ a x, Coded (Z a x)] {f : ∀ a x, Z a x} (hX : Listed e X)
    (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OTime e f O :=
  OTime.map (f := fun a x => (⟨x, f a x⟩ : Σ x, Z a x)) (PTime.allOf hX) (hf.apply fun p y => (⟨p.2, y⟩ : Σ x, Z p.1 x))

/-- Given the code `e a` and the oracle `O a`, one can draw exactly from `μ a` in polynomial time. -/
def OSample (e : ι → Tree) {Y : ι → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) (O : ι → Q → A) : Prop :=
  ∃ (r : ι → ℕ) (g : ∀ a, Str (r a) → Y a),
    PTime e r ∧ (OTime (ext e fun a => Str (r a)) (fun p => g p.1 p.2) fun p => O p.1) ∧ ∀ a, μ a = law (g a)

namespace OSample

theorem congr (h : OSample e ν O) (eq : ∀ a, ν' a = ν a) : OSample e ν' O := (funext eq : ν' = ν) ▸ h

/-- The oracle need not be used. -/
theorem of_psample (h : PSample e ν) : OSample e ν O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, g, hr, hg.oTime, eq⟩

theorem pull (h : OSample e ν O) (u : ι' → ι) (hu : PTree e' fun a => e (u a)) :
    OSample e' (fun a => ν (u a)) fun a => O (u a) :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨fun a => r (u a), fun a => g (u a), hr.pull u hu,
    hg.pull (fun p : Σ a, Str (r (u a)) => ⟨u p.1, p.2⟩) (hu.ext_map fun a => Str (r a)), fun a => eq (u a)⟩

/-- The sample is processed with the oracle. -/
theorem map_otime (h : OSample e μ O) (f : ∀ a, X a → Y a) (hf : OTime (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    OSample e (fun a => (μ a).map (f a)) O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, fun a ρ => f a (g a ρ), hr,
    hg.bind (fun p => f p.1) (hf.pull (fun q : Σ p : Σ a, Str (r a), X p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map X)),
    fun a => congrArg (·.map (f a)) (eq a)⟩

/-- The sample is processed without the oracle. -/
theorem map (h : OSample e μ O) (f : ∀ a, X a → Y a) (hf : PTime (ext e X) fun p => f p.1 p.2 := by ptime) :
    OSample e (fun a => (μ a).map (f a)) O := h.map_otime f hf.oTime

/-- The sampler works with any number of coins that is large enough. -/
theorem more_coins (h : OSample e ν O) : ∃ r : ι → ℕ, PBound e r ∧ ∀ N : ι → ℕ, (∀ a, r a ≤ N a) → ∃ g : ∀ a, Str (N a) → Y a,
    (OTime (ext e fun a => Str (N a)) (fun p => g p.1 p.2) fun p => O p.1) ∧ ∀ a, ν a = law (g a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  refine ⟨r, hr.pbound, fun N enough => ⟨fun a ρ => g a fun i => ρ (Fin.castLE (enough a) i), ?_,
    fun a => (eq a).trans (law_comp (law_coordinates (Fin.castLE_injective (enough a))) _).symm⟩⟩
  have cut : PTime (ext e fun a => Str (N a)) fun p (i : Fin (r p.1)) => p.2 (Fin.castLE (enough p.1) i) := by ptime
  exact hg.pull (fun p : Σ a, Str (N a) => ⟨p.1, fun i => p.2 (Fin.castLE (enough p.1) i)⟩) (ptree_ext.node cut)

/-- The code may itself be computed with the oracle. The sampler then tosses as many coins as it could possibly need. -/
theorem of_oracle_code {code : ι → Tree} (h : OSample code ν O) (compute : OTree e code O) : OSample e ν O := by
  obtain ⟨r, hr, sampler⟩ := h.more_coins
  obtain ⟨N, hN, enough⟩ := (hr.pull_of_size id compute.size).exists_ptime
  obtain ⟨g, hg, eq⟩ := sampler N enough
  have first : OTree (ext e fun a => Str (N a)) (ext code fun a => Str (N a)) fun p => O p.1 :=
    OTime.pair (OTime.pull (f := code) compute Sigma.fst ptree_ext) PTime.var.oTime
  exact ⟨N, g, hN, first.comp hg, eq⟩

theorem prod (h : OSample e μ O) (h' : OSample e ν O) : OSample e (fun a => (μ a).prod (ν a)) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨r', g', hr', hg', eq'⟩ := h'
  let c := ext e fun a => Str (r a) × Str (r' a)
  refine ((of_psample ((PSample.unif (.cube hr)).prod (.unif (.cube hr')))).map_otime (fun a ρ => (g a ρ.1, g' a ρ.2))
    ((hg.pull (e' := c) (fun p => ⟨p.1, p.2.1⟩) (ptree_ext.node PTime.var.fst)).pair
      (hg'.pull (e' := c) (fun p => ⟨p.1, p.2.2⟩) (ptree_ext.node PTime.var.snd)))).congr fun a => ?_
  rw [eq, eq']
  rfl

theorem pi [∀ a, Finite (X a)] {f : ∀ a, X a → Law (Y a)} (hX : Listed e X)
    (h : OSample (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OSample e (fun a => Law.pi (f a)) O := by
  obtain ⟨r, hr, sampler⟩ := h.more_coins
  obtain ⟨b, hb, le⟩ := hr.exists_forall_le hX.bounded
  obtain ⟨N, hN, enough⟩ := hb.exists_ptime
  obtain ⟨g, hg, eq⟩ := sampler (fun p => N p.1) fun p => (le p).trans (enough p.1)
  have coins : PSample e fun a => unif (X a → Str (N a)) := .unif (by ptime)
  let code := ext (ext e fun a => X a → Str (N a)) fun p => X p.1
  have own : PTime code fun q => q.1.2 q.2 := by unfold code; ptime
  have arguments : PTree code fun q => .node (.node (e q.1.1) (enc q.2)) (enc (q.1.2 q.2)) :=
    (PTree.self.fst.fst.node PTree.self.snd).node own
  have table : OTime (ext e fun a => X a → Str (N a)) (fun p x => g ⟨p.1, x⟩ (p.2 x)) fun p => O p.1 :=
    otime_table (hX.pull Sigma.fst ptree_ext)
      (hg.pull (fun q : Σ p : Σ a, X a → Str (N a), X p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2 q.2⟩) arguments :)
  refine ((of_psample coins).map_otime (fun a ρ x => g ⟨a, x⟩ (ρ x)) table).congr fun a => ?_
  exact (congrArg Law.pi (funext fun x => eq ⟨a, x⟩)).trans (law_pi_eq_pi fun x => g ⟨a, x⟩).symm

/-- If the first step has few outcomes, draw the second step for all of them in advance. -/
theorem bind [∀ a, Finite (X a)] {f : ∀ a, X a → Law (Y a)} (h : OSample e μ O) (hX : Listed e X)
    (hf : OSample (ext e X) (fun p => f p.1 p.2) fun p => O p.1) : OSample e (fun a => (μ a).bind (f a)) O :=
  ((h.prod (pi hX hf)).map fun _ p => p.2 p.1).congr fun a =>
    Law.ext' fun ψ => (μ a).ex_congr fun x => (Law.ex_pi_apply (f a) x ψ).symm

theorem ite {c : ι → Prop} [DecidablePred c] (hc : PDec e c) (h : OSample e ν O) (h' : OSample e ν' O) :
    OSample e (fun a => if c a then ν a else ν' a) O :=
  ((h.prod h').map fun a p => if c a then p.1 else p.2).congr fun a => by
    split_ifs
    exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

/-- A few distributions can all be drawn from the same number of coins. -/
theorem common [∀ a, Finite (X a)] {f : ∀ a, X a → Law (Y a)} (hX : Listed e X)
    (h : OSample (ext e X) (fun p => f p.1 p.2) fun p => O p.1) :
    ∃ (r : ι → ℕ) (g : ∀ a, X a → Str (r a) → Y a), PTime e r ∧
      (OTime (ext e fun a => Str (r a)) (fun p x => g p.1 x p.2) fun p => O p.1) ∧ ∀ a x, f a x = law (g a x) :=
  let ⟨r, g, hr, hg, eq⟩ := pi hX h
  ⟨r, fun a x ρ => g a ρ x, hr, hg, fun a x =>
    Law.ext' fun ψ => (Law.ex_pi_apply (f a) x ψ).symm.trans (congrArg (Law.ex · fun y => ψ (y x)) (eq a))⟩

/-- The outcomes have polynomial length. -/
theorem exists_codeLength_le (h : OSample e ν O) : ∃ m : ι → ℕ, PTime e m ∧ ∀ a, ∀ y ∈ (ν a).support, codeLength y ≤ m a := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := PBound.exists_forall_le hg.size (PSpace.cube hr).bounded
  obtain ⟨m, hm, le'⟩ := hb.exists_ptime
  refine ⟨m, hm, fun a y hy => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 (eq a ▸ hy)
  exact (codeLength_eq _).trans_le ((le ⟨a, ρ⟩).trans (le' a))

/-- Two distributions can be written as strings of one length. This changes neither their distance nor their entropies. -/
theorem exists_strings (h : OSample e ν O) (h' : OSample e ν' O) :
    ∃ (m : ι → ℕ) (D : ∀ a, F2 → Law (Str (m a))), PTime e m ∧
      (OSample (ext e fun _ => F2) (fun p => D p.1 p.2) fun p => O p.1) ∧
      ∀ a, statDist (D a 0) (D a 1) = statDist (ν a) (ν' a) ∧
        (D a 0).entropy - (D a 1).entropy = (ν a).entropy - (ν' a).entropy := by
  obtain ⟨m, hm, short⟩ := h.exists_codeLength_le
  obtain ⟨m', hm', short'⟩ := h'.exists_codeLength_le
  replace short a y hy := (short a y hy).trans (Nat.le_add_right _ (m' a))
  replace short' a y hy := (short' a y hy).trans (Nat.le_add_left _ (m a))
  refine ⟨fun a => m a + m' a, fun a b => (if b = 0 then ν a else ν' a).map (paddedCode _), hm.addNat hm', ?_, fun a => ?_⟩
  · exact (ite (e := ext e fun _ => F2) (.eq .var (.const 0)) (h.pull Sigma.fst ptree_ext) (h'.pull Sigma.fst ptree_ext)).map
      (fun p => paddedCode (m p.1 + m' p.1)) (by unfold paddedCode; ptime)
  simp only [one_ne_zero, ite_true, ite_false]
  rw [(ν a).entropy_map_of_injOn fun y h y' h' => paddedCode_inj (short a y h) (short a y' h'),
    (ν' a).entropy_map_of_injOn fun y h y' h' => paddedCode_inj (short' a y h) (short' a y' h')]
  exact ⟨statDist_map_of_injective_on (short a) (short' a) fun _ _ => paddedCode_inj, rfl⟩

end OSample

/-! ## The definitions, in these terms -/

variable [Coded ι] {O : Oracle}

theorem computedWith_iff {f : ∀ x, Y x} : ComputedWith O f ↔ OTime enc f fun _ => O :=
  ⟨fun h => OTree.comp (PolyTimeWith.oTime h) (PTime.of_encode (e := fun x => enc (encode (f x))) (f := f) PTree.self).oTime,
    fun h => (h.apply (fun _ y => encode y) PTime.var.encode).polyTimeWith⟩

theorem samplableWith_iff : SamplableWith O ν ↔ OSample enc ν fun _ => O := by
  refine ⟨fun ⟨r, g, hr, hg, eq⟩ => ?_, fun ⟨r, g, hr, hg, eq⟩ => ⟨r, g, computedWith_iff.2 hr.oTime, computedWith_iff.2 hg, eq⟩⟩
  have known : PTree (fun x => enc (x, r x)) fun x => enc x := PTree.self.fst
  exact .of_oracle_code (code := fun x => enc (x, r x))
    ⟨r, g, PTree.self.snd, (computedWith_iff.1 hg).pull id (known.ext_map (φ := id) fun x => Str (r x)), eq⟩
    (OTree.keep (computedWith_iff.1 hr))

end StatisticalDifference
