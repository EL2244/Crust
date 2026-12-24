import NoAdvice.Shifts.LaneBoards
import NoAdvice.Tools.Glue
import NoAdvice.Tools.Open
import NoAdvice.Tools.Share

/-! # The five tools of the noise factors

The noise factors use one opening, three copies and one sharing. All five are built from pads and rows, with codes and
names that are computed, so all five are secure against algorithms. This is Proposition 19.2(d). -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

variable {α : Type} {e : α → Unif.Tree} {X Nd : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] [∀ a, Coded (Nd a)] [∀ a, Fintype (Nd a)] {C : α → Codes} [∀ a, (C a).IsCoded]
  {g : ∀ a, Lane.Geo (X a)} [∀ a, (g a).IsCoded] {σ : ∀ a, System (Nd a) (C a) (X a)} {κ : ∀ a, Lane.Coding (g a) (σ a)}
  [∀ a, (κ a).IsCoded] [HasInput α] {idx : α → ℕ} (h : UCoding e κ) (cuts : UCuts e κ)
  (full : PadsOn e (fun a => (κ a).full) idx) (upper : PadsOn e (fun a => (κ a).upper) idx)
include h

include cuts full in
/-- The opening of the cells is glued from one opening along words for each sort. -/
theorem secure_opening : SecureOpen e fun a => (κ a).setting.opening := by
  have ⟨geo, sys, _, _, steps, _, sort, _, rename, _, _, bits, home, _, _⟩ := h
  obtain ⟨_, -, _, -, -⟩ := cuts
  have := h.full
  have each : SecureOpen (ext e fun a => (κ a).Sr) fun p => ((κ p.1).chain p.2).opening (κ p.1).bits := by
    refine secure_renaming (ρ := fun p : Σ a, (κ a).Sr => (κ p.1).chain p.2) (full.pull .fst)
      ⟨steps.pull _ ptree_ext, ?_, ?_, ?_, ?_, fun i => ?_⟩ bits.weaken.unlam <;>
    dsimp only [Lane.Coding.chain, Code.target, Lane.Coding.padName, Lane.Coding.forget] <;> ptime
  exact (SecureOpen.glue (ο := fun a s => ((κ a).chain s).opening (κ a).bits) each (fun _ _ => .refl _) (by ptime)
    (.lam (by ptime) .var) :)

include cuts full in
/-- The first copy moves the product of each unknown term to the name of its target. -/
theorem secure_norm : SecureCopy e fun a => (κ a).setting.norm := by
  have ⟨geo, sys, _, _, _, _, sort, _, _, scratch, _, _, _, name, _⟩ := h
  obtain ⟨_, _, -, -, -⟩ := cuts
  refine secure_plan full h.debts (π := fun a => (κ a).norm) ⟨?_, ?_, ?_, ?_⟩ <;>
  dsimp only [Lane.Coding.norm, Code.target, Lane.Coding.padName, Lane.Coding.forget] <;> ptime

include cuts upper in
/-- The second copy moves the product of each edge of a program to its helper frame. -/
theorem secure_second : SecureCopy e fun a => (κ a).setting.second := by
  have := h.geo; have := h.name
  obtain ⟨_, -, -, _, marks⟩ := cuts
  have := marks 0; have := marks 1; have := marks 2
  refine secure_plan upper (uPairs_second h) (π := fun a => (κ a).second) ⟨?_, ?_, ?_, ?_⟩ <;>
  dsimp only [Lane.Coding.second, Lane.Coding.padName, Lane.Coding.forget] <;> ptime

include cuts upper in
/-- The third copy does the same for the products of the sharing. -/
theorem secure_third : SecureCopy e fun a => (κ a).setting.third := by
  have := h.geo
  obtain ⟨_, -, -, _, marks⟩ := cuts
  have := marks 0; have := marks 1; have := marks 2
  have org : PTime (ext e fun a => (κ a).setting.share.J) fun p => (κ p.1).share.org p.2 :=
    (ptime_products h).unlam.fst.subtypeVal
  have sort : PTree (ext e fun a => Σ s, ((κ a).listed s).J) fun p => ext e (fun a => (κ a).Sr) ⟨p.1, p.2.1⟩ :=
    ptree_ext.node (PTime.sigmaFst .var)
  have name : PTime (ext e fun a => (κ a).setting.share.J) fun p => (κ p.1).third.org p.2 :=
    (h.listed.pull _ sort).nameJ.toName (h.fall.pull _ sort).area ((h.fall.pull _ sort).tag.app _ _ (.const false))
      PTree.self.snd.snd
  refine secure_plan upper (uPairs_sides h) (π := fun a => (κ a).third) ⟨?_, ?_, ?_, ?_⟩ <;>
  dsimp only [Lane.Coding.third, Lane.Coding.forget] at name ⊢ <;> ptime

/-- The sharing is glued from one sharing for each sort. These have a constant number of stages. -/
theorem secure_laneShare (hZ : Unif.Listed e fun a => X a → F2)
    (laws : FallLaws (ext e fun a => (κ a).Sr) (fun p => (κ p.1).fall p.2) fun p => idx p.1) :
    SecureShare e fun a => (κ a).setting.share := by
  have sorts : PTime e fun a (u : (g a).Prim) => (κ a).sort ((g a).lane (.inr u)) := by
    have := h.geo; have := h.sort; ptime
  have pairs := uPairs_class (uPairs_prims h) sorts
  have comp := h.comp.pull _ (ptree_ext (ι := fun a => (κ a).Sr))
  obtain ⟨b, stages⟩ := h.stages
  have each (n : α → ℕ) (eq : n = fun _ => b) : SecureShare (ext e fun a => (κ a).Sr) fun p =>
      (((κ p.1).fall p.2).fall (P := (κ p.1).prims.restrict (fun u => (κ p.1).sort ((g p.1).lane (.inr u))) p.2)
        (n p.1) ⟨(κ p.1).comp.subtype _, (κ p.1).comp.subtype _⟩ fun _ => ()).toShare := by
    subst eq
    exact secure_fall b h.fall (laws.full h.fall)
      (fun b' _ => (laws.tools .refl _ (by have := h.fall; ptime) fun p => ((κ p.1).fall p.2).Λ.dep_le _).2)
      (fun b' _ p => laws.few p _ (((κ p.1).fall p.2).Λ.dep_le _)) pairs comp.subtype comp.subtype (.const Unit)
      (.lam pairs.origins (.const ()))
  exact SecureShare.glue (σ := fun a s => ((κ a).listed s).toShare) (each _ (funext stages)) hZ (uPairs_prims h)
    h.sorts sorts h.listed.letters h.listed.org h.listed.side

end NoAdvice.Shifts
