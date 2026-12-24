import Shared.Complexity.PolyTime.Bits.Space
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Probability.Basic
import Shared.Cryptography.Definitions.Attackers

/-! # Sampling in polynomial time

`PSample` extends the calculus of polynomial time to laws. With the rules below, the tactic `ptime` proves it for an
experiment that is written with `unif`, `law`, `bind`, `map`, `prod` and `pi`. -/

noncomputable section
namespace Cryptography
open Complexity

universe u v
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type} [∀ a, Coded (X a)]
  [∀ a, Coded (Y a)] [∀ a, Coded (ι a)] {Z : ∀ a, X a → Type} [∀ a x, Coded (Z a x)]

/-- Given the code `e a`, one can draw exactly from `μ a` in polynomial time. -/
def PSample (e : α → Tree) {Y : α → Type} [∀ a, Coded (Y a)] (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (r : α → ℕ) (g : ∀ a, Str (r a) → Y a),
    PTime e r ∧ PTime (ext e fun a => Str (r a)) (fun p => g p.1 p.2) ∧ ∀ a, μ a = law (g a)

/-- Distinct coordinates of a uniform table form a uniform table. -/
theorem law_coordinates {I J Ω : Type} [Finite I] [Finite J] [Finite Ω] [Nonempty Ω] {σ : J → I} (h : Function.Injective σ) :
    (law fun (ω : I → Ω) j => ω (σ j)) = unif (J → Ω) := by
  rw [law, unif_pi fun _ : I => Ω, unif_pi fun _ : J => Ω]
  exact Law.pi_map_comp (fun _ => unif Ω) h

namespace PSample
variable {μ : ∀ a, Law (X a)} {ν ν' : ∀ a, Law (Y a)}

theorem congr (h : PSample e ν) (eq : ∀ a, ν' a = ν a) : PSample e ν' := (funext eq : ν' = ν) ▸ h

theorem pull (h : PSample e ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PSample e' fun a => ν (φ a) :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨fun a => r (φ a), fun a => g (φ a), hr.pull φ hφ, hg.pull _ (hφ.ext_map fun a => Str (r a)), fun a => eq (φ a)⟩

@[ptime] protected theorem pure {y : ∀ a, Y a} (h : PTime e y) : PSample e fun a => Law.pure (y a) :=
  ⟨fun _ => 0, fun a _ => y a, .const 0, h.weaken, fun _ => (law_const _).symm⟩

@[ptime] theorem map {f : ∀ a, X a → Y a} (h : PSample e μ) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    PSample e fun a => (μ a).map (f a) :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, fun a ρ => f a (g a ρ), hr, hf.substAlong _ ptree_ext hg, fun a => congrArg (·.map (f a)) (eq a)⟩

section
variable [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] [∀ a, Finite (X a)]

/-- A uniform element of a space of bit strings. -/
@[ptime] protected theorem unif (h : PSpace e X) : PSample e fun a => unif (X a) := by
  obtain ⟨φ, hφ, -⟩ := h.idx.exists_equivFin
  have idx := h.idx
  refine ⟨fun a => Fintype.card (Idx (X a)), fun a ρ => (bitsEquiv (X a)).symm fun i => ρ (φ a i), by ptime,
    .bitsEquiv_symm (h.pull _ ptree_ext) (.lam (idx.pull _ ptree_ext) ?_), fun a => ?_⟩
  · exact PTime.app (fun q : Σ p : Σ a, Str (Fintype.card (Idx (X a))), Idx (X p.1) => q.1.2) _ PTime.var.weaken
      (hφ.weaken.unlam)
  · exact ((law_comp (law_coordinates (φ a).injective) _).trans (law_bijective (bitsEquiv (X a)).symm.bijective)).symm

@[ptime] protected theorem law {f : ∀ a, X a → Y a} (h : PSpace e X) (hf : PTime (ext e X) fun p => f p.1 p.2) :
    PSample e fun a => law (f a) := (PSample.unif h).map hf

end

/-- Over inputs of polynomial length, the number of coins need not depend on the input. -/
theorem common {f : ∀ a x, Law (Z a x)} (h : PSample (ext e X) fun p => f p.1 p.2) (hX : Bounded e X) :
    ∃ (r : α → ℕ) (g : ∀ a x, Str (r a) → Z a x), PTime e r ∧
      PTime (ext (ext e X) fun p => Str (r p.1)) (fun q => g q.1.1 q.1.2 q.2) ∧ ∀ a x, f a x = law (g a x) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨b, hb, le⟩ := hr.pbound.exists_forall_le hX
  obtain ⟨N, hN, le'⟩ := hb.exists_ptime
  have fits (p : Σ a, X a) : r p ≤ N p.1 := (le p).trans (le' _)
  refine ⟨N, fun a x ρ => g ⟨a, x⟩ fun i => ρ (Fin.castLE (fits ⟨a, x⟩) i), hN, ?_,
    fun a x => (eq ⟨a, x⟩).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm⟩
  have cut : PTime (ext (ext e X) fun p => Str (N p.1)) fun q (i : Fin (r q.1)) => q.2 (Fin.castLE (fits q.1) i) := by ptime
  exact hg.pull (fun q : Σ p : Σ a, X a, Str (N p.1) => ⟨q.1, fun i => q.2 (Fin.castLE (fits q.1) i)⟩) (ptree_ext.node cut)

@[ptime] protected theorem bind {f : ∀ a, X a → Law (Y a)} (h : PSample e μ) (hf : PSample (ext e X) fun p => f p.1 p.2) :
    PSample e fun a => (μ a).bind (f a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨r', g', hr', hg', eq'⟩ := common (e := e) (X := fun a => Str (r a)) (f := fun a ρ => f a (g a ρ))
    (hf.pull (fun p : Σ a, Str (r a) => ⟨p.1, g p.1 p.2⟩) (ptree_ext.node hg)) (by ptime)
  refine (PSample.law (e := e) (f := fun a (p : Str (r a) × Str (r' a)) => g' a p.1 p.2) (by ptime) (by ptime)).congr
    fun a => ?_
  simp only [eq, law_bind, eq']
  exact (law_prod fun p : Str (r a) × Str (r' a) => g' a p.1 p.2).symm

@[ptime] theorem prod (h : PSample e μ) (h' : PSample e ν) : PSample e fun a => (μ a).prod (ν a) :=
  h.bind (f := fun a x => (ν a).map fun y => (x, y))
    ((h'.pull _ ptree_ext).map (f := fun p y => (p.2, y)) (PTime.var.weaken.pair .var))

@[ptime] theorem pi [∀ a, Finite (X a)] {f : ∀ a x, Law (Z a x)} (hX : Listed e X)
    (h : PSample (ext e X) fun p => f p.1 p.2) : PSample e fun a => Law.pi (f a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := h.common hX.bounded
  refine (PSample.law (e := e) (f := fun a (ρ : X a → Str (r a)) x => g a x (ρ x)) (by ptime) (by ptime)).congr fun a => ?_
  rw [law_pi_eq_pi (g a), funext (eq a)]

@[ptime] theorem iid [∀ a, Finite (ι a)] (h : PSample e ν) (hι : Listed e ι) : PSample e fun a => (ν a).iid (ι a) :=
  pi (f := fun a _ => ν a) hι (h.pull _ ptree_ext)

@[ptime] protected theorem ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (h : PSample e ν) (h' : PSample e ν') :
    PSample e fun a => if c a then ν a else ν' a := by
  refine ((h.prod h').map (f := fun a p => if c a then p.1 else p.2) (by ptime)).congr fun a => ?_
  split_ifs
  exacts [(Law.prod_map_fst _ _).symm, (Law.prod_map_snd _ _).symm]

/-- Some possible outcome can be computed. -/
theorem exists_ptime (h : PSample e ν) : ∃ y : ∀ a, Y a, PTime e y ∧ ∀ a, y a ∈ (ν a).support := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  exact ⟨fun a => g a fun _ => 0, by ptime, fun a => eq a ▸ (mem_support_law ..).2 ⟨_, rfl⟩⟩

/-- The length of a samplable string can be computed. -/
theorem length {m : α → ℕ} {ν : ∀ a, Law (Str (m a))} (h : PSample e ν) : PTime e m :=
  let ⟨_, hy, _⟩ := h.exists_ptime
  .of_listed_fin hy.listed

end PSample
end Cryptography
