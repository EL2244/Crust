import Tanner.Definitions
import Shared.Algebra.Codes.ReedSolomon

/-! # First properties of hypergraphs and their codes -/

namespace Tanner
open LinearCode

variable {F Ω G : Type} {s : ℕ}

@[simp] theorem Hypergraph.ofAction_line [Group G] [MulAction Gᵐᵒᵖ Ω] (u : Fin s → F → G) (i : Fin s) (ω : Ω) (t : F) :
    (ofAction u Ω).line i ω t = MulOpposite.op (u i t) • ω := rfl

variable [Field F]

theorem mem_tannerCode {V T : Type} {around : V → T → Ω} {C : V → LinearCode F T} {f : Ω → F} :
    f ∈ tannerCode around C ↔ ∀ v, (fun t => f (around v t)) ∈ C v := Iff.rfl

/-- A product of codes is spanned by the coordinatewise products of one word from each. -/
theorem prod_eq_span {ι : Type} [Fintype ι] (C : ι → LinearCode F Ω) :
    ∏ p, C p = Submodule.span F {g | ∃ f : ι → Ω → F, (∀ p, f p ∈ C p) ∧ g = fun ω => ∏ p, f p ω} := by
  rw [← Finset.prod_congr rfl fun p _ => (C p).span_eq, Submodule.prod_span]
  exact congrArg _ (Set.ext fun g => by simp [Set.mem_fintype_prod, Finset.prod_fn, eq_comm])

namespace Hypergraph
variable {H : Hypergraph F s Ω}

theorem mem_code {d : Fin s → ℕ} {f : Ω → F} :
    f ∈ H.code d ↔ ∀ i ω, (fun t => f (H.line i ω t)) ∈ reedSolomon id (d i + 1) :=
  mem_tannerCode.trans Prod.forall

theorem code_mono {d d' : Fin s → ℕ} (h : ∀ i, d i ≤ d' i) : H.code d ≤ H.code d' := fun _ hf =>
  mem_code.2 fun i ω => reedSolomon_mono (Nat.succ_le_succ (h i)) (mem_code.1 hf i ω)

/-- Codewords can be multiplied, and their degrees add. -/
theorem mul_mem_code {d d' : Fin s → ℕ} {f g : Ω → F} (hf : f ∈ H.code d) (hg : g ∈ H.code d') :
    f * g ∈ H.code (d + d') :=
  mem_code.2 fun i ω => mul_mem_reedSolomon (k := d i) (l := d' i + 1) (mem_code.1 hf i ω) (mem_code.1 hg i ω)

@[simp] theorem cover_line (i : Fin s) (e : Ω × (Fin s → F)) (t : F) :
    H.cover.line i e t = (H.line i e.1 t, e.2 + Pi.single i t) := rfl

/-- The steps in each part are an action of the additive group of `F`. All our hypergraphs have this property. -/
structure IsAdditive (H : Hypergraph F s Ω) : Prop where
  zero : ∀ i ω, H.line i ω 0 = ω
  add : ∀ i ω t t', H.line i (H.line i ω t) t' = H.line i ω (t + t')

theorem isAdditive_ofAction [Group G] [MulAction Gᵐᵒᵖ Ω] {u : Fin s → F → G}
    (hu : ∀ i t t', u i (t + t') = u i t * u i t') : (ofAction u Ω).IsAdditive where
  zero i ω := by
    have : u i 0 = 1 := by simpa using hu i 0 0
    simp [this]
  add i ω t t' := by simp [hu, mul_smul]

namespace IsAdditive
variable (hH : H.IsAdditive)
include hH

theorem cover : H.cover.IsAdditive where
  zero i e := by simp [hH.zero]
  add i e t t' := by simp [hH.add, Pi.single_add, add_assoc]

theorem component (ω₀ : Ω) : (H.component ω₀).IsAdditive where
  zero i ω := Subtype.ext (hH.zero i ω)
  add i ω t t' := Subtype.ext (hH.add i ω t t')

theorem line_neg (i : Fin s) (ω : Ω) (t : F) : H.line i (H.line i ω t) (-t) = ω := by
  rw [hH.add, add_neg_cancel, hH.zero]

/-- All the edges on a line have the same vertex. -/
theorem vertex_line (i : Fin s) (ω : Ω) (t : F) : H.vertex i (H.line i ω t) = H.vertex i ω := by
  refine congrArg (Prod.mk i) (Set.ext fun ω' => ⟨?_, ?_⟩) <;> rintro ⟨t', rfl⟩
  · exact ⟨t + t', (hH.add ..).symm⟩
  · exact ⟨t' - t, by rw [hH.add, add_sub_cancel]⟩

theorem vertex_eq_iff {i j : Fin s} {ω ω' : Ω} :
    H.vertex i ω = H.vertex j ω' ↔ i = j ∧ ∃ t, H.line i ω t = ω' := by
  refine ⟨fun h => ⟨congrArg Prod.fst h, ?_⟩, ?_⟩
  · show ω' ∈ (H.vertex i ω).2
    exact h ▸ ⟨0, hH.zero j ω'⟩
  · rintro ⟨rfl, t, rfl⟩
    exact (hH.vertex_line i ω t).symm

end IsAdditive

end Hypergraph

end Tanner
