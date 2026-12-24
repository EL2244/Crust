import Proof.Bytes
import Proof.Derive.Try

/-! # DERIVE on byte strings -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve} [C.Layout]

theorem bytesMixed_onto (k : Consts C) {P : C.Point} (h : P ≠ 0) : ∃ b, fromBytes k.mapMixed b = P := by
  obtain ⟨st, e⟩ := k.mapCore_surj h
  refine ⟨(ofField (unmix st).1 ⟨0, by positivity⟩, ofField (unmix st).2 ⟨0, by positivity⟩), ?_⟩
  rw [fromBytes_ofField, Consts.mapMixed, Prod.mk.eta, mix_unmix, e]

/-- DERIVE. -/
noncomputable def derive (k : Consts C) (b : Input C) : C.Point := fromBytes k.mapMixed (halves b)

theorem derive_onto (k : Consts C) {P : C.Point} (h : P ≠ 0) : ∃ b, derive k b = P := by
  obtain ⟨b, e⟩ := bytesMixed_onto k h
  obtain ⟨b', rfl⟩ := halves_bijective.2 b
  exact ⟨b', e⟩

theorem tv_derive (k : Consts C) : tv (derive k) = tv (fromBytes k.mapMixed) :=
  tv_comp (fromBytes k.mapMixed) halves_bijective

end HashToGroup.Proof
