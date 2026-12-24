import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import Foundations.PolyTime.Bits.LinearHash
import Foundations.PolyTime.Machine.Circuit

/-! # The running time of the scheme of an encapsulation

If a family of key encapsulations runs in polynomial time (`Kem.Computed`), then the schemes that are built from it
encrypt and decrypt in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.Cca

open Unif

universe u

variable {α : Type u} {e : α → Unif.Tree} {Ω PK R C K Tag M T : α → Type} [∀ a, Coded (Ω a)] [∀ a, Coded (PK a)]
  [∀ a, Coded (R a)] [∀ a, Coded (C a)]

/-- A family of encapsulations whose algorithms run in polynomial time. -/
structure Kem.Computed [∀ a, Coded (K a)] (e : α → Unif.Tree) (E : ∀ a, Kem (Ω a) (PK a) (R a) (C a) (Tag a) (K a)) :
    Prop where
  key : PTime (ext e Ω) fun p => (E p.1).key p.2
  capsule : PTime (ext e fun a => PK a × R a) fun p => (E p.1).capsule p.2.1 p.2.2
  session : PTime (ext e fun a => PK a × R a) fun p => (E p.1).session p.2.1 p.2.2
  decap : PTime (ext e fun a => Ω a × C a) fun p => (E p.1).decap p.2.1 p.2.2

section System
variable [∀ a, Bits (C a)] [∀ a, Coded (Idx (C a))] [∀ a, Bits (M a)] [∀ a, Coded (M a)] [∀ a, Coded (Idx (M a))]
  [∀ a, AddCommGroup (M a)] [∀ a, LinearBits (M a)] [∀ a, Fintype (T a)] [∀ a, Coded (T a)]
  {E : ∀ a, Kem (Ω a) (PK a) (R a) (C a) (Tag a) (Session (C a) (M a) (T a))} (h : Kem.Computed e E)
  (hC : PSpace e C) (hM : PSpace e M) (hT : Listed e T)
include h hC hM hT

/-- Encryption runs in polynomial time. -/
theorem Kem.Computed.system_enc :
    PTime (ext e fun a => PK a × M a × R a) fun p => (E p.1).system.enc p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨-, capsule, session, -⟩ := h
  have := hC.read
  have := hM.read
  have := hM.pAdd
  unfold Kem.system wrap
  ptime

/-- Decryption runs in polynomial time. -/
theorem Kem.Computed.system_dec :
    PTime (ext e fun a => Ω a × (C a × M a) × (T a → F2)) fun p => (E p.1).system.dec p.2.1 p.2.2 := by
  have := h.decap
  have := hC.read
  have := hM.read
  have := hM.pAdd
  unfold Kem.system unwrap
  ptime

end System

end Pke.Cca
