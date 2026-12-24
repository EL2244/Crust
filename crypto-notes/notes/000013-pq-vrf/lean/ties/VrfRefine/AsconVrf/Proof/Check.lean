import VrfRefine.AsconVrf.Proof.Verify
/-! # Decoding and verifying -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean

theorem verifies : Verifies := fun p H _ k x b => by
  rw [val_model_verify, check]
  obtain ⟨r, e, h⟩ := spec_imp_exists (parses p b)
  rcases r with π | _ | _ | _
  · obtain ⟨h1, h2, h3, h4⟩ := wf_of_parsed e
    obtain ⟨v, e', h5⟩ := spec_imp_exists (verify_spec (H := H) k x π h1 h4)
    rw [e, bind_tc_ok, h3, Option.bind_some]
    simp only [e', bind_tc_ok]
    split_ifs at h5 ⊢
    · obtain ⟨y, rfl, h6⟩ := h5; exact congrArg (ok ∘ some) h6
    · rw [h5]
  · rw [e, bind_tc_ok, decode, if_neg fun c => h.2.2 (UScalar.eq_of_val_eq (by rw [h.1, h.2.1, ← c.1]; simp [text]))]; rfl
  · rw [e, bind_tc_ok]
    cases c : decode (size p) (Slice U8) (text b) with
    | none => rfl
    | some d =>
      rw [Option.bind_some, if_neg fun a => ?_]
      exact (valid_iff.1 ((val_verify ..).1 a)).2 (h.2 d c)
  · exact h.elim
theorem refuses : Refuses := fun p H _ => ⟨encoded_len_spec rfl, fun k x b π e e1 e2 => by
  obtain ⟨h1, -, -, h4⟩ := wf_of_parsed e1
  have := verify_spec (H := H) k x π h1 h4
  rw [e2, spec_ok] at this
  split_ifs at this
  · obtain ⟨_, c, -⟩ := this; cases c
  · cases this; rfl⟩
end VrfRefine.AsconVrf
