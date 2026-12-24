import VrfRefine.RotatableHash.Main
import Fips204.Witness.Keccak
/-! # Known answers, and altered calls that fail the claim -/
namespace VrfRefine.RotatableHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow rotatable_hash Vrf.Transparency.Bytes Vrf.Math
open Rust (bytes nats byte nextOf Span index_loop)
open Common (Bytes)
open Rotatable
open Refine.Mldsa (read)

/-- The texts that Python prints. -/
theorem texts :
    (Pt.inner 7 [8]).text = .inr (ascii "('inner', 7, (8,))") ∧ (Pt.third 10 [0, 3]).text = .inr (ascii "(3, 10, [0, 257])") ∧
    (Pt.input (ascii "o'brien")).text = .inr (ascii "('directory', b\"o'brien\")") ∧
    (Pt.input [39, 34, 92, 10, 127]).text = .inr (ascii "('directory', b'\\'\"\\\\\\n\\x7f')") := by
  refine ⟨congrArg Sum.inr ?_, congrArg Sum.inr ?_, congrArg Sum.inr ?_, congrArg Sum.inr ?_⟩ <;> decide +kernel
/-- The first 128 bits at z, by a computation on numbers. -/
noncomputable def head (z : Pt) : ℕ := z.text.elim (Fips204.Twin.gN · 1) (Fips204.Twin.hN · 1) % 2 ^ 128
theorem out_head {cap : ℕ} (h : 128 ≤ cap) (z : Pt) : out (shake cap) z 0 128 = head z := by
  rw [show out _ _ 0 128 = _ from out_shake z 0 16 h, head, ← number_le 16]
  congr 1
  refine List.ext_getElem (by simp [read_length]) fun i h _ => Fin.ext ?_
  have h : i < 16 := by simpa [read_length] using h
  simp only [Refine.Mldsa.read, le, List.getElem_ofFn, List.getElem_map, List.getElem_range, Nat.zero_add, stream,
    Fips204.Keccak.shake128_form, Fips204.Keccak.shake256_form]
  cases z.text <;> exact Fips204.Twin.sponge_eq _ (by omega) _ (by decide) _ 1 i (by omega)
/-- The answers of Python's hashlib. -/
theorem answers : out (shake 384) (.seed 0) 0 128 = 122953090775411875064276506442135345907 ∧
    out (shake 384) (.input (ascii "o'brien")) 0 128 = 79102145302732486877174842847702362038 ∧
    out (shake 384) (.last 5 6) 0 128 = 63624363613048637052628817085795183923 ∧
    out (shake 384) (.rows []) 0 128 = 83102822006663782948996044301477321855 := by
  simp only [out_head (show 128 ≤ 384 by omega)]; decide +kernel
/-- The weight of a constraint, taken from the matrix of the line check. -/
theorem name_matters : ¬ Computes { crate with hash_weight := fun h i => hash.line h 0#usize i } (shake 384) := fun c => by
  let d : Array U8 32#usize := .repeat _ 0#u8
  obtain ⟨y, e, h⟩ := spec_imp_exists (line le_rfl d 0#usize 0#usize)
  have h' : hash.line d 0#usize 0#usize ⦃ _ ⦄ := c.weight d 0#usize
  rw [e, spec_ok, h, out_head (by omega), out_head (by omega), show dig d = 0 by decide +kernel] at h'
  revert h'; decide +kernel
end VrfRefine.RotatableHash
