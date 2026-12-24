import VrfRefine.Primitives.Steps
import Fips204.Witness.Keccak
/-! # Witnesses: the laws of the traits can fail, and hold beyond bits -/
namespace VrfRefine.Primitives.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Fips204.Keccak vrf_primitives

def idlePermute : keccak8.Permute Unit := ⟨ok⟩
def idleBlock : aes.Block U128 := { U128.Insts.Vrf_primitivesAesBlock with last_round := fun s _ => ok s }
def idleLane : ascon.Lane U64 := { Words with add_rotations := fun x _ _ => ok x }
theorem idle_breaks : ¬ Permutes idlePermute ∧ ¬ Rounds idleBlock U128.bv ∧ ¬ Lawful idleLane bitsOf := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := (spec_ok _).1 (h (.repeat 25#usize (.repeat 8#usize 0#u64))) 0
    rw [show state (.repeat 25#usize (.repeat 8#usize 0#u64)) 0 = Vector.replicate 25 0 by decide +kernel] at e
    have := Twin.rep_zero.kf.read 0 (by omega)
    rw [← e] at this
    revert this; decide +kernel
  · have := (spec_ok _).1 (h.last (.from [0#u128] (by simp; scalar_tac)) 0#u128 (by simp))
    revert this; simp only [Slice.from_val]; decide +kernel
  · have := (spec_ok 1#u64).1 (h.turn 1#u64 1#u32 2#u32 (by simp) (by simp))
    have := congrFun this 63
    revert this; decide +kernel

/-- A lane of ring elements. -/
def wires (K : Type) [CommRing K] : ascon.Lane (Vrf.Ascon.Lane K) where
  coremarkerCopyInst := ⟨{ clone := ok }⟩
  from_bits x := ok fun j => if x.bv.getLsbD j.val then 1 else 0
  xor a b := ok (a + b)
  and a b := ok (a * b)
  not a := ok (a + 1)
  add_rotations x a b := ok fun j => x j + x (j + a.val) + x (j + b.val)
theorem wires_lawful (K : Type) [CommRing K] : Lawful (wires K) id :=
  ⟨fun _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 rfl,
    fun _ _ _ _ _ => (spec_ok _).2 rfl⟩

/-- A clone of words that gives zero, which Copy allows. -/
def zeroClone : core.clone.Clone U64 := { clone := fun _ => ok 0#u64 }
theorem zero_clone_breaks (s : ascon.State U64) :
    ascon.State.Insts.CoreCloneClone.clone zeroClone s ⦃ t => t.val = s.val.map fun _ => 0#u64 ⦄ := by
  have h (l : List U64) : List.clone zeroClone.clone l ⦃ k => k.val = l.map fun _ => 0#u64 ⦄ := by
    induction l with
    | nil => simp [List.clone, List.mapM_with_length, pure]
    | cons a l ih =>
      simp [List.clone, List.mapM_with_length, pure, zeroClone] at ih ⊢
      exact spec_bind ih (by simp_all)
  obtain ⟨k, e, hk⟩ := spec_imp_exists (h s.val)
  simp [ascon.State.Insts.CoreCloneClone.clone, core.array.CloneArray.clone, Array.clone, e, hk]

theorem empty_digest : (do let x ← keccak.Xof.shake128; let s ← x.finish; keccak.Stream.read 4#usize s)
    ⦃ y _ => bytes y.val = [0x7f, 0x9c, 0x2b, 0xa4] ⦄ := by
  step*
  have h := fun i (hi : i < 168 * 1) => Twin.G_eq [] 1 i hi
  refine ‹bytes _ = _›.trans (List.ext_getElem (by simp [Refine.Mldsa.read]) fun i h1 h2 => Fin.ext ?_)
  have hi : i < 4 := by simpa using h2
  simp only [Refine.Mldsa.read, List.getElem_ofFn, Nat.zero_add]
  refine (h i (by omega)).trans ?_
  interval_cases i <;> decide +kernel +revert
end VrfRefine.Primitives.Witness
