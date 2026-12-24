import VrfRefine.AsconVrf.Proof.Degree
/-! # The search for a counter -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.transcript
variable {s : Size} {H : Tables s}

theorem xor_low (g i : ℕ) (h : i < 8) : 8 * g ^^^ i = 8 * g + i := Nat.eq_of_testBit_eq fun j => by
  have := Nat.testBit_two_pow_mul_add g (i := 3) h j
  have e := Nat.testBit_two_pow_mul (i := 3) (a := g) (j := j)
  rw [show 2 ^ 3 = 8 from rfl] at this e
  rw [Nat.testBit_xor, this, e]
  by_cases c : j < 3
  · simp [c, not_le.2 c]
  · simp [c, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (n := 2) (i := 3) two_pos (not_lt.1 c))), not_lt.1 c]
variable (H) in
/-- No counter from a to below b is valid. -/
def Barren (h : Dg) (a b : ℕ) : Prop := ∀ j : Fin (2 ^ 32), a ≤ j → j < b → valid (H := H) h j = none
variable (H) in
def Found (h : Dg) (a b : ℕ) : Option (U32 × U128) → Prop
  | some (i, c) => Gives (some c) (valid (H := H) h ⟨i.val, i.hBounds⟩) ∧ Barren H h a i.val
  | none => Barren H h a b
theorem valid_none {h : Dg} {j : Fin (2 ^ 32)} (l : ¬ Cipher.low (ctr H h j) < (PP s).thr) : valid (H := H) h j = none := by
  have : val (tab H) ((Cipher.chain (PP s)).last h j) = none := (val_bind ..).trans (congrArg _ (if_neg l))
  rw [valid, this]; rfl
theorem Barren.trans {h : Dg} {a b c} (x : Barren H h a b) (y : Barren H h b c) : Barren H h a c :=
  fun j l r => if c : j < b then x j l c else y j (not_lt.1 c) r
theorem BLOCKS_val : vrf_primitives.aes.PARALLEL_BLOCKS.val = 8 := by unfold vrf_primitives.aes.PARALLEL_BLOCKS; rfl
variable [Ext] [C : Computes s H]
theorem solve_in_spec (z : Puzzle) {h} (hz : PuzzleIs H z h) (a : U32) (g : ℕ) (ha : a.val = 8 * g) :
    z.solve_in a ⦃ Found H h a.val (a.val + 8) ⦄ := by
  unfold Puzzle.solve_in Puzzle.solve_in_loop0 Puzzle.solve_in_loop1
  have := BLOCKS_val
  have hb : a.val + 8 ≤ 2 ^ 32 := by have := a.hBounds; simp at this; omega
  step as ⟨i, hi⟩
  step with o_eight256 _ _ _ hz.2.2 as ⟨b, hb'⟩
  obtain ⟨-, h2⟩ := of_map_eq hb'
  refine spec_bind (index_loop _ (fun k (x : Bool) => x = false → Barren H h a.val (a.val + k))
    (fun x => x = false → Barren H h a.val (a.val + 8)) _ _ _ (by simp) (fun _ j l r => by simp at r; omega) ?_ ?_) fun any hany => ?_
  · intro k it it' x hk e old
    simp only [Puzzle.solve_in_loop0.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step with passes_spec _ hz.1 as ⟨t, ht⟩
    refine ⟨_, rfl, fun c => ?_⟩
    rw [Bool.or_eq_false_iff] at c
    refine (old c.1).trans fun j l r => valid_none ?_
    have := h2 k.val (by omega)
    rw [hi, show (UScalar.cast .U128 a).val = 8 * g by simp [ha], xor_low _ _ (by omega), ← ha,
      show a.val + k.val = j by omega, ← VrfRefine.AsconVrf.Fn.bang (by simp; omega), ← hy] at this
    rw [ctr, ← this]; simpa [ht] using c.2
  · intro it it' x e old
    simp only [Puzzle.solve_in_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, this ▸ old⟩
  refine loop.spec_decr_nat (fun x => 8 - x.2.2.val) (fun x => (x.1 = false → x.2.1 = none ∧ Barren H h a.val (a.val + 8)) ∧
    x.2.2.val ≤ 8 ∧ Found H h a.val (a.val + x.2.2.val) x.2.1) _ _ _ ?_
    ⟨fun c => ⟨rfl, hany c⟩, by simp, fun j l r => by simp at r; omega⟩
  rintro ⟨x, f, k⟩ ⟨h1, h3, h4⟩
  simp only [Puzzle.solve_in_loop1.body] at h1 h3 h4 ⊢
  split
  · cases f with
    | some f => exact (spec_ok _).2 h4
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨n, hn⟩
      have n8 : n.val = 8 := by rw [hn]; simp [this]
      split
      · step as ⟨j, hj⟩
        refine spec_bind (puzzle_challenge_spec _ hz j) fun o ho => ?_
        cases o with
        | none =>
          step*
          refine ⟨by simp, by scalar_tac, Barren.trans h4 fun m l r => ?_, by scalar_tac⟩
          obtain rfl : m = ⟨j.val, j.hBounds⟩ := Fin.ext (by scalar_tac)
          revert ho; cases valid _ _ <;> simp [Gives]
        | some c =>
          step*
          obtain rfl : j = x := by scalar_tac
          exact ⟨by simp, by scalar_tac, ⟨ho, hj ▸ h4⟩, by scalar_tac⟩
      · exact (spec_ok _).2 (by rwa [show k.val = 8 by scalar_tac] at h4)
  · obtain ⟨rfl, h5⟩ := h1 (by simpa using ‹¬ x = true›)
    exact (spec_ok _).2 h5
theorem Found.some_any {h : Dg} {a b c f} (x : Found H h a b (some f)) : Found H h a c (some f) := x
theorem solve_loop_spec (z : Puzzle) {h} (hz : PuzzleIs H z h) : z.solve_loop none 0#u32 ⦃ Found H h 0 (2 ^ 32) ⦄ := by
  unfold Puzzle.solve_loop
  have := BLOCKS_val
  have G : GROUPS ⦃ r => r.val = 2 ^ 29 ⦄ := by unfold GROUPS; step*
  refine loop.spec_decr_nat (fun x => 2 ^ 29 - x.2.val) (fun x => x.2.val ≤ 2 ^ 29 ∧ Found H h 0 (8 * x.2.val) x.1) _ _ _ ?_
    ⟨by simp, fun j l r => by simp at r⟩
  rintro ⟨f, k⟩ ⟨h1, h2⟩
  simp only [Puzzle.solve_loop.body] at h1 h2 ⊢
  cases f with
  | some f => exact (spec_ok _).2 (Found.some_any h2)
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    refine spec_bind G fun n hn => ?_
    split
    · step as ⟨m, hm⟩
      have m8 : m.val = 8 := by rw [hm]; simp [this]
      step as ⟨a, ha⟩
      refine spec_bind (solve_in_spec z hz a k.val (by rw [ha, m8, mul_comm])) fun f hf => ?_
      step as ⟨k', hk'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ha, m8, mul_comm] at hf
      rcases f with _ | ⟨i, c⟩
      · exact hk' ▸ Barren.trans h2 hf
      · exact ⟨hf.1, Barren.trans h2 hf.2⟩
    · exact (spec_ok _).2 (by rwa [show k.val = 2 ^ 29 by scalar_tac] at h2)
end VrfRefine.AsconVrf
