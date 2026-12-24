import SailX86.BlocksBase
import SailX86.PBase
/-! # Aligned moves and duplication by EVEX -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

set_option hygiene false in
macro "dup_cases" : tactic => `(tactic| (
  id_open
  rcases hn with rfl | rfl | rfl <;> simp (disch := omega) only [id_range, Sail.BitVec.length, List.range, List.range.loop, List.foldl, sail_simp, seval]
  all_goals
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    repeat' rcases this with rfl | this
    all_goals first | omega | slices))
theorem sldup_eq {n j : Nat} (s : BitVec n) (hn : n = 128 ∨ n = 256 ∨ n = 512) (h : j < n / 32) : (avx_movsldup (vl := n) s).extractLsb' (j * 32) 32 = s.extractLsb' (j / 2 * 2 * 32) 32 := by
  unfold avx_movsldup; dup_cases
theorem shdup_eq {n j : Nat} (s : BitVec n) (hn : n = 128 ∨ n = 256 ∨ n = 512) (h : j < n / 32) : (avx_movshdup (vl := n) s).extractLsb' (j * 32) 32 = s.extractLsb' ((j / 2 * 2 + 1) * 32) 32 := by
  unfold avx_movshdup; dup_cases
theorem ddup_eq {n j : Nat} (s : BitVec n) (hn : n = 128 ∨ n = 256 ∨ n = 512) (h : j < n / 64) : (avx_movddup (vl := n) s).extractLsb' (j * 64) 64 = s.extractLsb' (j / 2 * 2 * 64) 64 := by
  unfold avx_movddup; dup_cases
theorem mv_low' {d : Nat} {e : E} {z : BitVec 512} {zs} (R : Regs reg τ) (hd : d < 32) (hs : zs = get τ ZMM) (hz : z = (e.eval sym nx r ld).setWidth 512) :
    Regs (setAll reg ((Vec.setLanes d 1 fun _ => e).map fun p => (p.1, p.2.eval sym nx r ld))) (set τ ZMM (vectorUpdate zs d z)) := by
  have := mv_low R hd hz; unfold setZ at this; exact hs ▸ this
theorem evexCopies_ok : ∀ r ∈ evexCopies, r.Sound := by
  rows [evexCopies]
  · e_open
    all_goals by_mask
    all_goals (e_run [Vec.move, hw] []; post_plain; (first | (have := na; masked_write) | unmasked 32); elems [hr])
  · e_open; all_goals (e_run [Vec.move] []; post_plain; masked_write; elems [hr])
  · e_open; all_goals (e_run [Vec.move] []; store_words)
  · e_open
    e_run [Vec.movScalar, List.range, List.range.loop, List.map] []
    post_store
    · exact bytes_one (by omega) (by val_simp [ours, Vec.pack, mv_z0 hr (reg5_lt ..)])
    · sail_inv
  · e_open; all_goals (e_run [] []; post_plain; masked_write; rw [sldup_eq _ (by omega) hj]; elems [hr])
  · e_open; all_goals (e_run [] []; post_plain; masked_write; rw [shdup_eq _ (by omega) hj]; elems [hr])
  · e_open
    e_run [Vec.movScalar, Vec.scalar] []
    post_plain
    refine mv_low' (by sail_inv) (reg5_lt ..) (by simp only [sail_simp]) ?_
    simp (disch := omega) only [ours, slice_zero, mv_twice, BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le, seval]
  · e_open; all_goals (e_run [lane_is] []; post_plain; masked_write; rw [ddup_eq _ (by omega) hj]; each_j)

end SailX86
