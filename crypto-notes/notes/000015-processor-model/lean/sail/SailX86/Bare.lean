import SailX86.Witness
/-! # A state without any of the features -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

def bare (s : State) (σ : St) : St := set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (boot s σ) has_adx false) has_bmi1 false) has_bmi2 false) has_avx512f false) has_avx512vl false) has_avx512bw false) has_avx512dq false) has_avx512_ifma false) has_avx512_vbmi2 false) has_avx512_vbmi false) has_avx512_vnni false) has_aesni false) has_vaes false) has_popcnt false) has_gfni false) has_fma false
theorem witness' (s : State) (h : ∀ l ∈ [Loc.cf, Loc.zf, Loc.sf, Loc.of], (s.reg l).toNat < 2) (hm : (s.reg Loc.mxcsr).toNat < 2 ^ 16) : ∃ σ, Rel twoBlocks s σ ∧ ∀ f : Need, ¬ f.holds σ := by
  obtain ⟨σ0, t0⟩ := exists_total
  obtain ⟨σ1, e1, m1⟩ := exists_mem (image s) σ0 0x40402010
  have t1 : Total σ1 := t0.of_regs e1
  have t : Total (bare s σ1) := by
    unfold bare boot; repeat apply Total.set
    exact t1
  have m : (bare s σ1).mem = σ1.mem := by rw [bare, boot]; simp only [mem_set]
  have bit (l) (hl : l ∈ [Loc.cf, Loc.zf, Loc.sf, Loc.of]) : s.reg l = ((s.reg l).setWidth 1).setWidth 64 := by
    have := h l hl; apply BitVec.eq_of_toNat_eq; simp; omega
  refine ⟨bare s σ1, ⟨⟨?_, translates ?_ fun a x y => ?_⟩, ?_, fun va can => ?_, by simp only [bare, boot, getSet]⟩, fun n => ?_⟩
  · constructor <;> first | exact t | (simp only [bare, boot, getSet]; first | done | decide | (apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega))
  · constructor <;> simp only [bare, boot, getSet]
  · rw [m, m1 _ y, image, if_neg (by omega)]
  · constructor <;> simp only [G, K, Z, bare, boot, getSet] <;> first | exact bit _ (by decide) | skip
    · intro n hn; rw [getElem!_pos _ n hn, Vector.getElem_ofFn]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · intro n hn; rw [getElem!_pos _ n hn, Vector.getElem_ofFn]
    · intro n hn l hl; rw [getElem!_pos _ n hn, Vector.getElem_ofFn, slice_lanes hl]
  · obtain ⟨pa, l⟩ := two_can can
    rw [pa, m, m1 _ (by omega), image, if_pos (by omega), Nat.add_sub_cancel_left, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · cases n <;> simp only [Need.holds, bare, boot, getSet] <;> decide

end SailX86
