import SailX86.State
/-! # Memory, fetch and registers under the settings -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
attribute [sail_simp] zero_extend sign_extend zeros Sail.shiftl Sail.shiftr CS SS DS ES FS GS RSP RAX RCX RDX BitVec.add_zero BitVec.zero_add
@[sail_simp] theorem ones_eq : ones (n := n) = BitVec.allOnes n := by simp [ones, sail_ones]
@[sail_simp] theorem compl_eq (x : BitVec n) : Complement.complement x = ~~~x := rfl
@[sail_simp] theorem ofInt_nat (k : Nat) : BitVec.ofInt 64 k = BitVec.ofNat 64 k := BitVec.ofInt_natCast ..
@[sail_simp] theorem mask_eq (x : BitVec k) : sail_mask n x = x.setWidth n := by unfold sail_mask; split <;> rfl
theorem setWidth_ofInt (i : Int) (h : k ≤ n) : (BitVec.ofInt n i).setWidth k = BitVec.ofInt k i := by
  apply BitVec.eq_of_toNat_eq
  have p (m : Nat) : (0 : Int) ≤ i % ((2 ^ m : Nat) : Int) := Int.emod_nonneg _ (Int.natCast_ne_zero.2 (Nat.ne_of_gt (Nat.two_pow_pos m)))
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt, ← Int.natCast_inj, Int.natCast_emod, Int.toNat_of_nonneg (p _), Int.toNat_of_nonneg (p _)]
  exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 h))
theorem getLsbD_ofInt (i : Int) (h : j < k) (h' : j < n) : (BitVec.ofInt n i).getLsbD j = (BitVec.ofInt k i).getLsbD j := by
  rcases Nat.le_total k n with l | l
  · rw [← setWidth_ofInt i l]; simp [h]
  · rw [← setWidth_ofInt i l]; simp [h']

@[sail_spec] theorem note_spec (h : Cfg σ) : note_data_access a n w σ = .ok () σ := WP.eq (by sail_run [h.dr7]; sail_rfl)
@[sail_spec] theorem segBase_spec (h : Cfg σ) (e : s ≠ 4 ∧ s ≠ 5) : get_seg_base s σ = .ok 0#64 σ := WP.eq (by sail_run [h.long, e]; sail_rfl)
theorem trans_spec (h : Sys T σ) (c : T.can (right acc) va) : translate_addr va acc σ = .ok (BitVec.ofNat 64 (T.pa va)) σ := h.mmu σ .refl h.toCfg acc va c
theorem pa_lt (c : T.can f va) : T.pa va < 2 ^ 53 ∧ va.toNat < 2 ^ 47 := by
  obtain ⟨a, ha, _⟩ := c; have := T.aligned _ _ ha
  simp only [Setup.pa, ha, Option.map_some, Option.getD_some]; omega
theorem ext_bytes' {x y : BitVec n} (hn : n % 8 = 0) (h : ∀ j < n / 8, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  ext i hi
  have := congrArg (·.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [← BitVec.getLsbD_eq_getElem, Nat.mod_lt, Nat.div_add_mod] using this
theorem rawRead {x : BitVec n} (p : Nat) (hp : p < 2 ^ 64) (hn : n % 8 = 0) (h : ∀ j < n / 8, σ.mem[p + j]? = some (x.extractLsb' (8 * j) 8)) :
    X86Ext.__read_mem (BitVec.ofNat 64 p) n σ = .ok x σ := by
  obtain ⟨v, r, hv⟩ := readBytes_spec _ (n / 8) p σ h
  simp only [X86Ext.__read_mem, Bind.bind, EStateM.bind, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, r, Pure.pure, EStateM.pure]
  congr 1; exact ext_bytes' hn fun j hj => by rw [slice_wide _ (by omega), hv j hj]
theorem rawWrite {x : BitVec n} (p : Nat) (hp : p < 2 ^ 64) (hn : n % 8 = 0) : X86Ext.__write_mem (BitVec.ofNat 64 p) n x σ = .ok () (storeP σ p (bytes (n / 8) x)) := by
  simp only [X86Ext.__write_mem, Bind.bind, EStateM.bind, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, writeBytes_spec, Pure.pure, EStateM.pure]
  congr 2; exact List.map_congr_left fun j hj => slice_wide _ (by simp at hj; omega)
theorem and_fff (a : W) : (a &&& 4095#64).toNat = a.toNat % 4096 := by rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
theorem and_page (x : W) : (x &&& 0xFFFFFFFFFFFFF000#64).toNat = x.toNat / 4096 * 4096 := by
  have : x &&& 0xFFFFFFFFFFFFF000#64 = (x >>> 12) <<< 12 := by
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      show 0xFFFFFFFFFFFFF000#64 = BitVec.allOnes 64 <<< 12 from rfl, BitVec.getLsbD_allOnes]
    by_cases h : i < 12 <;> simp [h, show i - 12 < 64 by omega]; congr 1; omega
  rw [this]; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
theorem crossing_spec {N : Nat} (h : Sys T σ) (c : Can T (right acc) va N) (l : N ≤ 64) (x : 4096 < va.toNat % 4096 + N) : check_crossing_pages va N acc σ = .ok () σ := by
  have c0 := c.head (by omega); have lt := (pa_lt c0).2
  have e : (va &&& 0xFFFFFFFFFFFFF000#64) + 4096#64 = va + BitVec.ofNat 64 (4096 - va.toNat % 4096) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, and_page, BitVec.toNat_ofNat]; omega
  have c1 := c _ (show 4096 - va.toNat % 4096 < N by omega)
  have a (k : Nat) (hk : k < 2 ^ 64) : (va + BitVec.ofNat 64 k - va).toNat = k := by rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp [hk]
  have b : (va + BitVec.ofNat 64 (4096 - va.toNat % 4096) + 4096#64 - va).toNat = 4096 - va.toNat % 4096 + 4096 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact a _ (by omega)
  refine WP.eq ?_
  sail_run [e, a _ (show 4096 - va.toNat % 4096 < 2 ^ 64 by omega), b] using [trans_spec h c0, trans_spec h c1]
  sail_rfl
theorem count8 (n : Nat) : ((Int.tdiv n 8) - 1 + 1 - 0).toNat = n / 8 := by rw [show Int.tdiv n 8 = (n / 8 : Nat) from rfl]; omega
/-- the state after an access is logged -/
notation "logged " σ:max va:max n:max w:max => SailX86.set σ Register.__log ((va, ((n : Nat) : Int), w) :: SailX86.get σ Register.__log)
theorem readLin {n : Nat} {x : BitVec n} {σ0 σ : St} (h0 : Sys T σ0) (e0 : σ = if acc matches .PT_Execute then σ0 else logged σ0 va (n / 8) false) (h : Sys T σ) (c : Can T (right acc) va (n / 8)) (hn : n % 8 = 0) (n0 : 0 < n) (l : n ≤ 512)
    (m : ∀ j < n / 8, σ.mem[T.pa (va + BitVec.ofNat 64 j)]? = some (x.extractLsb' (8 * j) 8)) : read_mem_linear (n := n) va acc σ0 = .ok x σ := by
  have hc := h.toCfg; have c0 := c.head (by omega); have lt := pa_lt c0
  have t : Int.tdiv n 8 = (n / 8 : Nat) := rfl
  refine WP.eq ?_
  have hc0 := h0.toCfg
  by_cases k : va.toNat % 4096 + n / 8 ≤ 4096
  · have r := rawRead (σ := σ) (x := x) (T.pa va) (by omega) hn fun j hj => pa_add T va j (by omega) ▸ m j hj
    cases acc <;> simp only [Bool.false_eq_true, if_true, if_false] at e0 <;> sail_run [and_fff, t] until [translate_addr] <;> rw [← e0] <;>
      sail_run! [hc.user, hc.ept] using [trans_spec h c0, r] <;> sail_rfl
  · cases acc <;> simp only [Bool.false_eq_true, if_true, if_false] at e0 <;> sail_run [and_fff, t] until [check_crossing_pages] <;> rw [← e0] <;>
      sail_run! [t, count8] using [crossing_spec h c (by omega) (by omega)]
    all_goals
      rw [show ((n / 8 : Nat) - 1 + 1 - 0 : Int).toNat = n / 8 by omega]
      refine WP.rounds (fun j r τ => τ = σ ∧ ∀ i, r.getLsbD i = (decide (i < 8 * j) && x.getLsbD i)) _ 0 ⟨rfl, by simp⟩ ?_ ?_
      · rintro j r τ hj ⟨rfl, I⟩
        have cj := c j hj; have := pa_lt cj
        have r1 := rawRead (σ := τ) (x := x.extractLsb' (8 * j) 8) (T.pa (va + BitVec.ofNat 64 j)) (by omega) rfl fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using m j hj
        sail_run [Int.zero_add] using [trans_spec h cj, r1]
        refine ⟨_, rfl, rfl, fun i => ?_⟩
        rw [show ((8 : Int) * j).toNat = 8 * j by omega]
        simp only [BitVec.getLsbD_or, I, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
        have := BitVec.getLsbD_of_ge x i
        by_cases a : i < 8 * j <;> by_cases b : i < 8 * (j + 1) <;> simp [a, b] <;> first | omega | grind
      · rintro r τ ⟨rfl, I⟩
        sail_run
        refine ⟨?_, rfl⟩
        ext i hi; simp [← BitVec.getLsbD_eq_getElem, I, show i < 8 * (n / 8) by omega]

end SailX86
