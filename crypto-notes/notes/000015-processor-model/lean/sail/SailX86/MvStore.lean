import SailX86.Vec
/-! # Stores under a mask -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
theorem WP.loop {β : Type} {f : Unit → β → SailM (ForInStep β)} {Q : β → St → Prop} {b : β} (I : Nat → β → St → Prop) (n : Nat) (h0 : I 0 b σ)
    (hs : ∀ j b τ, j < n → I j b τ → WP (f () b) τ (fun r υ => ∃ v, r = .yield v ∧ I (j + 1) v υ) never)
    (q : ∀ b τ, I n b τ → WP (f () b) τ (fun r υ => ∃ v, r = .done v ∧ Q v υ) never) : WP (forIn Lean.Loop.mk b f) σ Q never := by
  suffices ∀ k j b σ, j + k = n → I j b σ → WP (forIn Lean.Loop.mk b f) σ Q never from this n 0 b σ (by omega) h0
  intro k; induction k with
  | zero => intro j b σ e h; rw [loop_eqM]; refine WP.bind ((q b σ (by simpa [← e] using h)).mono ?_); rintro _ _ ⟨v, rfl, c⟩; exact .pure' c
  | succ k ih => intro j b σ e h; rw [loop_eqM]; refine WP.bind ((hs j b σ (by omega) h).mono ?_); rintro _ _ ⟨v, rfl, c⟩; exact ih (j + 1) v _ (by omega) c
/-- the bytes after a store of elements of 64 bits under a mask -/
def mbytes (mem : Mem) (a : W) (n : Nat) (mask : W) (data : BitVec 512) : List Byte :=
  (List.range n).map fun j => if mask.getLsbD (j / 8) then data.extractLsb' (8 * j) 8 else mem (a + BitVec.ofNat 64 j)
@[sail_simp] theorem length_mbytes : (mbytes mem a n mask data).length = n := by simp [mbytes]
theorem mv_take_step {bs : List Byte} (h : k < bs.length) : store (store σ T a (bs.take k)) T (a + BitVec.ofNat 64 k) [bs[k]] = store σ T a (bs.take (k + 1)) := by
  have := store_append (T := T) σ a (bs.take k) [bs[k]]
  rw [List.length_take, Nat.min_eq_left (by omega)] at this
  rw [this, List.take_succ_eq_append_getElem h]
theorem mv_take_same {bs : List Byte} (m : MemRel T mem σ) (c : Can T (·.w) a bs.length) (l : bs.length ≤ 64) (h : k < bs.length) (e : bs[k] = mem (a + BitVec.ofNat 64 k)) :
    store σ T a (bs.take (k + 1)) = store σ T a (bs.take k) := by
  rw [← mv_take_step h]
  have : (store σ T a (bs.take k)).mem[T.pa (a + BitVec.ofNat 64 k)]? = some bs[k] := by
    rw [mem_store_other, e]; exact m _ (can_r (c k h))
    intro j hj x
    rw [List.length_take] at hj
    have := congrArg BitVec.toNat (pa_inj (c k h) (c j (by omega)) x)
    have := a.isLt
    simp [BitVec.toNat_add] at *; omega
  generalize store σ T a (bs.take k) = τ at *
  unfold store store setByte
  congr 1
  apply Std.ExtHashMap.ext_getElem?; intro p
  rw [Std.ExtHashMap.getElem?_insert]; split
  · rename_i x; rw [← eq_of_beq x, this]
  · rfl
theorem store_set (σ : St) (r v a bs) : store (set σ r v) T a bs = set (store σ T a bs) r v := by
  induction bs generalizing σ a with
  | nil => unfold store; rfl
  | cons b t ih => unfold store; rw [← ih]; congr 1; unfold set setByte; rfl
/-- the log of the first k bytes of such a store, byte by byte -/
def mlog (a : W) (mask : W) : Nat → List Entry
  | 0 => []
  | k + 1 => (if mask.getLsbD (k / 8) then [(a + BitVec.ofNat 64 k, 1, true)] else []) ++ mlog a mask k
def mlog' (a : W) (n : Nat) (mask : W) : List Entry := if mask = BitVec.allOnes 64 then [(a, n, true)] else mlog a mask n
theorem mem_mlog : x ∈ mlog a mask n ↔ ∃ j < n, mask.getLsbD (j / 8) ∧ x = (a + BitVec.ofNat 64 j, 1, true) := by
  induction n with
  | zero => simp [mlog]
  | succ n ih =>
    rw [mlog, List.mem_append, ih]
    constructor
    · rintro (h | ⟨j, a, b⟩)
      · split at h <;> simp at h; exact ⟨n, by omega, ‹_›, h⟩
      · exact ⟨j, by omega, b⟩
    · rintro ⟨j, a, b, c⟩
      by_cases e : j = n
      · subst e; simp [b, c]
      · exact .inr ⟨j, by omega, b, c⟩
theorem tells_mlog {D : Nat → Prop} (l : 0 < n ∧ n ≤ 64) (h : ∀ j, D j ↔ j < n ∧ mask.getLsbD (j / 8)) : Tells D ⟨r, a, n, true, k⟩ (mlog' a n mask) := by
  unfold mlog'; split
  · subst mask
    have e (j) : D j ↔ j < n := (h j).trans ⟨And.left, fun x => ⟨x, by rw [BitVec.getLsbD_allOnes]; simp; omega⟩⟩
    simp only [Tells, List.mem_singleton, forall_eq, exists_eq_left, has_nat, e]; exact ⟨⟨by omega, fun _ => trivial, fun _ => id⟩, fun j d => ⟨trivial, j, d, rfl⟩⟩
  · refine ⟨fun x hx => ?_, fun j d => ⟨_, mem_mlog.2 ⟨j, ((h j).1 d).1, ((h j).1 d).2, rfl⟩, rfl, 0, Int.one_pos, by simp⟩⟩
    obtain ⟨j, a, b, rfl⟩ := mem_mlog.1 hx
    refine ⟨Int.one_pos, fun _ => rfl, fun y hy => ?_⟩
    obtain ⟨i, c, rfl⟩ := hy
    obtain rfl : i = 0 := by simp at c; omega
    exact ⟨j, (h j).2 ⟨a, b⟩, by simp⟩
theorem mv_to_bits (k : Nat) : to_bits (l := 64) k = BitVec.ofNat 64 k := by
  ext j hj; simp only [to_bits, get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, Nat.zero_add]
  rw [← BitVec.ofInt_natCast]; exact getLsbD_ofInt _ hj (by omega)
theorem mv_slice (d : BitVec 512) (k : Nat) : get_slice_int 8 (d.toNat : Int) ((k : Int) * 8).toNat = d.extractLsb' (8 * k) 8 := by
  rw [show ((k : Int) * 8).toNat = 8 * k by omega]
  ext j hj; simp only [get_slice_int, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat]
  rw [decide_eq_true (by omega)]; rfl
theorem maskedStore {m : MemRef} {n : Nat} (h : Sys T σ) (mr : MemRel T mem σ) (s : m.seg ≠ 4 ∧ m.seg ≠ 5)
    (e : (if get σ rip_rel_pending = true then get σ decode_pos + get σ rip_rel_disp else m.addr) = a) (c : Can T (·.w) a n) (hn : n = 16 ∨ n = 32 ∨ n = 64) :
    evex_masked_mem_store m data mask n 8 σ = .ok () (store (set σ __log (mlog' a n mask ++ get σ __log)) T a (mbytes mem a n mask data)) := by
  have hc := h.toCfg
  have lt := (pa_lt (c.head (by omega))).2
  refine WP.eq ?_
  by_cases o : mask = BitVec.allOnes 64
  · subst o; rw [mlog', if_pos rfl]
    rcases hn with rfl | rfl | rfl <;> sail_run [e, s] <;> refine ⟨rfl, congrArg _ (List.map_congr_left fun j hj => ?_)⟩ <;> simp only [List.mem_range] at hj <;>
      rw [if_pos (by rw [BitVec.getLsbD_allOnes]; simp; omega)] <;> try simp (disch := omega) only [slice_slice, Nat.zero_add]
  have o' : mask ≠ 18446744073709551615#64 := o
  rw [mlog', if_neg o, store_set]
  generalize hb : mbytes mem a n mask data = bs
  have lb : bs.length = n := by rw [← hb]; simp only [sail_simp]
  have gb (k) (hk : k < bs.length) : bs[k] = if mask.getLsbD (k / 8) then data.extractLsb' (8 * k) 8 else mem (a + BitVec.ofNat 64 k) := by subst hb; simp [mbytes]
  have sy (k) : Sys T (store σ T a (bs.take k)) := h.store (by rw [List.length_take]; exact c.first _ (by omega))
  let S (k : Nat) : St := set (store σ T a (bs.take k)) __log (mlog a mask k ++ get σ __log)
  sail_run [e, s, o'] until [forIn]
  refine WP.loop (fun j v τ => v = (mask >>> j, ((8 * j : Nat) : Int)) ∧ τ = S (8 * j)) (n / 8) ⟨by simp, by unfold S store; exact (set_get hc.toTotal _).symm⟩ ?_ ?_
  · rintro j _ _ hj ⟨rfl, rfl⟩
    have b0 : ((mask >>> j).extractLsb' 0 1 = 1#1) = (mask.getLsbD j = true) := by rw [access_lsb]; simp
    cases b : mask.getLsbD j
    · sail_run [b0, b]
      refine ⟨_, rfl, by simp [BitVec.shiftRight_add, Nat.mul_add], ?_⟩
      have (i) (hi : i ≤ 8) : S (8 * j + i) = S (8 * j) := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [← ih (by omega)]; unfold S
          rw [← Nat.add_assoc, mv_take_same mr (lb ▸ c) (by omega) (by omega) (by rw [gb, show (8 * j + i) / 8 = j by omega, b]; rfl), mlog, show (8 * j + i) / 8 = j by omega, b]; rfl
      exact (this 8 (by omega)).symm
    · sail_run [b0, b] until [forIn]
      refine WP.loop (fun i v τ => v = (i : Int) ∧ τ = S (8 * j + i)) 8 ⟨rfl, rfl⟩ ?_ ?_
      · rintro i _ _ hi ⟨rfl, rfl⟩
        have : Sys T (S (8 * j + i)) := (sy (8 * j + i)).set (by decide +kernel)
        have w := writeLin (n := 8) (x := data.extractLsb' (8 * (8 * j + i)) 8) this (c.sub (8 * j + i) 1 (by omega)) rfl (by omega) (by omega)
        sail_run [← Int.natCast_add, mv_to_bits, mv_slice] using [w]
        refine ⟨_, rfl, by simp, ?_⟩
        unfold S
        rw [set_set, get_set_same, store_set, ← Nat.add_assoc, ← mv_take_step (by omega), gb, mlog, show (8 * j + i) / 8 = j by omega, b]; simp [bytes]
      · rintro _ _ ⟨rfl, rfl⟩
        sail_run
        refine ⟨_, rfl, ?_⟩
        sail_run
        exact ⟨_, rfl, by simp [BitVec.shiftRight_add, Nat.mul_add], rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩
    sail_run
    refine ⟨_, rfl, ?_⟩
    sail_run
    exact ⟨rfl, by unfold S; rw [List.take_of_length_le (by omega), show 8 * (n / 8) = n by omega]⟩

end SailX86
