import VrfRefine.AsconVrf.Proof.Sizes
/-! # The layout of a proof -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.params lean.proof
variable {s : Size} {p : Params}

namespace Layout
theorem value : VALUE_BYTES.val = 40 := by unfold VALUE_BYTES; rfl
theorem counter : COUNTER_BYTES.val = 4 := by unfold COUNTER_BYTES; rfl
theorem block : primitives.block.Block.BYTES.val = 16 := by unfold primitives.block.Block.BYTES; rfl
theorem products : crt.PRODUCTS.val = 312 := by unfold crt.PRODUCTS; rfl
theorem lines : LINES.val = 4 := by unfold LINES; rfl
theorem degree : ascon.constraints.DEGREE.val = 9 := by unfold ascon.constraints.DEGREE; rfl
theorem masks : MASKS = ok 12#usize := by
  have : MASKS ⦃ r => r = 12#usize ⦄ := by unfold MASKS DEGREE_MASKS; have := lines; have := degree; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem tail : ascon.statement.WitnessBits.TAIL_BYTES = ok 89#usize := by
  have : ascon.statement.WitnessBits.TAIL_BYTES ⦃ r => r = 89#usize ⦄ := by
    unfold ascon.statement.WitnessBits.TAIL_BYTES ascon.statement.WitnessBits.LEN; have := block; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem sizes (s : Size) : s.garbled = 40 + 89 * s.τ ∧ s.seeds = s.garbled + 660 ∧ s.chal = s.seeds + 16 * s.b + s.c * s.τ ∧
    s.len = s.chal + (s.b + 7) / 8 + 4 ∧ s.len ≤ 4103 ∧ 17 ≤ s.c ∧ s.c ≤ 19 ∧ s.b ≤ 117 ∧ 2 ^ 32 - 1 ≤ Usize.max :=
  let ⟨_, _, _, a, b, c, d, _⟩ := s.bounds Unit; ⟨rfl, rfl, rfl, rfl, d, b, c, a, usize_big⟩
@[step] theorem new_spec (h : size p = s) : Layout.new p ⦃ l => l.garbled.val = s.garbled ∧ l.slopes.val = s.garbled + 468 ∧
    l.coefficients.val = s.garbled + 532 ∧ l.seeds.val = s.seeds ∧ l.commitments.val = s.seeds + 16 * s.b ∧
    l.challenge.val = s.chal ∧ l.counter.val = s.len - 4 ⦄ := by
  have := sizes s
  have := value; have := block; have := products; have := lines; have := degree
  have := mul_comm s.c s.τ
  unfold Layout.new GARBLED_BYTES
  simp only [masks, tail, bind_tc_ok]
  step*
  all_goals simp_all only; omega
end Layout
open Layout (sizes)

theorem elements_spec (π : Proof) (N a : Usize) (l : a.val + 16 * N.val ≤ π.bytes.val.length) :
    Proof.elements N π a ⦃ r => Els r.val (elementsAt (bytes π.bytes.val) a.val N.val) ⦄ := by
  have := Layout.block
  have := π.bytes.property
  unfold Proof.elements Proof.elements_loop
  step
  refine spec_mono (fill_loop _ (fun j y => el y = toK (get (bytes π.bytes.val) (a.val + 16 * j) Fin.val)) _ N _ (by simp) le_rfl
    ?_ ?_) fun r h => ⟨r.property, fun i => h.1 i (by simp) i.2⟩
  · intro i it it' x _ hi e _ _
    simp only [Proof.elements_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    rw [Layout.block] at hb
    step as ⟨w, hw⟩
    · rw [deref_val]; omega
    step as ⟨g, hg⟩
    step as ⟨y, hy⟩
    refine ⟨w, ?_, by rw [hy, hg]⟩
    rw [← toK_blk]; congr 1; funext k
    have := k.2
    rw [blk, hw, if_pos (by omega), deref_val, Coded.get]; congr 1; omega
  · intro it it' x e; simp [Proof.elements_loop.body, e]

/-! ## The fields of a proof -/
variable (π : Proof) (h : Wf s π)
include h
@[step] theorem value_spec : π.value ⦃ r => value r = (held s π).1 ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  have := Layout.value
  unfold Proof.value
  step*
  funext i j
  have := i.2; have := j.val_lt
  subst_vars
  rw [value, Array.from_slice_val _ _ (by simp_all), s1_post, List.slice_zero_j, bytes_take, blockAt, bitAt_take, if_pos (by omega)]
  rfl
@[step] theorem first_message_spec :
    π.first_message ⦃ r => text r = sent s _ (held s π).1 (held s π).2.fix (held s π).2.garbled ⦄ := by
  rw [sent_parse _ _ (by simpa using h.2)]
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  unfold Proof.first_message
  step as ⟨l, _, hl, _⟩
  step as ⟨r, hr⟩
  rw [text, hr, List.slice_zero_j, bytes_take, hl]
@[step] theorem correction_spec (i : Usize) (l : i.val < s.τ) :
    π.correction i ⦃ r => WitIs r (Sum.elim 0 ((held s π).2.fix.1 ⟨⟨i.val, l⟩, trivial⟩)) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  have := Layout.value
  unfold Proof.correction
  simp only [Layout.tail, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩
  · rw [deref_val]; omega
  refine (congrArg (fun z => WitIs r (Sum.elim 0 z)) (funext fun k => ?_)).mpr hr
  change bitAt _ (8 * 40 + (712 * i.val + k.val)) = bitAt _ (8 * b.val + k.val)
  rw [deref_val]; congr 1; omega
@[step] theorem garbled_spec : π.garbled ⦃ r => MaskBitsIs s r (held s π).2.garbled ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  have := Layout.products
  unfold proof.Proof.garbled Proof.garbled_loop
  step as ⟨l, hl⟩
  step as ⟨n, hn⟩
  refine index_loop _ (fun k x => ∀ e < 2 * k, x.val[e]!.val < 2 ^ 12 ∧
    ∀ m < 12, bit x.val[e]!.val m = bitAt (bytes π.bytes.val) (8 * s.garbled + (12 * e + m))) _ _ n _ (by simp) (fun e l => absurd l (by simp)) ?_ ?_
  · intro i it it' x hi e hx
    simp only [Proof.garbled_loop.body, e, bind_tc_ok, Layout.masks]
    step*
    · rw [deref_val]; simp only [nums]; omega
    have e3 : i3.val = 2 ^ 12 := by rw [i3_post]; simp [U128.size, U128.numBits]
    have lt : bits.val < 2 ^ 24 := Nat.lt_pow_two_of_testBit _ fun k c => by
      rw [← Nat.zero_testBit k, ← bit_inj, bits_post, if_neg (by omega)]; simp [bit]
    have e6 : i6.val = bits.val % 2 ^ 12 := by rw [i6_post, UScalar.cast_val_eq, i4_post, e3]; simp; omega
    have e11 : i11.val = bits.val >>> 12 := by
      rw [i11_post, UScalar.cast_val_eq, i8_post, Nat.shiftRight_eq_div_pow]; simp; omega
    rw [deref_val] at bits_post
    have := x.property
    refine ⟨_, rfl, fun e l => ?_⟩
    rw [a_post, garbled1_post, Array.set_val_eq, Array.set_val_eq]
    by_cases c : e = i10.val
    · rw [c, List.set_getElem!_eq _ _ _ _ ⟨by simp; omega, rfl⟩, e11]
      refine ⟨by rw [Nat.shiftRight_eq_div_pow]; omega, fun m lm => ?_⟩
      rw [bit_shiftRight, bits_post, if_pos (by omega)]; congr 1; omega
    rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
    by_cases c' : e = i5.val
    · rw [c', List.set_getElem!_eq _ _ _ _ ⟨by simp; omega, rfl⟩, e6]
      refine ⟨by omega, fun m lm => ?_⟩
      rw [bit_mod, if_pos lm, bits_post, if_pos (by omega)]; congr 1; omega
    rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
    exact hx e (by omega)
  · intro it it' x e hx
    simp only [Proof.garbled_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun e l => (hx e (by omega)).1, fun e m =>
      (hx _ (by have := index_lt s e; omega)).2 _ (mno_lt s _ m)⟩
@[step] theorem slopes_spec : π.slopes ⦃ r => Els r.val (held s π).2.later.α ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  unfold Proof.slopes
  step as ⟨l, _, hl, _⟩
  have := elements_spec π 4#usize l.slopes (by simp; omega)
  rwa [hl] at this
@[step] theorem coefficients_spec : π.coefficients ⦃ r => Els r.val ((held s π).2.later.a ∘ Fin.rev) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  unfold Proof.coefficients
  step as ⟨l, _, _, hl, _⟩
  have := elements_spec π 8#usize l.coefficients (by simp; omega)
  rw [hl] at this
  exact spec_mono this fun r e => ⟨e.1, fun i => (e.2 i).trans (congrArg _ (Fin.rev_rev i).symm)⟩
@[step] theorem seed_spec (k : Usize) (l : k.val < s.b) :
    π.seed k ⦃ r => ∀ q, Crt.pos q = k.val → blk r = (held s π).2.opening q ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  have := Layout.block
  unfold Proof.seed
  step as ⟨l, _, _, _, hl, _⟩
  step as ⟨a, ha⟩
  rw [Layout.block] at ha
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩
  · rw [deref_val]; omega
  rename_i q e; funext t
  have := t.2
  change bit _ _ = bitAt _ (8 * s.seeds + (128 * Crt.pos q + t.val))
  rw [hr, if_pos (by omega), deref_val]; congr 1; omega
@[step] theorem commitment_spec (i : Usize) (l : i.val < s.τ) : π.commitment i ⦃ r => ComIs s r ((held s π).2.hidden ⟨i.val, l⟩) ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  have := Layout.block
  have : i.val * s.c + s.c ≤ s.c * s.τ := by rw [mul_comm s.c]; exact (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ l)
  unfold Proof.commitment
  step as ⟨n, hn⟩
  step as ⟨y, _, _, _, _, hl, _⟩
  step as ⟨a, ha⟩
  rw [hn] at ha
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩
  · rw [deref_val]; omega
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨t, ht⟩
  · rw [deref_val]; omega
  intro k lk
  have e : ∀ m : k < 8 * s.c, (held s π).2.hidden ⟨i.val, l⟩ ⟨k, m⟩ = bitAt (bytes π.bytes.val) (8 * b.val + k) := fun m => by
    change bitAt _ (8 * (s.seeds + 16 * s.b) + (8 * s.c * i.val + k)) = _
    rw [mul_assoc, mul_comm s.c]; congr 1; omega
  simp only [e, dite_eq_ite]
  by_cases z : k < 128
  · rw [show k / 128 = 0 by omega, if_pos (by omega)]
    refine (hr _).trans ?_
    rw [if_pos (by omega), deref_val]; congr 1; omega
  · rw [show k / 128 = 1 by omega]
    refine (ht _).trans ?_
    rw [deref_val]; split <;> split <;> first | omega | rfl | (congr 1; omega)
@[step] theorem challenge_spec : π.challenge ⦃ r => match r with
    | some c => ChalIs s c (held s π).2.later.c ∧ (held s π).2.later.c ≠ 0 ∧ decode s _ (bytes π.bytes.val) = some (held s π)
    | none => ∀ d ∈ decode s (Slice U8) (bytes π.bytes.val), d.2.later.c = 0 ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  unfold Proof.challenge
  step as ⟨y, _, _, _, _, _, hl, _⟩
  step as ⟨n, hn⟩
  step as ⟨w, hw⟩
  · rw [deref_val]; omega
  step as ⟨r, hr⟩
  rw [hl, hn, deref_val] at hw
  have a : w.val < 2 ^ s.b → ChalIs s w (held s π).2.later.c := fun l => ⟨l, fun q => by
    rw [hw, if_pos (by have := chalAt_lt s q; omega)]; rfl⟩
  have b : w.val < 2 ^ s.b ↔ ∀ k, s.b ≤ k → k < 8 * ((s.b + 7) / 8) → bitAt (bytes π.bytes.val) (8 * s.chal + k) = 0 := by
    refine ⟨fun l k c d => by rw [← Vrf.Math.bit_of_lt l c, hw, if_pos d], fun z => Nat.lt_pow_two_of_testBit _ fun k c => ?_⟩
    rw [← Nat.zero_testBit k, ← bit_inj, hw]; split
    · rw [z k c ‹_›]; simp [bit]
    · simp [bit]
  subst hr
  split_ifs with c
  · exact ⟨a c.2, fun z => c.1 ((a c.2).zero_iff.2 z), if_pos ⟨by simpa using h2, b.1 c.2⟩⟩
  · intro d e
    rw [decode, Option.mem_def] at e
    split_ifs at e with z
    obtain rfl := Option.some.inj e
    exact (a (b.2 z.2)).zero_iff.1 (not_not.1 fun o => c ⟨o, b.2 z.2⟩)
@[step] theorem counter_spec : π.counter ⦃ r => r.val = (held s π).2.later.ctr.val ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := sizes s
  have := Layout.counter
  unfold Proof.counter
  step as ⟨y, _, _, _, _, _, _, hl⟩
  step as ⟨w, hw⟩
  · rw [deref_val]; omega
  change _ = (Coded.number 32 fun k => bitAt (bytes π.bytes.val) (8 * (s.len - 4) + k)).val
  refine eq_of_bit (n := 32) (by scalar_tac) (Fin.is_lt _) fun k l => ?_
  rw [bit_number, UScalar.cast_val_eq, bit_mod, if_pos l, if_pos (by exact l), hw, if_pos (by omega), hl, deref_val]
omit h
@[step] theorem encoded_len_spec (h : size p = s) : Proof.encoded_len p ⦃ r => r.val = s.len ⦄ := by
  have := sizes s
  have := Layout.counter
  unfold Proof.encoded_len
  step*
  all_goals omega
end VrfRefine.AsconVrf
