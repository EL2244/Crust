import VrfRefine.Rotatable.Proof.List.Base
/-! # Blocks and their transposition -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math Finset Function
open Rust
open Common (Bytes)
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec Slice.index_usize_spec Slice.update_spec
  Slice.index_mut_usize_spec Array.index_usize_spec Array.update_spec Array.index_mut_usize_spec Usize.ShiftLeft_spec
open At

/-- Bit c of word s, and the bit of row r as an element of K. -/
def tb (b : arch.block.Block) (s c : ℕ) : Bool := b.val[s]!.val.testBit c
def bt (n i : ℕ) : K := Sumcheck.bit (n.testBit i)
def bk (b : arch.block.Block) (r : ℕ) : K := Sumcheck.bit (tb b (r / 64) (r % 64))
theorem bt_eq (n i : ℕ) : algebraMap F2 K (Vrf.Math.bit n i) = bt n i := by
  unfold Vrf.Math.bit bt Sumcheck.bit; split_ifs <;> simp
theorem bk_eq (b : arch.block.Block) (r : ℕ) : algebraMap F2 K (blockBit b r) = bk b r := by rw [blockBit, bit_num, bt_eq]; rfl
theorem bit_xor' (a b : Bool) : (Sumcheck.bit (a ^^ b) : K) = Sumcheck.bit a + Sumcheck.bit b := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]
theorem bit_and' (a b : Bool) : (Sumcheck.bit (a && b) : K) = Sumcheck.bit a * Sumcheck.bit b := by cases a <;> cases b <;> simp
theorem tb_ge (b : arch.block.Block) {s : ℕ} (h : 8 ≤ s) (c : ℕ) : tb b s c = false := by
  rw [tb, getElem!_neg b.val s (by simp; omega)]; exact Nat.zero_testBit _
theorem bk_default (r : ℕ) : bk default r = 0 := by
  by_cases h : r / 64 < 8
  · rw [bk, tb, show (default : arch.block.Block).val = List.replicate 8 default from by simp [default, Inhabited.default], replicate_at h]
    exact congrArg Sumcheck.bit (Nat.zero_testBit _)
  · rw [bk, tb_ge _ (by omega)]; rfl

theorem block_xor_bits (a b : arch.block.Block) : arch.block.Block.xor a b ⦃ r => ∀ s c, tb r s c = (tb a s c ^^ tb b s c) ⦄ := by
  refine index_loop _ (fun k x => x.2 = b ∧ ∀ s c, tb x.1 s c = if s < k then tb a s c ^^ tb b s c else tb a s c)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨rfl, h⟩
    loop_body arch.block.Block.xor_loop.body e
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, rfl, fun s c => ?_⟩
    have := h s c
    simp only [tb, hw, set_at (show i.val < x.val.length by simpa using hi)] at *
    grind [UScalar.val_xor]
  · rintro it it' ⟨x, y⟩ e ⟨rfl, h⟩
    loop_body arch.block.Block.xor_loop.body e
    refine ⟨_, rfl, fun s c => ?_⟩
    rw [h]; split_ifs with k
    · rfl
    · simp [tb_ge _ (not_lt.1 k)]
theorem and_bits (a b : arch.block.Block) : arch.block.Block.and a b ⦃ r => ∀ s c, tb r s c = (tb a s c && tb b s c) ⦄ := by
  refine index_loop _ (fun k x => x.2 = b ∧ ∀ s c, tb x.1 s c = if s < k then tb a s c && tb b s c else tb a s c)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨rfl, h⟩
    loop_body arch.block.Block.and_loop.body e
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, rfl, fun s c => ?_⟩
    have := h s c
    simp only [tb, hw, set_at (show i.val < x.val.length by simpa using hi)] at *
    grind [UScalar.val_and]
  · rintro it it' ⟨x, y⟩ e ⟨rfl, h⟩
    loop_body arch.block.Block.and_loop.body e
    refine ⟨_, rfl, fun s c => ?_⟩
    rw [h]; split_ifs with k
    · rfl
    · simp [tb_ge _ (not_lt.1 k)]
theorem down_bits (a : arch.block.Block) (n : U32) (hn : n.val < 64) :
    arch.block.Block.shift_down a n ⦃ r => ∀ s c, tb r s c = tb a s (n.val + c) ⦄ := by
  refine index_loop _ (fun k x => ∀ s c, tb x s c = if s < k then tb a s (n.val + c) else tb a s c)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h
    loop_body arch.block.Block.shift_down_loop.body e
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, fun s c => ?_⟩
    have := h s c
    have := h s (n.val + c)
    simp only [tb, hw, set_at (show i.val < x.val.length by simpa using hi)] at *
    grind
  · rintro it it' x e h
    loop_body arch.block.Block.shift_down_loop.body e
    refine ⟨_, rfl, fun s c => ?_⟩
    rw [h]; split_ifs with k
    · rfl
    · simp [tb_ge _ (not_lt.1 k)]
theorem up_bits (a : arch.block.Block) (n : U32) (hn : n.val < 64) :
    arch.block.Block.shift_up a n ⦃ r => ∀ s, ∀ c < 64, tb r s c = (decide (n.val ≤ c) && tb a s (c - n.val)) ⦄ := by
  refine index_loop _ (fun k x => ∀ s, ∀ c < 64, tb x s c = if s < k then decide (n.val ≤ c) && tb a s (c - n.val) else tb a s c)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e h
    loop_body arch.block.Block.shift_up_loop.body e
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
    refine ⟨_, rfl, fun s c hc => ?_⟩
    have := h s c hc
    have := h s (c - n.val) (by omega)
    have : v.val.testBit c = (decide (n.val ≤ c) && u.val.testBit (c - n.val)) := by
      rw [hv, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [hc]
    simp only [tb, hw, set_at (show i.val < x.val.length by simpa using hi)] at *
    grind
  · rintro it it' x e h
    loop_body arch.block.Block.shift_up_loop.body e
    refine ⟨_, rfl, fun s c hc => ?_⟩
    rw [h s c hc]; split_ifs with k
    · rfl
    · simp [tb_ge _ (not_lt.1 k)]
theorem splat_bits (w : U64) : arch.block.Block.splat w ⦃ r => ∀ s < 8, ∀ c, tb r s c = w.val.testBit c ⦄ := by
  simp only [arch.block.Block.splat, spec_ok, tb]
  intro s hs c; rw [Array.repeat_val, replicate_at (by simpa using hs)]
@[step] theorem block_xor_spec (a b : arch.block.Block) : arch.block.Block.xor a b ⦃ r => ∀ i, bk r i = bk a i + bk b i ⦄ :=
  spec_mono (block_xor_bits a b) fun r h i => by simp only [bk, h, bit_xor']
@[step] theorem block_and_spec (a b : arch.block.Block) : arch.block.Block.and a b ⦃ r => ∀ i, bk r i = bk a i * bk b i ⦄ :=
  spec_mono (and_bits a b) fun r h i => by simp only [bk, h, bit_and']
@[step] theorem splat_spec (w : U64) : arch.block.Block.splat w
    ⦃ r => (∀ i < 512, bk r i = bt w.val (i % 64)) ∧ (w.val = 0 → ∀ i, bk r i = 0) ⦄ :=
  spec_mono (splat_bits w) fun r h => ⟨fun i hi => by rw [bk, h _ (by omega)]; rfl, fun z i => by
    by_cases c : i / 64 < 8
    · simp [bk, h _ c, z]
    · simp [bk, tb_ge _ (not_lt.1 c)]⟩

/-- Where an exchange takes the bit of row i and column c from. -/
def source (N : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 / N % 2 = x.2 / N % 2 then x else if x.1 / N % 2 = 0 then (x.1 + N, x.2 - N) else (x.1 - N, x.2 + N)
def turnOf (N i : ℕ) : ℕ := i / (2 * N) * N + i % N
/-- The facts on a side N and its mask. -/
def Fine (N m : ℕ) : Prop := (0 < N ∧ N ≤ 32) ∧ (∀ j < 32, let u := j + j / N * N
    u + N < 64 ∧ u / N % 2 = 0 ∧ (u + N) / N % 2 = 1 ∧ ∀ i < 64, turnOf N i = j ↔ i = u ∨ i = u + N) ∧
  ∀ c < 64, turnOf N c < 32 ∧ m.testBit c = decide (c / N % 2 = 0) ∧
    if c / N % 2 = 0 then c + N < 64 ∧ (N ≤ c → (c - N) / N % 2 = 1) else N ≤ c ∧ (c - N) / N % 2 = 0
instance (N m : ℕ) : Decidable (Fine N m) := by unfold Fine; infer_instance
def mb (a : Array arch.block.Block 64#usize) (s : ℕ) (x : ℕ × ℕ) : Bool := tb a.val[x.1]! s x.2
theorem exchange_spec (N : Usize) (a : Array arch.block.Block 64#usize) (m : U64) (h : Fine N.val m.val) :
    list.bitslice.exchange N a m ⦃ r => ∀ s < 8, ∀ i < 64, ∀ c < 64, mb r s (i, c) = mb a s (source N.val (i, c)) ⦄ := by
  obtain ⟨hN, h1, h2⟩ := h
  unfold list.bitslice.exchange
  step with splat_bits as ⟨mk, hm⟩
  refine index_loop _ (fun k x => ∀ s < 8, ∀ i < 64, ∀ c < 64, mb x s (i, c) =
    mb a s (if turnOf N.val i < k then source N.val (i, c) else (i, c))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' x hj e h
    loop_body list.bitslice.exchange_loop.body e
    obtain ⟨g1, g2, g3, g4⟩ := h1 j.val (by simpa using hj)
    have hc : (UScalar.cast .U32 N).val = N.val := by scalar_tac
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨u, e3⟩
    rw [e2, e1] at e3; rw [← e3] at g1 g2 g3 g4
    step as ⟨p, hp⟩; step as ⟨u', e4⟩; step as ⟨q, hq⟩
    step with down_bits as ⟨b1, f1⟩; step with block_xor_bits as ⟨b2, f2⟩; step with and_bits as ⟨d, f3⟩
    step with block_xor_bits as ⟨b3, f4⟩; step as ⟨u'', e5⟩; step as ⟨x1, f5⟩
    step with up_bits as ⟨b4, f6⟩; step with block_xor_bits as ⟨b5, f7⟩; step as ⟨x2, f8⟩
    refine ⟨_, rfl, fun s hs i hi c hc' => ?_⟩
    have tp : ∀ c < 64, tb p s c = mb a s (u.val, c) := fun c hc => by
      have := h s hs u.val (by omega) c hc
      rwa [if_neg (by rw [(g4 _ (by omega)).2 (.inl rfl)]; omega), mb, ← hp] at this
    have tq : ∀ c < 64, tb q s c = mb a s (u.val + N.val, c) := fun c hc => by
      have := h s hs (u.val + N.val) (by omega) c hc
      rw [if_neg (by rw [(g4 _ (by omega)).2 (.inr rfl)]; omega)] at this
      rw [hq, e4]; exact this
    obtain ⟨-, k1, k2⟩ := h2 c hc'
    rw [mb, f8, set_at (by simp; omega), f5, set_at (by simp; omega), e5]
    by_cases c1 : i = u.val
    · subst c1
      rw [if_pos rfl, if_pos (by rw [(g4 _ hi).2 (.inl rfl)]; omega), f7, f6 _ _ hc', f3, f2, f1, hm _ hs, hc, source, g2,
        (h2 (c - N.val) (by omega)).2.1, tp c hc']
      dsimp only
      by_cases c2 : c / N.val % 2 = 0
      · rw [if_pos c2] at k2; rw [if_pos c2.symm]
        by_cases c3 : N.val ≤ c
        · simp [k2.2 c3]
        · simp [c3]
      · rw [if_neg c2] at k2
        rw [if_neg (Ne.symm c2), if_pos rfl, show N.val + (c - N.val) = c by omega, tp c hc', tq _ (by omega)]
        simp [k2]
    by_cases c1' : i = u.val + N.val
    · subst c1'
      rw [if_neg c1, if_pos rfl, if_pos (by rw [(g4 _ hi).2 (.inr rfl)]; omega), f4, f3, f2, f1, hm _ hs, hc, source, g3, k1, tq c hc']
      dsimp only
      by_cases c2 : c / N.val % 2 = 0
      · rw [if_pos c2] at k2
        rw [if_neg (by omega), if_neg (by omega), tp _ (by omega), Nat.add_sub_cancel, Nat.add_comm c]; simp [c2, Bool.xor_comm (mb a s (u.val, _))]
      · rw [if_pos (by omega)]; simp [c2]
    · have : turnOf N.val i ≠ j.val := fun z => by rcases (g4 i hi).1 z with z | z <;> contradiction
      rw [if_neg c1, if_neg c1']
      refine (h s hs i hi c hc').trans ?_
      congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' x e h
    loop_body list.bitslice.exchange_loop.body e
    exact ⟨_, rfl, fun s hs i hi c hc => by rw [h s hs i hi c hc, if_pos (by simpa using (h2 i hi).1)]⟩
theorem source_lt : ∀ N ∈ [1, 2, 4, 8, 16, 32], ∀ i < 64, ∀ c < 64, (source N (i, c)).1 < 64 ∧ (source N (i, c)).2 < 64 := by
  decide +kernel
theorem source_all : ∀ i < 64, ∀ c < 64, source 1 (source 2 (source 4 (source 8 (source 16 (source 32 (i, c)))))) = (c, i) := by
  decide +kernel
@[step] theorem transpose_spec (a : Array arch.block.Block 64#usize) : list.bitslice.transpose_squares a
    ⦃ r => ∀ s < 8, ∀ i < 64, ∀ c < 64, tb r.val[i]! s c = tb a.val[c]! s i ⦄ := by
  unfold list.bitslice.transpose_squares
  refine spec_bind (exchange_spec _ _ _ (by decide +kernel)) fun a1 h1 => spec_bind (exchange_spec _ _ _ (by decide +kernel))
    fun a2 h2 => spec_bind (exchange_spec _ _ _ (by decide +kernel)) fun a3 h3 => spec_bind (exchange_spec _ _ _ (by decide +kernel))
    fun a4 h4 => spec_bind (exchange_spec _ _ _ (by decide +kernel)) fun a5 h5 => spec_mono (exchange_spec _ _ _ (by decide +kernel))
    fun a6 h6 s hs i hi c hc => ?_
  have go {N x y} (hN : N ∈ [1, 2, 4, 8, 16, 32]) (h : ∀ s < 8, ∀ i < 64, ∀ c < 64, mb y s (i, c) = mb x s (source N (i, c)))
      (p : ℕ × ℕ) (hp : p.1 < 64 ∧ p.2 < 64) : mb y s p = mb x s (source N p) ∧ (source N p).1 < 64 ∧ (source N p).2 < 64 :=
    ⟨h s hs _ hp.1 _ hp.2, source_lt N hN _ hp.1 _ hp.2⟩
  have k6 := go (N := 32) (by simp) h6 (i, c) ⟨hi, hc⟩
  have k5 := go (N := 16) (by simp) h5 _ k6.2
  have k4 := go (N := 8) (by simp) h4 _ k5.2
  have k3 := go (N := 4) (by simp) h3 _ k4.2
  have k2 := go (N := 2) (by simp) h2 _ k3.2
  have k1 := go (N := 1) (by simp) h1 _ k2.2
  have := k6.1.trans (k5.1.trans (k4.1.trans (k3.1.trans (k2.1.trans k1.1))))
  rwa [source_all i hi c hc] at this
end VrfRefine.Rotatable
