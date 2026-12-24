import VrfRefine.Rotatable.Proof.Tree
import VrfRefine.Rotatable.Proof.Encoding
/-! # The tapes of a group and their sums -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset

/-- A string as the list of its bits. -/
def fn (v : alloc.vec.Vec U64) : ℕ → F2 := bit (num v.val)
theorem bit_of_xor (a b : ℕ) : bit (a ^^^ b) = bit a + bit b := funext (bit_xor a b)
theorem bit_zero' : bit 0 = 0 := funext fun i => by simp [bit]
/-- The list holds k strings of n words, with the bits f i. -/
def Strings (l : List (alloc.vec.Vec U64)) (k n : ℕ) (f : ℕ → ℕ → F2) : Prop :=
  l.map fn = (List.range k).map f ∧ ∀ s ∈ l, s.val.length = n
theorem Strings.get {l k n f} (h : Strings l k n f) {i : ℕ} (hi : i < k) :
    ∃ hl : i < l.length, fn l[i] = f i ∧ l[i].val.length = n := by
  have := map_range_get h.1
  have hl : i < l.length := by omega
  exact ⟨hl, by simpa [hl] using this.2 i hi, h.2 _ (List.getElem_mem hl)⟩
theorem Strings.length {l k n f} (h : Strings l k n f) : l.length = k := (map_range_get h.1).1
theorem Strings.push {l k n f} (h : Strings l k n f) {s} (e : fn s = f k) (hs : s.val.length = n) : Strings (l ++ [s]) (k + 1) n f :=
  ⟨by simp [h.1, e, List.range_succ], by simpa [or_imp, forall_and, hs] using h.2⟩
theorem Strings.congr {l k n f f'} (h : Strings l k n f) (e : ∀ i < k, f i = f' i) : Strings l k n f' :=
  ⟨h.1.trans (List.map_congr_left fun i m => e i (List.mem_range.1 m)), h.2⟩

section
variable {M : Type} [AddCommMonoid M] (τ : ℕ → M)
def level (b i : ℕ) : M := ∑ j ∈ range 2048, if j / 2 ^ b = i then τ j else 0
theorem level_zero {i : ℕ} (h : i < 2048) : level τ 0 i = τ i := by simp [level, h]
theorem level_succ (b i : ℕ) : level τ (b + 1) i = level τ b (2 * i) + level τ b (2 * i + 1) := by
  rw [level, level, level, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  split_ifs <;> first | omega | simp
theorem level_end : level τ 11 0 = ∑ j ∈ range 2048, τ j :=
  sum_congr rfl fun j m => if_pos (Nat.div_eq_of_lt (mem_range.1 m))
theorem level_odd {b : ℕ} (h : b < 11) :
    ∑ i ∈ range (2 ^ (10 - b)), level τ b (2 * i + 1) = ∑ j ∈ range 2048, if j.testBit b then τ j else 0 := by
  simp only [level]
  rw [sum_comm]
  refine sum_congr rfl fun j m => ?_
  have lt : j / 2 ^ b / 2 < 2 ^ (10 - b) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ, ← pow_add, show 10 - b + (b + 1) = 11 by omega]
    exact mem_range.1 m
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases o : j / 2 ^ b % 2 = 1
  · rw [sum_eq_single_of_mem _ (mem_range.2 lt) fun i _ n => if_neg (by omega), if_pos (by omega), if_pos (by simpa)]
  · rw [if_neg (by simpa using o), sum_eq_zero fun i _ => if_neg (by omega)]
end

theorem halve_spec {τ : ℕ → ℕ → F2} {k n : ℕ} (t : alloc.vec.Vec (alloc.vec.Vec U64)) (ht : Strings t.val (2 * k) n τ) (hk : k ≤ 1024)
    (m : Usize) (hm : m.val = k) (row : alloc.vec.Vec U64) (hr : row.val.length = n) (s : alloc.vec.Vec (alloc.vec.Vec U64))
    (hs : s.val = []) : vole.expansion.Expansion.add_group_loop0_loop0 ⟨0#usize, m⟩ t row s ⦃ r s' =>
      r.val.length = n ∧ fn r = fn row + ∑ i ∈ range k, τ (2 * i + 1) ∧ Strings s'.val k n fun i => τ (2 * i) + τ (2 * i + 1) ⦄ := by
  refine index_loop _ (fun j (x : alloc.vec.Vec U64 × alloc.vec.Vec (alloc.vec.Vec U64)) => x.1.val.length = n ∧
    fn x.1 = fn row + ∑ i ∈ range j, τ (2 * i + 1) ∧ Strings x.2.val j n fun i => τ (2 * i) + τ (2 * i + 1)) _ _ _ _ (by simp)
    ⟨hr, by simp, by simp [Strings, hs]⟩ ?_ ?_
  · rintro i it it' ⟨r, s⟩ hi e ⟨h1, h2, h3⟩
    have := usize_big
    obtain ⟨l0, a0, b0⟩ := ht.get (i := 2 * i.val) (by omega)
    obtain ⟨l1, a1, b1⟩ := ht.get (i := 2 * i.val + 1) (by omega)
    have := h3.length
    dsimp only at h1 h2 h3 this
    simp only [vole.expansion.Expansion.add_group_loop0_loop0.body, e, bind_tc_ok, clone_words, alloc.vec.Vec.deref_mut, lift]
    step*
    · simp [*]
    · simp [*]
    refine ⟨_, rfl, by simp [*], ?_, ?_⟩
    · rw [sum_range_succ, ← add_assoc, ← h2, ← a1]; simp [fn, *, bit_of_xor]
    · rw [sums1_post]; refine h3.push ?_ (by simp [*])
      rw [← a0, ← a1]; simp [fn, *, bit_of_xor]
  · rintro it it' ⟨r, s⟩ e h
    simp only [vole.expansion.Expansion.add_group_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hm ▸ h⟩

/-- The sizes that the code handles, with n words in a tape. -/
structure Small (h : vole.proof.Shape) (n : ℕ) : Prop where
  (bits : h.witness_bits.val ≤ 2 ^ 24 + 2 ^ 22 + 2 ^ 10) (pads : h.pads.val ≤ 2 ^ 11)
  words : n = (h.witness_bits.val + 11 * (8 + h.pads.val + 4) + 63) / 64
theorem add_group_spec {τ : ℕ → ℕ → F2} {n : ℕ} (x : vole.expansion.Expansion) (hx : Small x.shape n)
    (t : alloc.vec.Vec (alloc.vec.Vec U64)) (ht : Strings t.val 2048 n τ) (hl : x.rows.val.length ≤ 121 ∧ x.totals.val.length ≤ 11) :
    vole.expansion.Expansion.add_group x t ⦃ y => y.shape = x.shape ∧ y.commitments = x.commitments ∧
      (∃ s, y.totals.val = x.totals.val ++ [s] ∧ s.val.length = n ∧ fn s = ∑ j ∈ range 2048, τ j) ∧
      ∃ l, y.rows.val = x.rows.val ++ l ∧ Strings l 11 n fun b => ∑ j ∈ range 2048, if j.testBit b then τ j else 0 ⦄ := by
  unfold vole.expansion.Expansion.add_group
  simp only [global_simps]
  have := usize_big
  have run : vole.expansion.Expansion.add_group_loop0 ⟨0#usize, 11#usize⟩ x t ⦃ y t' => y.shape = x.shape ∧
      y.commitments = x.commitments ∧ y.totals = x.totals ∧ Strings t'.val 1 n (level τ 11) ∧
      ∃ l, y.rows.val = x.rows.val ++ l ∧ Strings l 11 n fun b => ∑ j ∈ range 2048, if j.testBit b then τ j else 0 ⦄ := by
    refine index_loop _ (fun b (z : vole.expansion.Expansion × alloc.vec.Vec (alloc.vec.Vec U64)) => z.1.shape = x.shape ∧
      z.1.commitments = x.commitments ∧ z.1.totals = x.totals ∧ Strings z.2.val (2 ^ (11 - b)) n (level τ b) ∧
      ∃ l, z.1.rows.val = x.rows.val ++ l ∧ Strings l b n fun b => ∑ j ∈ range 2048, if j.testBit b then τ j else 0) _ _ _ _
      (by simp) ⟨rfl, rfl, rfl, ht.congr fun i h => (level_zero τ h).symm, [], by simp [Strings]⟩ ?_ ?_
    · rintro b it it' ⟨y, u⟩ hb e ⟨h1, h2, h3, h4, l, h5, h6⟩
      dsimp only at h1 h2 h3 h4 h5
      have hb : b.val < 11 := hb
      have p : 2 ^ (11 - b.val) = 2 * 2 ^ (10 - b.val) := by rw [← pow_succ']; congr 1; omega
      have : 2 ^ (10 - b.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos (by omega)
      rw [p] at h4
      have := h4.length; have := h6.length; have := hx.bits; have := hx.pads
      simp only [vole.expansion.Expansion.add_group_loop0.body, e, bind_tc_ok, h1]
      step as ⟨len, hlen⟩
      step as ⟨row, r1, r2⟩
      step as ⟨i2, _⟩
      step as ⟨i4, hi4⟩
      step with halve_spec u h4 (by omega) i4 (by scalar_tac) row (by rw [r1, hlen, hx.words]) (alloc.vec.Vec.with_capacity _ i2) rfl as ⟨r, s, s1, s2, s3⟩
      step as ⟨v, hv⟩
      refine ⟨_, rfl, rfl, h2, h3, ?_, l ++ [r], by simp [hv, h5], h6.push ?_ s1⟩
      · rw [show 11 - (b.val + 1) = 10 - b.val by omega]; exact s3.congr fun i _ => (level_succ ..).symm
      · rw [s2, fn, r2, bit_zero', zero_add, level_odd τ hb]
    · rintro it it' ⟨y, u⟩ e h
      simp only [vole.expansion.Expansion.add_group_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  step with run as ⟨y, u, h1, h2, h3, h4, l, h5, h6⟩
  obtain ⟨l0, a0, b0⟩ := h4.get (i := 0) one_pos
  step as ⟨v, hv⟩
  simp only [clone_words, bind_tc_ok]
  step as ⟨w, hw⟩
  exact ⟨h1, h2, ⟨v, by rw [hw, h3], by simpa [hv] using b0, by rw [← level_end, ← a0]; simp [hv]⟩, l, h5, h6⟩

variable {cap : ℕ} {g : Table cap} [X : Ext]
/-- The commitment and the tape of n words at node p, or zeros. -/
def leafAt (g : Table cap) (σ : ℕ) (S : ℕ → Option (Word 128)) (n p : ℕ) : ℕ × ℕ :=
  (S p).elim (0, 0) fun s => (out g (.leaf σ p s) 0 256, out g (.leaf σ p s) 256 (64 * n))
theorem expand_spec (hX : Computes X g) (σ : U128) (t : Slice (Option U128)) (p len : Usize) (hp : p.val < t.val.length) {n}
    (hn : n = (len.val + 63) / 64) (s : n ≤ 2 ^ 20 ∧ 256 + 64 * n ≤ cap) : vole.expansion.expand σ t p len ⦃ c v =>
      dig c = (leafAt g σ.val (seedsOf t.val) n p.val).1 ∧ v.val.length = n ∧
      num v.val = (leafAt g σ.val (seedsOf t.val) n p.val).2 ⦄ := by
  unfold vole.expansion.expand
  step as ⟨o, ho⟩
  have so : seedsOf t.val p.val = o.map wd := by simp [seedsOf, ho, getElem!_pos t.val p.val hp]
  cases o with
  | none =>
    step as ⟨v, v1, v2⟩
    refine ⟨?_, v1.trans hn.symm, by simp [leafAt, so, v2]⟩
    simp [leafAt, so, dig, Bytes.number, bytes, byte, List.replicate, Nat.ofDigits]
  | some s' =>
    step as ⟨w, hw⟩
    refine WP.spec_mono (hX.leaf σ p s' w (by simp; omega) (by omega)) ?_
    rintro ⟨c, v⟩ h
    simpa [leafAt, so, hw, ← hn, wd] using h
theorem tapes_spec (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) {n} (x : vole.expansion.Expansion) (hx : Small x.shape n) (σ : U128)
    (t : Slice (Option U128)) (ht : t.val.length = 45056) (i o : Usize) (hi : i.val < 11) (ho : o.val < 2048)
    (hl : x.commitments.val.length = 22528) : vole.expansion.Expansion.tapes x σ t i o ⦃ v y =>
      Strings v.val 2048 n (fun j => bit (leafAt g σ.val (seedsOf t.val) n (22528 + 11 * (j ^^^ o.val) + i.val)).2) ∧
      y.shape = x.shape ∧ y.totals = x.totals ∧ y.rows = x.rows ∧ y.commitments.val.length = 22528 ∧
      ∀ a j, j < 2048 → dig y.commitments.val[2048 * a + j]! = if a = i.val then
        (leafAt g σ.val (seedsOf t.val) n (22528 + 11 * j + i.val)).1 else dig x.commitments.val[2048 * a + j]! ⦄ := by
  unfold vole.expansion.Expansion.tapes
  simp only [global_simps]
  have := hx.bits; have := hx.pads; have := hx.words; have := usize_big
  step as ⟨len, hlen⟩
  have xor_lt : ∀ j < 2048, j ^^^ o.val < 2048 := fun j h => Nat.xor_lt_two_pow (n := 11) h ho
  have run : vole.expansion.Expansion.tapes_loop ⟨0#usize, 2048#usize⟩ x.commitments σ t i o len
      (alloc.vec.Vec.with_capacity _ 2048#usize) ⦃ c v =>
      Strings v.val 2048 n (fun j => bit (leafAt g σ.val (seedsOf t.val) n (22528 + 11 * (j ^^^ o.val) + i.val)).2) ∧
      c.val.length = 22528 ∧ ∀ a j, j < 2048 → dig c.val[2048 * a + j]! = if a = i.val ∧ j ^^^ o.val < 2048 then
        (leafAt g σ.val (seedsOf t.val) n (22528 + 11 * j + i.val)).1 else dig x.commitments.val[2048 * a + j]! ⦄ := by
    refine index_loop _ (fun k (z : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec (alloc.vec.Vec U64)) =>
      Strings z.2.val k n (fun j => bit (leafAt g σ.val (seedsOf t.val) n (22528 + 11 * (j ^^^ o.val) + i.val)).2) ∧
      z.1.val.length = 22528 ∧ ∀ a j, j < 2048 → dig z.1.val[2048 * a + j]! = if a = i.val ∧ j ^^^ o.val < k then
        (leafAt g σ.val (seedsOf t.val) n (22528 + 11 * j + i.val)).1 else dig x.commitments.val[2048 * a + j]!) _ _ _ _
      (by simp) ⟨by simp [Strings], hl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨c, v⟩ hk e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      have hk : k.val < 2048 := hk
      have := h1.length; have := xor_lt _ hk
      simp only [vole.expansion.Expansion.tapes_loop.body, e, bind_tc_ok, global_simps]
      step as ⟨j, hj⟩
      have hj : j.val = k.val ^^^ o.val := by simp [hj]
      step as ⟨p, hp⟩
      step with expand_spec hX σ t p len (by omega) (n := n) (by omega) (by omega) as ⟨d, s, d1, s1, s2⟩
      step as ⟨i1, _⟩; step as ⟨i2, _⟩; step as ⟨_, back, _, hb⟩; step as ⟨w, hw⟩
      refine ⟨_, rfl, hw ▸ h1.push (by rw [fn, s2, hp, hj]) s1, by simp [hb, h2], fun a q hq => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq]
      by_cases c' : a = i.val ∧ q = j.val
      · rw [List.set_getElem!_eq _ _ _ _ (by omega), if_pos ⟨c'.1, by rw [c'.2, hj, Nat.xor_xor_cancel_right]; omega⟩, d1, hp, c'.2]
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), h3 a q hq]
        refine if_congr (and_congr_right fun ea => ⟨by omega, fun l => ?_⟩) rfl rfl
        by_contra n'
        exact c' ⟨ea, by rw [hj, show k.val = q ^^^ o.val by omega, Nat.xor_xor_cancel_right]⟩
    · rintro it it' ⟨c, v⟩ e h
      simp only [vole.expansion.Expansion.tapes_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  step with run as ⟨c, v, h1, h2, h3⟩
  exact ⟨h1, h2, fun a j hj => by simpa [xor_lt j hj] using h3 a j hj⟩
end VrfRefine.Rotatable
