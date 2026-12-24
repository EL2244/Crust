import VrfRefine.Rotatable.Proof.Groups
/-! # The expansion, by numbers -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset

structure Expanded (x : vole.expansion.Expansion) (n : ℕ) (com : ℕ → ℕ → ℕ) (tot row : ℕ → ℕ → F2) : Prop where
  (small : Small x.shape n) (length : x.commitments.val.length = 22528)
  coms : ∀ i < 11, ∀ j < 2048, dig x.commitments.val[2048 * i + j]! = com i j
  (totals : Strings x.totals.val 11 n tot) (rows : Strings x.rows.val 121 n row)
theorem Strings.append {l l' k k' n f f'} (h : Strings l k n f) (h' : Strings l' k' n f') (e : ∀ i < k', f (k + i) = f' i) :
    Strings (l ++ l') (k + k') n f :=
  ⟨by rw [List.map_append, h.1, h'.1, List.range_add, List.map_append, List.map_map]
      exact congrArg _ (List.map_congr_left fun i m => (e i (List.mem_range.1 m)).symm),
    fun s m => (List.mem_append.1 m).elim (h.2 s) (h'.2 s)⟩
def hid (c i : ℕ) : ℕ := c / 2 ^ (11 * i) % 2048
variable {cap : ℕ} {g : Table cap} [X : Ext]
theorem expansion_new_spec (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) {n} (h : vole.proof.Shape) (hh : Small h n) (σ : U128)
    (t : Slice (Option U128)) (ht : t.val.length = 45056) (c : U128) : vole.expansion.Expansion.new h σ t c ⦃ x =>
      let leaf := fun i j => leafAt g σ.val (seedsOf t.val) n (22528 + 11 * j + i)
      x.shape = h ∧ Expanded x n (fun i j => (leaf i j).1) (fun i => ∑ j ∈ range 2048, bit (leaf i (j ^^^ hid c.val i)).2)
        fun p => ∑ j ∈ range 2048, if j.testBit (p % 11) then bit (leaf (p / 11) (j ^^^ hid c.val (p / 11))).2 else 0 ⦄ := by
  unfold vole.expansion.Expansion.new
  simp only [global_simps]
  step as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) m
    (array_clone _) as ⟨v, _, hv⟩
  set leaf := fun i j => leafAt g σ.val (seedsOf t.val) n (22528 + 11 * j + i)
  refine index_loop _ (fun k (x : vole.expansion.Expansion) => x.shape = h ∧ x.commitments.val.length = 22528 ∧
    (∀ i < k, ∀ j < 2048, dig x.commitments.val[2048 * i + j]! = (leaf i j).1) ∧
    Strings x.totals.val k n (fun i => ∑ j ∈ range 2048, bit (leaf i (j ^^^ hid c.val i)).2) ∧ Strings x.rows.val (11 * k) n
      fun p => ∑ j ∈ range 2048, if j.testBit (p % 11) then bit (leaf (p / 11) (j ^^^ hid c.val (p / 11))).2 else 0) _ _ _ _
    (by simp) ⟨rfl, hv.trans hm, by simp, by simp [Strings], by simp [Strings]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2, h3, h4, h5⟩
    have hi : i.val < 11 := hi
    have := h4.length; have := h5.length
    simp only [vole.expansion.Expansion.new_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    step with tapes_spec hX hc x (h1 ▸ hh) σ t ht i o hi (by omega) h2 as ⟨u, y, u1, y1, y2, y3, y4, y5⟩
    step with add_group_spec y (y1 ▸ h1 ▸ hh) u u1 (by rw [y2, y3]; omega) as ⟨w, w1, w2, s, w3, s1, s2, l, w4, l1⟩
    refine ⟨_, rfl, by rw [w1, y1, h1], by rw [w2, y4], fun a ha j hj => ?_, ?_, ?_⟩
    · rw [w2, y5 a j hj]
      split_ifs with d
      exacts [by rw [d], h3 a (by omega) j hj]
    · rw [w3, y2]; exact h4.push (by rw [s2, ho]; rfl) s1
    · rw [w4, y3, mul_add]
      refine h5.append l1 fun b hb => ?_
      rw [show (11 * i.val + b) % 11 = b by omega, show (11 * i.val + b) / 11 = i.val by omega, ho]; rfl
  · rintro it it' x e ⟨h1, h2, h3, h4, h5⟩
    simp only [vole.expansion.Expansion.new_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h1 ▸ hh, h2, h3, h4, h5⟩

omit X
variable {x : vole.expansion.Expansion} {n com tot row}
theorem Strings.set {l k n f} (h : Strings l k n f) {i : ℕ} (s) (hs : s.val.length = n) :
    Strings (l.set i s) k n (Function.update f i (fn s)) := by
  refine ⟨map_range_of_get (by simp [h.length]) fun j hj => ?_, fun a m => ?_⟩
  · have := h.length
    by_cases e : j = i
    · rw [List.set_getElem!_eq _ _ _ _ (by omega), e, Function.update_self]
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), Function.update_of_ne e, (map_range_get h.1).2 j hj]
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    exacts [h.2 a m, hs]
theorem correct_spec (hx : Expanded x n com tot row) (c : U128) (hidden : Slice (Array U8 32#usize))
    (fix : Slice (alloc.vec.Vec U64)) (hh : hidden.val.length = 11) {m f} (hf : Strings fix.val 11 m f) (hm : m ≤ n) :
    vole.expansion.Expansion.correct x c hidden fix ⦃ y => y.shape = x.shape ∧ Expanded y n
      (fun i j => if j = hid c.val i then dig hidden.val[i]! else com i j) tot fun p => row p + bit c.val p • f (p / 11) ⦄ := by
  unfold vole.expansion.Expansion.correct
  simp only [global_simps]
  have one : vole.expansion.Expansion.correct_loop0 ⟨0#usize, 11#usize⟩ x c hidden ⦃ y => y.shape = x.shape ∧
      Expanded y n (fun i j => if j = hid c.val i then dig hidden.val[i]! else com i j) tot row ⦄ := by
    refine index_loop _ (fun k (y : vole.expansion.Expansion) => y.shape = x.shape ∧ Expanded y n
      (fun i j => if i < k ∧ j = hid c.val i then dig hidden.val[i]! else com i j) tot row) _ _ _ _ (by simp) ⟨rfl, by simpa using hx⟩ ?_ ?_
    · rintro i it it' y hi e ⟨h1, h2⟩
      have hi : i.val < 11 := hi
      have := h2.length; have := usize_big
      simp only [vole.expansion.Expansion.correct_loop0.body, e, bind_tc_ok, global_simps]
      step as ⟨o, ho⟩; step as ⟨a, ha⟩; step as ⟨i0, _⟩; step as ⟨i1, _⟩; step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, h1, h2.small, by simp [hb, h2.length], fun b hb' j hj => ?_, h2.totals, h2.rows⟩
      simp only [hb, alloc.vec.Vec.set_val_eq]
      by_cases d : b = i.val ∧ j = o.val
      · rw [List.set_getElem!_eq _ _ _ _ (by omega), if_pos ⟨by omega, by rw [d.1, d.2, ho, hid]⟩, ha, d.1,
          getElem!_pos hidden.val i.val (by omega)]
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), h2.coms b hb' j hj]
        refine if_congr (and_congr_left fun ej => ⟨by omega, fun l => ?_⟩) rfl rfl
        by_contra; exact d ⟨by omega, by rw [ej, ho, show b = i.val by omega, hid]⟩
    · rintro it it' y e ⟨h1, h2⟩
      simp only [vole.expansion.Expansion.correct_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h1, h2.small, h2.length, fun i hi j hj => by simpa [hi] using h2.coms i hi j hj, h2.totals, h2.rows⟩
  step with one as ⟨y, y1, y2⟩
  refine index_loop _ (fun k (w : vole.expansion.Expansion) => w.shape = x.shape ∧ Expanded w n
    (fun i j => if j = hid c.val i then dig hidden.val[i]! else com i j) tot
    fun p => if p < k then row p + bit c.val p • f (p / 11) else row p) _ _ _ _ (by simp) ⟨y1, by simpa using y2⟩ ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < 121 := hi
    obtain ⟨l0, a0, b0⟩ := h2.rows.get hi
    obtain ⟨l1, a1, b1⟩ := hf.get (i := i.val / 11) (by omega)
    simp only [vole.expansion.Expansion.correct_loop1.body, e, bind_tc_ok, global_simps, alloc.vec.Vec.deref_mut, lift]
    step as ⟨b, hb⟩; step as ⟨s, hs⟩
    have two : ∀ v : F2, v = 0 ∨ v = 1 := by decide
    split
    · have o : bit c.val i.val = 1 := by simpa [hs] using ‹s = true›
      step*
      · simp [*]
      refine ⟨_, rfl, h1, h2.small, h2.length, h2.coms, h2.totals, ?_⟩
      simp only [*, alloc.vec.Vec.set_val_eq]
      refine (h2.rows.set _ (by simp [*])).congr fun p _ => ?_
      by_cases d : p = i.val
      · rw [d, Function.update_self, if_pos (by omega), o, one_smul, ← a1, ← show _ = row i.val from a0.trans (if_neg (lt_irrefl _))]
        simp [fn, *, bit_of_xor]
      · rw [Function.update_of_ne d]; exact if_congr (by omega) rfl rfl
    · have o : bit c.val i.val = 0 := (two _).resolve_right (by simpa [hs] using ‹¬ s = true›)
      refine ⟨_, rfl, h1, h2.small, h2.length, h2.coms, h2.totals, h2.rows.congr fun p _ => ?_⟩
      by_cases d : p = i.val
      · simp [d, o]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' w e ⟨h1, h2⟩
    simp only [vole.expansion.Expansion.correct_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h2.small, h2.length, h2.coms, h2.totals, h2.rows.congr fun p hp => if_pos hp⟩

/-- The bits under n. -/
def lowBits (n : ℕ) (f : ℕ → F2) : ℕ → F2 := fun i => if i < n then f i else 0
theorem bit_mod' (x n : ℕ) : bit (x % 2 ^ n) = lowBits n (bit x) := funext (bit_mod x n)
theorem corrections_spec (hx : Expanded x n com tot row) (w : Slice U64) (hw : Sized x.shape.witness_bits.val w.val) :
    vole.expansion.Expansion.corrections x w ⦃ v => Strings v.val 11 w.val.length
      fun i => lowBits x.shape.witness_bits.val (tot i) + bit (num w.val) ⦄ := by
  unfold vole.expansion.Expansion.corrections
  simp only [global_simps]
  refine WP.spec_mono (append_loop _ fn (fun i => lowBits x.shape.witness_bits.val (tot i) + bit (num w.val))
    (·.val.length = w.val.length) _ _ ?_ ?_) fun r ⟨l, e, h⟩ => by rw [e]; exact h
  · intro i it it' v hi e hl
    obtain ⟨l0, a0, b0⟩ := hx.totals.get hi
    have := hx.small.words; have := usize_big; have hi : i.val < 11 := hi
    simp only [with_capacity_val, List.length_nil] at hl
    simp only [vole.expansion.Expansion.corrections_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    unfold Sized at hw
    step as ⟨t, ht⟩
    step as ⟨u, u1, u2⟩
    · simp [*]; omega
    unfold Sized at u1
    step as ⟨s, s1, s2⟩
    · simp [*]
    step as ⟨r, hr⟩
    exact ⟨_, _, rfl, hr, by rw [← a0]; simp [fn, *, bit_of_xor, bit_mod'], by simp [*]⟩
  · intro it it' v e; simp [vole.expansion.Expansion.corrections_loop.body, e]
theorem fn_take (v : List U64) (k : ℕ) : bit (num (v.take k)) = lowBits (64 * k) (bit (num v)) := funext fun i => by
  simp only [lowBits, bit_num]
  split_ifs with h
  · rw [List.getElem!_take_of_lt _ _ _ (by omega)]
  · rw [List.getElem!_default _ _ (by simp; omega)]; simp [bit, default]
theorem label_spec (hx : Expanded x n com tot row) (f : U128) : vole.expansion.Expansion.label x f ⦃ v =>
    Sized x.shape.witness_bits.val v.val ∧ fn v = lowBits x.shape.witness_bits.val (∑ p ∈ range 121, bit f.val p • row p) ⦄ := by
  unfold vole.expansion.Expansion.label
  simp only [global_simps]
  have := hx.small.words
  step as ⟨z, z1, z2⟩
  set k := (x.shape.witness_bits.val + 63) / 64
  refine WP.spec_bind (sum_loop _ fn (fun p => lowBits (64 * k) (bit f.val p • row p)) (·.val.length = k) 121#usize z z1 ?_ ?_) fun s ⟨s1, s2⟩ => ?_
  · intro i it it' v hi e hl
    have hi : i.val < 121 := hi
    obtain ⟨l0, a0, b0⟩ := hx.rows.get hi
    simp only [vole.expansion.Expansion.label_loop.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨b, hb⟩; step as ⟨s, hs⟩
    have two : ∀ v : F2, v = 0 ∨ v = 1 := by decide
    split
    · have o : bit f.val i.val = 1 := by simpa [hs] using ‹s = true›
      step as ⟨r, hr⟩; step as ⟨w, hw⟩
      have : w.val ≤ r.val.length := by rw [hr, b0, hw]; omega
      step as ⟨r', r1, r2⟩
      have : r'.val.length ≤ v.slice.val.length := by simp only [slice_val, hl]; scalar_tac
      step as ⟨u, u1, u2⟩
      refine ⟨_, rfl, ?_, by simp [*]⟩
      rw [o, one_smul, ← a0]; simp [fn, *, bit_of_xor, fn_take, k]
    · have o : bit f.val i.val = 0 := (two _).resolve_right (by simpa [hs] using ‹¬ s = true›)
      exact ⟨_, rfl, by funext j; simp [o, lowBits], hl⟩
  · intro it it' v e; simp [vole.expansion.Expansion.label_loop.body, e]
  step as ⟨r, r1, r2⟩
  · simp [s2, k]
  refine ⟨r1, funext fun j => ?_⟩
  have := congrFun s1 j
  simp only [fn, z2, bit_zero', zero_add, Finset.sum_apply, lowBits] at this
  simp only [fn, r2, bit_mod, deref_val, this, lowBits, Finset.sum_apply]
  split_ifs with h h'
  exacts [rfl, by omega, rfl]
end VrfRefine.Rotatable
