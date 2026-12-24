import VrfRefine.AsconRing.Proof.ParseRead
/-! # Writing proofs -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 40000
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open proof primitives.field primitives.bits

/-- x has L bytes and holds the k low bits of n. -/
structure Upto (n L k : ℕ) (x : List U8) : Prop where (size : x.length = L) (eq : bnum x = n % 2 ^ k)
variable {n L k : ℕ}
theorem Upto.zero (n L : ℕ) : Upto n L 0 (List.replicate L 0#u8) := ⟨by simp, by simp [Nat.mod_one]⟩
theorem Upto.cast {x k'} (h : Upto n L k x) (e : k = k' := by first | omega | simp <;> omega) : Upto n L k' x := e ▸ h
theorem Upto.skip {x l} (h : Upto n L k x) (e : cut n k l = 0) : Upto n L (k + l) x := ⟨h.size, h.eq.trans (AsconRing.skip e)⟩
theorem Upto.next {x y : List U8} (h : Upto n L k x) {l w s k' : ℕ} (e : y.length = x.length ∧ bnum y = bnum x ||| w <<< s)
    (hs : s = k) (hw : w = cut n k l) (hk : k' = k + l) : Upto n L k' y :=
  ⟨e.1.trans h.size, by rw [e.2, h.eq, hs, hw, hk, grow]⟩
theorem Upto.write {x : Slice U8} (h : Upto n L k x.val) (s l : Usize) (w : U64) (hs : s.val = k) (hw : w.val = cut n k l.val)
    (b : k + l.val ≤ 8 * L) (hL : L ≤ 4428) (hl : l.val ≤ 64) : write x s l w ⦃ y => Upto n L (k + l.val) y.val ⦄ := by
  have := h.size; have := @usize_big
  exact spec_mono (write_spec x s l w (by omega) (by omega) hl) fun y e => h.next e hs (by rw [hw]; exact Nat.mod_mod _ _) rfl
theorem Upto.block {x : Slice U8} (h : Upto n L k x.val) (s : Usize) (w : U128) (hs : s.val = k) (hw : w.val = cut n k 128)
    (b : k + 128 ≤ 8 * L) (hL : L ≤ 4428) : write_block x s w ⦃ y => Upto n L (k + 128) y.val ⦄ := by
  have := h.size; have := @usize_big
  exact spec_mono (write_block_spec x s w (by omega) (by omega)) fun y e => h.next e hs hw rfl
theorem Upto.words {x : Slice U8} (h : Upto n L k x.val) (s : Usize) {N : Usize} (w : Array U64 N) (hs : s.val = k)
    (hw : words w.val = cut n k (64 * N.val)) (b : k + 64 * N.val ≤ 8 * L) (hL : L ≤ 4428) :
    write_words x s w.to_slice ⦃ y => Upto n L (k + 64 * N.val) y.val ⦄ := by
  have := h.size; have := @usize_big
  exact spec_mono (write_words_spec x s _ (by simp; omega) (by simp; omega)) fun y e => h.next e hs (by simpa using hw) rfl
theorem Upto.back {N : Usize} {x : Slice U8} (h : Upto n N.val k x.val) (a : Array U8 N) : Upto n N.val k (a.from_slice x).val := by
  rwa [Array.from_slice_val _ _ h.size]
theorem Upto.correction {x : Slice U8} (h : Upto n L k x.val) (s : Usize) (w : Array U64 19#usize) (hs : s.val = k)
    (hw : AsconRing.words w.val = cut n k 1195) (b : k + 1195 ≤ 8 * L) (hL : L ≤ 4428) :
    write_correction x s w ⦃ y => Upto n L (k + 1195) y.val ⦄ := by
  have := @usize_big
  unfold write_correction write_correction_loop
  simp only [WITNESS_BITS_eq, bind_tc_ok]
  refine index_loop _ (fun j (y : Slice U8) => Upto n L (k + j) y.val) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' y hi e hy
    simp only [write_correction_loop.body, e, bind_tc_ok]
    have hi : i.val < 1195 := hi
    step as ⟨p, hp⟩
    step as ⟨t, ht⟩
    step with hy.write p 1#usize t (by omega) (by rw [ht, hw, testBit_cut]; simp [cut, hi, shift_mod_two]) (by simp; omega) hL (by simp) as ⟨z, hz⟩
    exact ⟨_, rfl, hz.cast⟩
  · intro it it' w e hw
    simp only [write_correction_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
theorem Upto.first {x : Slice U8} (h : Upto n L k x.val) (s : Usize) {f} (hs : s.val = k) (hf : First n k f)
    (b : k + 8 * 2112 ≤ 8 * L) (hL : L ≤ 4428) : FirstMessage.write f x s ⦃ y => Upto n L (k + 8 * 2112) y.val ⦄ := by
  have := @usize_big
  have l0 : FirstMessage.write_loop0 ⟨0#usize, 11#usize⟩ f x s ⦃ g y => g = f ∧ Upto n L (k + 8 * 1644) y.val ⦄ := by
    unfold FirstMessage.write_loop0
    refine index_loop _ (fun j (y : Slice U8) => Upto n L (k + 1195 * j) y.val) _ _ _ _ (by simp) h ?_ ?_
    · intro i it it' y hi e hy
      simp only [FirstMessage.write_loop0.body, e, bind_tc_ok, WITNESS_BITS_eq]
      have hi : i.val < 11 := hi
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨t, ht⟩
      step with hy.correction q t (by omega) (by rw [ht, ← getElem!_pos, hf.fix _ hi]) (by omega) hL as ⟨z, hz⟩
      exact ⟨_, rfl, hz.cast⟩
    · intro it it' w e hw
      simp only [FirstMessage.write_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, ((hw.cast : Upto n L (k + 11 * 1195) _).skip hf.pad.symm).cast⟩
  unfold FirstMessage.write
  simp only [params.GROUPS, params.PRODUCTS]
  step with l0 as ⟨g, x', hg, h'⟩
  subst hg
  unfold FirstMessage.write_loop1
  refine index_loop _ (fun j (y : Slice U8) => Upto n L (k + 8 * 1644 + 12 * j) y.val) _ _ _ _ (by simp) h' ?_ ?_
  · intro i it it' y hi e hy
    simp only [FirstMessage.write_loop1.body, e, bind_tc_ok, MASKS_eq, GARBLED_eq]
    have hi : i.val < 312 := hi
    step as ⟨o, ho⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨t, ht⟩
    step with hy.write q 12#usize t (by omega) (by rw [ht, ← getElem!_pos, hf.garbled _ hi]; rfl) (by simp; omega) hL
      (by simp) as ⟨z, hz⟩
    exact ⟨_, rfl, hz.cast⟩
  · intro it it' w e hw
    simp only [FirstMessage.write_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw.cast⟩
theorem Upto.elements {x : Slice U8} (h : Upto n L k x.val) (s : Usize) {N : Usize} (w : Array Gf128 N) (hs : s.val = k)
    (hw : ∀ i < N.val, w.val[i]!.val = cut n (k + 128 * i) 128) (b : k + 128 * N.val ≤ 8 * L) (hL : L ≤ 4428) :
    write_elements x s w.to_slice ⦃ y => Upto n L (k + 128 * N.val) y.val ⦄ := by
  have := @usize_big
  unfold write_elements write_elements_loop
  refine index_loop _ (fun j (y : Slice U8) => Upto n L (k + 128 * j) y.val) _ _ _ _ (by simp) h ?_ ?_
  · intro i it it' y hi e hy
    simp only [write_elements_loop.body, e, bind_tc_ok]
    have hi : i.val < N.val := by simpa using hi
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨t, ht⟩
    step with hy.block q t (by omega) (by rw [ht, ← getElem!_pos, ← hw _ hi]; simp) (by omega) hL as ⟨z, hz⟩
    exact ⟨_, rfl, hz.cast⟩
  · intro it it' w e hw
    simp only [write_elements_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hw⟩
theorem Upto.opening {x : Slice U8} (h : Upto n 4428 (8 * 2360) x.val) {o} (ho : Last n o) :
    Opening.write o x ⦃ y => Upto n 4428 (8 * 4424) y.val ⦄ := by
  have := @usize_big
  have := ho.size
  have l0 : Opening.write_loop0 ⟨0#usize, o.seeds.len⟩ o.seeds x ⦃ y => Upto n 4428 (8 * 4056) y.val ⦄ := by
    unfold Opening.write_loop0
    refine index_loop _ (fun j (y : Slice U8) => Upto n 4428 (8 * 2360 + 128 * j) y.val) _ _ _ _ (by simp) h.cast ?_ ?_
    · intro i it it' y hi e hy
      simp only [Opening.write_loop0.body, e, bind_tc_ok, SEEDS_eq, alloc.vec.Vec.index_slice_index]
      rw [vec_len_val] at hi
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨t, ht⟩
      step with hy.block q t (by omega) (by rw [ht, ← getElem!_pos, ho.seeds _ (by omega)]) (by omega) le_rfl as ⟨z, hz⟩
      exact ⟨_, rfl, hz.cast⟩
    · intro it it' w e hw
      simp only [Opening.write_loop0.body, e, bind_tc_ok]
      rw [vec_len_val] at hw
      refine (spec_ok _).2 ⟨_, rfl, (Nat.le_induction (P := fun j _ => j ≤ 106 → Upto n 4428 (8 * 2360 + 128 * j) w.val)
        (fun _ => hw) (fun j hj ih hl => ((ih (by omega)).skip (l := 128) ?_).cast) 106 this le_rfl).cast⟩
      rw [← ho.seeds j hl, getElem!_neg _ _ (by omega), default_val]
  have l1 : ∀ x : Slice U8, Upto n 4428 (8 * 4056) x.val →
      Opening.write_loop1 ⟨0#usize, 11#usize⟩ o.hidden_commitments x ⦃ y => Upto n 4428 (8 * 4408) y.val ⦄ := fun x h => by
    unfold Opening.write_loop1
    refine index_loop _ (fun j (y : Slice U8) => Upto n 4428 (8 * 4056 + 256 * j) y.val) _ _ _ _ (by simp) h.cast ?_ ?_
    · intro i it it' y hi e hy
      simp only [Opening.write_loop1.body, e, bind_tc_ok, COMMITMENTS_eq, lift]
      have hi : i.val < 11 := hi
      step as ⟨t, ht⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step with hy.words q t (by omega) (by rw [ht, ← getElem!_pos, ho.hidden _ hi]; rfl) (by simp; omega) le_rfl as ⟨z, hz⟩
      exact ⟨_, rfl, hz.cast⟩
    · intro it it' w e hw
      simp only [Opening.write_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hw.cast⟩
  unfold Opening.write
  simp only [params.GROUPS, CHALLENGE_eq, voleith.challenge.Challenge.bits, bind_tc_ok]
  step with l0 as ⟨y, hy⟩
  step with l1 y hy as ⟨z, hz⟩
  exact hz.block _ _ rfl ho.chal (by omega) le_rfl
theorem Upto.slice {N : Usize} {a : Array U8 N} (h : Upto n L k a.val) : Upto n L k a.to_slice.val := by rwa [to_slice_val]
theorem Lays.write {p} (h : Lays n p) : proof.Proof.to_bytes p ⦃ b => bnum b.val = n % 2 ^ (8 * 4428) ⦄ := by
  unfold proof.Proof.to_bytes
  simp only [FIRST_MESSAGE_eq, SALT_eq, ALPHA_eq, POLYNOMIAL_eq, COUNTER_eq, bind_tc_ok, lift, Array.to_slice_mut]
  have h0 : Upto n 4428 0 (Array.repeat 4428#usize 0#u8).val := by rw [Array.repeat_val]; exact Upto.zero _ _
  refine spec_bind (h0.slice.words _ _ rfl h.value (by simp) le_rfl) fun _ h1 => ?_
  refine spec_bind ((h1.back _).slice.block _ _ rfl h.salt (by simp) le_rfl) fun _ h2 => ?_
  refine spec_bind ((h2.back _).slice.first _ rfl h.first (by simp) le_rfl) fun _ h3 => ?_
  refine spec_bind ((h3.back _).slice.elements _ _ rfl h.α (by simp) le_rfl) fun _ h4 => ?_
  refine spec_bind ((h4.back _).slice.elements _ _ rfl h.a (by simp) le_rfl) fun _ h5 => ?_
  refine spec_bind ((Upto.back (N := 4428#usize) h5 _).slice.opening h.last) fun _ h6 => ?_
  refine spec_bind ((Upto.back (N := 4428#usize) h6 _).slice.write _ _ _ rfl ((U32.cast_U64_val_eq _).trans h.ctr) (by simp) le_rfl
    (by simp)) fun _ h7 => ?_
  exact (spec_ok _).2 (h7.back _).eq
theorem First.write {f} (h : First n 0 f) : FirstMessage.to_bytes f ⦃ b => bnum b.val = n % 2 ^ (8 * 2112) ⦄ := by
  unfold FirstMessage.to_bytes
  simp only [bind_tc_ok, lift, Array.to_slice_mut]
  have h0 : Upto n 2112 0 (Array.repeat 2112#usize 0#u8).val := by rw [Array.repeat_val]; exact Upto.zero _ _
  refine spec_bind (h0.slice.first _ rfl h (by simp) (by simp)) fun _ h1 => ?_
  exact (spec_ok _).2 (Upto.back (N := 2112#usize) h1 _).eq
end VrfRefine.AsconRing
