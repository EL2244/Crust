import VrfRefine.LatticeVrf.Proof.Pack
import VrfRefine.LatticeVrf.Proof.FunctionSums
import VrfRefine.LatticeVrf.Proof.FunctionInput
import Vrf.Lattice.Proof.Claims.Pack
/-! # The input's vector, Dot and Out -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
variable [X : Ext] {g : Oracle} (V : Views X g)
omit X in
theorem rank_spec : params.RANKS.index_usize 6#usize ⦃ r => r.val = 36 ⦄ := by
  step as ⟨r, hr⟩
  simp [hr, params.RANKS]
omit X in
theorem Q_cast : (cat1.Q : ℤ) = 2 ^ 200 := Nat.cast_pow 2 200
theorem input_new_spec (k : keys.PublicKey) (pk) (h : V.Keyed k.hash pk) (x : Slice U8) : function.HashedInput.new k x ⦃ r =>
    IsInput V r pk (input x) (inputVec cat1 (g (hashIn cat1 pk (input x) 0 []))) ⦄ := by
  unfold function.HashedInput.new
  refine WP.spec_bind (V.withInput _ _ x h) fun h' hh => ?_
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind (V.stream _ _ _ _ _ hh) fun s hs => ?_
  rw [show byte hash.INPUT = 0 by simp [hash.INPUT, byte], show bytes (Std.Array.empty U8).to_slice.val = [] by simp [Std.Array.empty]] at hs
  generalize g _ = f at hs ⊢
  refine WP.spec_bind rank_spec fun i hi => ?_
  refine WP.spec_bind (alloc.vec.from_elem_spec _ _ _ ?_) fun b hb => ?_
  · have c {T N} (I : core.clone.Clone T) (e : ∀ x, I.clone x = ok x) (a : Array T N) : (core.clone.CloneArray N I).clone a = ok a := by
      obtain ⟨a', e, rfl⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec I a fun _ _ => e _)
      exact e
    exact c _ (c _ fun _ => rfl) _
  refine WP.spec_bind rank_spec fun j hj => ?_
  have := degree_val
  step as ⟨n, hn⟩
  refine WP.spec_bind (draw_input_spec V s f hs b (hb.2.trans hi) n (by rw [hn, hj, degree_val])) ?_
  rintro r ⟨h1, h2⟩
  have e (l : Fin cat1.n6) (u : Fin 256) : inputVec cat1 f l u = word f (25 * (256 * l + u)) 25 := by
    have : l.val < 36 := l.isLt
    rw [← uniform_whole f (by omega), inputVec, Vec.of_apply, zero_add]
  refine (WP.spec_ok _).2 ⟨hh, h1, fun l u => ?_, fun l u j hj => ?_⟩
  · have := word_lt f (25 * (256 * l + u)) 25
    rw [e]; omega
  · have : l.val < 36 := l.isLt
    have := h2 (256 * l + u) (by omega) j hj
    rw [entry, show (256 * l.val + u.val) / 256 = l by omega, show (256 * l.val + u.val) % 256 = u by omega] at this
    rw [e]; exact_mod_cast this
theorem dot_spec {h pk x b} (hi : IsInput V h pk x b) (z : Slice Poly) (hl : z.val.length = 36) (hz : Within (-2 ^ 23) (2 ^ 23) z.val) :
    h.dot z ⦃ w => value w = dot cat1 b (vec _ z.val) ⦄ := by
  unfold function.HashedInput.dot function.HashedInput.dot_loop1
  have hh : Limbs h := ⟨hi.length, fun l hl j hj n hn => by
    have := hi.limbs ⟨l, hl⟩ ⟨n, hn⟩ j hj
    rw [limb, this]; omega⟩
  refine WP.spec_bind rank_spec fun n hn => ?_
  refine WP.spec_bind (dot_outer_spec h hh z _ n hn hl hz fun i hi j hj => ?_) fun s hs => ?_
  · simp [cell, hi, hj, -List.reduceReplicate]
  have := scalars_val
  refine WP.spec_mono (fill_loop _ (fun i v => (num v : ℤ) = (∑ j ∈ Finset.range 8, 2 ^ (25 * j) * cell s i j) % 2 ^ 200)
    _ _ _ (by simp) (by scalar_tac) ?_ ?_) ?_
  · intro i it it' x _ hn e _ _
    simp only [function.HashedInput.dot_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    refine WP.spec_bind (join_limbs_spec a) fun u hu => ?_
    step as ⟨y, hy⟩
    exact ⟨u, by rw [hu, get_bang ha]; rfl, by rw [hy]⟩
  · intro it it' x e
    simp only [function.HashedInput.dot_loop1.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  rintro w ⟨hw, -⟩
  funext i
  have i4 : i.val < 4 := i.isLt
  have eb (l : Fin cat1.n6) : b l = ∑ j ∈ Finset.range 8, (2 ^ (25 * j) : ℤ) • poly (limb h l j) := by
    ext u
    have := hi.range l u
    rw [Digest.Poly.sum_apply, Finset.sum_congr rfl fun j hj => by
      rw [smul_apply', poly, Digest.Poly.of_apply, limb, hi.limbs l u j (Finset.mem_range.1 hj)]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  rw [value, hw _ (by simp) (by omega), dot, Q_cast, at'_of_lt _ (by omega), Digest.Poly.sum_apply]
  congr 1
  rw [Finset.sum_congr rfl fun j hj => by rw [hs _ i4 j (Finset.mem_range.1 hj), Finset.mul_sum], Finset.sum_comm, Finset.sum_range]
  refine Finset.sum_congr rfl fun (l : Fin cat1.n6) _ => ?_
  rw [eb, Finset.sum_mul, Digest.Poly.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, smul_apply', term, at'_of_lt _ (by omega), mul_comm (poly _)]
  rfl
omit X in
theorem scale_spec (w : u256.U256) : function.scale_to_digits w ⦃ r => num r = num w * 45045 % 2 ^ 256 / 2 ^ 166 ⦄ := by
  unfold function.scale_to_digits
  have := value_bits_val
  have : params.DIGIT_BITS.val = 34 := by simp [params.DIGIT_BITS]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hv, hu, show i.val = 166 by omega]
  simp [params.COFACTOR]
omit X in
theorem scale_eq (x : ℤ) : 2 ^ cat1.β * x / 2 ^ 200 = x / 2 ^ 166 := by
  rw [show cat1.β = 34 by rfl]; omega
omit X in
theorem digit_eq (n : ℕ) (h : (n : ℤ) < 2 ^ 200) :
    ((n * 45045 % 2 ^ 256 / 2 ^ 166 % 2 ^ 34 : ℕ) : ℤ) = 2 ^ cat1.β * (J * n % cat1.Q) / cat1.Q := by
  rw [Q_cast, Claims.top_eq _ (by positivity), scale_eq, show cat1.β = 34 by rfl, J, Nat.mod_eq_of_lt (b := 2 ^ 256) (by omega),
    mul_comm, Int.natCast_mod, Int.natCast_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat (n := 2)]
theorem output_spec {h pk x b} (hi : IsInput V h pk x b) (w) (hw : ∀ i, value w i < 2 ^ 200) :
    h.output w ⦃ y => fixed 32 y.val = output (g (hashIn cat1 pk x 2 (digits cat1 (value w)))) ⦄ := by
  unfold function.HashedInput.output function.HashedInput.output_loop
  have := scalars_val
  have h34 : params.DIGIT_BITS.val = 34 := by simp [params.DIGIT_BITS]
  refine WP.spec_bind (fill_loop _ (fun i (v : I64) => v.val = (num w.val[i]! * 45045 % 2 ^ 256 / 2 ^ 166 % 2 ^ 34 : ℕ))
    _ _ _ (by simp) (by scalar_tac) ?_ ?_) ?_
  · intro i it it' x _ hn e _ _
    simp only [function.HashedInput.output_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    refine WP.spec_bind (scale_spec a) fun u hu => ?_
    step as ⟨d, hd⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    rw [h34] at hd
    exact ⟨v, by rw [hv, hcast64 _ (by omega), hd, hu, get_bang ha]; simp, by rw [hy]⟩
  · intro it it' x e
    simp only [function.HashedInput.output_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  rintro d ⟨hd, -⟩
  simp only [lift, bind_tc_ok]
  have l4 : d.val.length = 4 := d.property
  have c34 : (UScalar.cast .Usize params.DIGIT_BITS).val = 34 := by simp [h34]
  refine WP.spec_bind (pack_spec _ _ _ (by omega) (by simp [c34]) (fun x hx => ?_) (by simp [c34])) fun p hp => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := hd i (by simp) (by simp at hi; omega)
    rw [c34, get_bang rfl, Array.val_to_slice, this]; omega
  have e : bytes p.deref.val = digits cat1 (value w) := by
    rw [deref_val, hp, c34, digits, top]
    refine (List.nil_append _).trans (congrArg _ (List.ext_getElem (by simp; rfl) fun i h1 h2 => ?_))
    have i4 : i < 4 := by simpa using h1
    have := hw ⟨i, i4⟩
    rw [List.getElem_map, ← getElem!_pos d.to_slice.val i (by simpa using h1), Array.val_to_slice, hd i (by simp) (by omega),
      List.getElem_ofFn, digit_eq _ this]
    rfl
  refine WP.spec_bind (V.stream _ _ _ _ _ hi.hash) fun s hs => ?_
  rw [e, show byte hash.OUTPUT = 2 by simp [hash.OUTPUT, byte]] at hs
  generalize g _ = f at hs ⊢
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine WP.spec_bind (V.fill s f 0 _ hs (by simp)) ?_
  rintro ⟨_, y⟩ ⟨-, hy⟩
  rw [show (Array.repeat 32#usize 0#u8).to_slice.val.length = 32 by simp] at hy
  simp only [uncurry_apply_pair, WP.spec_ok]
  rw [Array.from_slice_val _ _ (by rw [← bytes_length, hy, read_length]; rfl), fixed, hy, read, fix_ofFn]
  funext i
  have : i.val < cat1.stream := i.isLt.trans (by decide)
  simp [output, word, this]
end VrfRefine.LatticeVrf
