import VrfRefine.AsconVrf.Proof.Tags
/-! # Values, tags and labels of the masks -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf bit_xor bit_of_lt)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire)
open VrfRefine.Primitives (el)
open VrfRefine.Vole
open Gadget Shape
open lean lean.vole lean.masks
variable {s : Size} {p : lean.params.Params}

theorem masks_count : lean.MASKS ⦃ r => r.val = 12 ⦄ := by
  have : ascon.constraints.DEGREE.val = 9 := by unfold ascon.constraints.DEGREE; rfl
  have : lean.LINES.val = 4 := by unfold lean.LINES; rfl
  unfold lean.MASKS lean.DEGREE_MASKS; step*
theorem products_val : crt.PRODUCTS.val = 312 := by unfold crt.PRODUCTS; rfl
theorem start_bounds (i : Fin s.τ) : i ≤ Size.start s i ∧ Size.start s i + (s.G.n i + 1) + (s.τ - 1 - i) ≤ s.b := by
  revert i; cases s <;> decide +kernel
theorem depth_sum : ∑ i, Crt.depth s.τ s.b i = s.b := by cases s <;> decide +kernel
/-- The bits before tree k. -/
def before (s : Size) (k : ℕ) : ℕ := if h : k < s.τ then Size.start s ⟨k, h⟩ else s.b
theorem cast128 {ty} (x : UScalar ty) (h : ty.numBits ≤ 128) : (UScalar.cast .U128 x).val = x.val :=
  (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt (x.hBounds.trans_le (Nat.pow_le_pow_right two_pos h)))

theorem sum_chal' {M : Type} [AddCommMonoid M] (I : Fintype {q : s.G.Pos // s.G.lead q.1}) (f : ℕ → M) :
    ∑ q ∈ @Finset.univ _ I, f (chalAt s q) = ∑ k ∈ Finset.range s.b, f k := by convert sum_chal s f
theorem label_eq {S : Shape} (r : S.Rows) (e) : label r e = ∑ q, S.g e q • S.cut (r q.1).1 := by simp [label]
theorem sum_el {n : ℕ} (y : Fin n → F2) (k : U128) (h : k.val < 2 ^ n) (e : ∀ t, y t = bit k.val t) :
    ∑ t, y t • Gf.ofWord (2 ^ t.val) = el k := by
  rw [← ofWord_val k, ofWord_sum h, Finset.sum_range]; simp only [e]
theorem tree_at (hp : size p = s) (i : Usize) (h : i.val < s.τ) {d : ℕ} (hd : s.G.n ⟨_, h⟩ + 1 = d) :
    p.tree i ⦃ t => t.depth.val = d ∧ t.first_bit.val = Size.start s ⟨_, h⟩ ⦄ := spec_mono (tree_spec hp i h) fun _ t => ⟨t.2.1.trans hd, t.2.2⟩
theorem residues_spec (hp : size p = s) (l : Slice Share) {r} (h : TotalsIs s l.val r) (n m : Usize) (hn : n.val = s.τ) (k) (hm : mno _ k = m.val) :
    values_loop0_loop0 ⟨0#usize, n⟩ p l m 0#u128 ⦃ x => ∀ q : s.G.Pos, bit x.val (Crt.pos q) = (r q.1).2 k q.2 ⦄ := by
  have hm' := mno_lt s _ k
  obtain ⟨-, -, -, b1, -, -, -, b2⟩ := s.bounds Unit
  unfold values_loop0_loop0
  refine index_loop _ (fun i (x : U128) => (∀ q : s.G.Pos, q.1 < i → Crt.pos q < before s i ∧ bit x.val (Crt.pos q) = (r q.1).2 k q.2) ∧
    ∀ j, before s i ≤ j → bit x.val j = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hl := h.1
    have hi' : i.val < s.τ := by omega
    have sh := (h.2 ⟨_, hi'⟩).2 k
    have sb := start_bounds ⟨_, hi'⟩
    have e0 : before s i.val = Size.start s ⟨_, hi'⟩ := dif_pos hi'
    have e1 : before s (i.val + 1) = Size.start s ⟨_, hi'⟩ + (s.G.n ⟨_, hi'⟩ + 1) := (start_succ ⟨_, hi'⟩).symm
    unfold values_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.lift]
    step with sget as ⟨a, ha⟩
    step with aget as ⟨w, hw⟩
    step with tree_at hp i hi' rfl as ⟨t, _, ht⟩
    step as ⟨y, hy, _⟩
    rw [hm, ← ha, ← hw] at sh
    have hb (j) : bit (x ||| y).val j = bit x.val j + bit y.val j + bit x.val j * bit y.val j := by rw [UScalar.val_or, bit_or]
    have hy' (j) : bit y.val j = if before s i.val ≤ j ∧ j < 128 then bit w.val (j - before s i.val) else 0 := by
      rw [hy, size128, bit_shl_mod, cast128 _ (by simp), ht, e0]
    refine ⟨_, rfl, fun q hq => ?_, fun j hj => ?_⟩
    · by_cases c : q.1 < i.val
      · have := h1 q c
        exact ⟨by omega, by rw [hb, hy', if_neg (by omega), this.2]; simp⟩
      · obtain ⟨i', u⟩ := q
        obtain rfl : i' = ⟨_, hi'⟩ := Fin.ext (by dsimp only at c hq ⊢; omega)
        have := u.2
        rw [pos_eq_start]
        refine ⟨by omega, ?_⟩
        rw [hb, h2 _ (by omega), hy', if_pos (by omega), e0, Nat.add_sub_cancel_left, sh, dif_pos u.2]; simp
    · rw [hb, h2 _ (by omega), hy', sh, dif_neg (by omega)]; simp
  · rintro it it' x e ⟨h1, -⟩
    unfold values_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun q => (h1 q (hn ▸ q.1.2)).2⟩
@[step] theorem values_spec (hp : size p = s) (totals : Slice Share) (coins : Slice U128) {r} (h : TotalsIs s totals.val r)
    {u : (PP s).S.Mask → Blk} (hl : 12 ≤ coins.val.length) (hu : ∀ m, blk coins.val[mno _ m]! = u m) :
    values p totals coins ⦃ a => MasksIs s a fun m => mask (fun q => (r q.1.1).2 m q.1.2) fun x => u m ((PP s).sno x) ⦄ := by
  obtain ⟨-, -, b0, b1, -⟩ := s.bounds Unit
  unfold values
  step as ⟨l, l1, l2⟩
  step as ⟨z, _, _⟩
  step with masks_count as ⟨n, hn⟩
  unfold values_loop0
  refine spec_mono (fill_loop _ (fun j (y : U128) => ∀ m, mno (PP s) m = j →
      el y = mask (S := s.G) (fun q => (r q.1.1).2 m q.1.2) fun x => u m ((PP s).sno x)) _ _ _ (by simp) (by simp [hn]) ?_ ?_)
    fun x hx m => hx.1 _ (by simp) (hn ▸ mno_lt s _ m) m rfl
  · intro i it it' x _ hi e _ _
    obtain ⟨m, hm⟩ := mno_onto s (Slice U8) (k := i.val) (by omega)
    unfold values_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨t, ht⟩
    step with residues_spec hp totals h t i ht m hm as ⟨w, hw⟩
    step with sget as ⟨c, hc⟩
    step as ⟨c', hc'⟩
    step as ⟨b, hb⟩
    step as ⟨b', hb'⟩
    step as ⟨k, hk⟩
    step with combine_spec l.deref w (by rw [deref_val]; omega) as ⟨y, _, hy⟩
    step as ⟨y', hy'⟩
    refine spec_bind (modulus_spec hp) fun o ho => ?_
    step as ⟨o', ho'⟩
    step as ⟨k', hk'⟩
    step as ⟨g, hg⟩
    step as ⟨g', hg'⟩
    step as ⟨a, ha⟩
    refine ⟨g', fun m' hm' => ?_, by rw [ha]⟩
    obtain rfl := mno_injective s _ (hm.trans hm'.symm)
    rw [hg', hg, hy', hy, ho', hk', deref_val, l1, ← sum_chal s]
    have A : s.G.lift (fun q => (r q.1.1).2 m q.1.2) = ∑ q, bit w.val (chalAt s q) • el l.val[chalAt s q]! :=
      Eq.trans (l2 _) (Finset.sum_congr rfl fun q _ => by rw [chalAt, hw])
    have B : s.G.free (fun x => u m ((PP s).sno x)) = el o * el k := by
      refine Eq.trans (ho _) (congrArg (HMul.hMul (el o)) (sum_el _ k
        (by rw [hk, depth_sum, hb', hb]; exact Nat.mod_lt _ (by positivity)) fun t => Eq.symm ?_))
      have := t.2.trans_eq (congrArg (128 - ·) depth_sum)
      rw [hk, bit_mod, if_pos (by omega), hc', hc, ← hm, ← hu]; rfl
    exact (congrArg₂ (· + ·) A B).symm
  · intro it it' x e
    unfold values_loop0.body
    simp [e]

theorem shares_sum (a : Array U16 312#usize) (w : Array U128 312#usize) (m : Usize) (hm : m.val < 12) :
    recombine_loop0_loop0 ⟨0#usize, crt.PRODUCTS⟩ a w m 0#u128 ⦃ x => el x = ∑ e ∈ Finset.range 312, bit a.val[e]!.val m.val • el w.val[e]! ⦄ := by
  have := products_val
  unfold recombine_loop0_loop0
  refine index_loop _ (fun k x => el x = ∑ e ∈ Finset.range k, bit a.val[e]!.val m.val • el w.val[e]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    unfold recombine_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.lift]
    step with aget as ⟨x, hx⟩
    step with aget as ⟨y, hy⟩
    step as ⟨c, hc⟩
    step as ⟨k, hk⟩
    refine ⟨_, rfl, ?_⟩
    rw [el_xor, hr, Finset.sum_range_succ, hk, bit_smul, hc, cast128 _ (by simp), hx, hy]
    split <;> simp
  · intro it it' r e hr
    unfold recombine_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [this] at hr⟩
theorem shifted_rows (l : Slice Share) (m a d : Usize) (hm : m.val < 12) (hd : d.val ≤ 128) (h : a.val + d.val ≤ l.val.length) :
    recombine_loop0_loop1_loop0 ⟨0#usize, d⟩ l m a 0#u128 ⦃ x => ∀ j < 128, bit x.val j =
      ∑ t ∈ Finset.range d.val, if t ≤ j then bit l.val[a.val + t]!.masks.val[m.val]!.val (j - t) else 0 ⦄ := by
  unfold recombine_loop0_loop1_loop0
  refine index_loop _ (fun k (x : U128) => ∀ j < 128, bit x.val j =
    ∑ t ∈ Finset.range k, if t ≤ j then bit l.val[a.val + t]!.masks.val[m.val]!.val (j - t) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    unfold recombine_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨k, hk⟩
    step with sget as ⟨x, hx⟩
    step with aget as ⟨y, hy⟩
    step as ⟨z, hz, _⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [UScalar.val_xor, bit_xor, hr j hj, Finset.sum_range_succ, hz, size128, bit_shl_mod, cast128 _ (by simp), hy, hx, hk]
    simp only [hj, and_true]
  · intro it it' r e hr
    unfold recombine_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
variable (hp : size p = s) (l : Slice Share) {r} (h : RowsIs s l.val r)
include hp h
theorem trees_sum (w : alloc.vec.Vec U128) (w1 : w.val.length + s.τ = 2 * s.b)
    (w2 : ∀ (i : Fin s.τ) t x, s.G.treeWeight ⟨i, t⟩ x = ∑ u, x u • el w.val[2 * Size.start s i - i + (u + t)]!)
    (n m : Usize) (hn : n.val = s.τ) (k) (hm : mno _ k = m.val) (x : U128) :
    recombine_loop0_loop1 ⟨0#usize, n⟩ p l w m x ⦃ y => el y = el x + ∑ q, s.G.treeWeight q ((r q).2 k) ⦄ := by
  have hm' := mno_lt s _ k
  obtain ⟨-, -, -, b1, -, -, -, b2⟩ := s.bounds Unit
  have := usize_big
  unfold recombine_loop0_loop1
  refine index_loop _ (fun i y => el y = el x + ∑ i ∈ Finset.range i,
    if h : i < s.τ then ∑ t, s.G.treeWeight ⟨⟨i, h⟩, t⟩ ((r ⟨⟨i, h⟩, t⟩).2 k) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e hy
    have hl := h.1
    have hi' : i.val < s.τ := by omega
    have sb := start_bounds ⟨_, hi'⟩
    have nb := b2 ⟨_, hi'⟩
    have : (⟨_, hi'⟩ : Fin s.τ).val = i.val := rfl
    obtain ⟨D, hD⟩ : ∃ d, s.G.n ⟨_, hi'⟩ + 1 = d := ⟨_, rfl⟩
    unfold recombine_loop0_loop1.body
    simp only [e, bind_tc_ok, Std.lift]
    step with tree_at hp i hi' hD as ⟨t, t1, t2⟩
    step with shifted_rows as ⟨z, hz⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨v, v1, v2⟩
    have v3 : v.val.length = 2 * t.depth.val - 1 := by scalar_tac
    step as ⟨g, _, hg⟩
    refine ⟨_, rfl, ?_⟩
    subst hD
    have sh (u) (hu : u < s.G.n ⟨_, hi'⟩ + 1) (j) : bit l.val[t.first_bit.val + u]!.masks.val[m.val]!.val j =
        if c : j < s.G.n ⟨_, hi'⟩ + 1 then (r ⟨⟨_, hi'⟩, ⟨u, hu⟩⟩).2 k ⟨j, c⟩ else 0 := by
      rw [t2, ← hm, ← pos_eq_start _ ⟨u, hu⟩]; exact (h.2 ⟨⟨_, hi'⟩, ⟨u, hu⟩⟩).2 k j
    rw [el_xor, hy, Finset.sum_range_succ, dif_pos hi', add_assoc, hg, v3,
      Finset.sum_congr rfl fun j hj => (by
        have := Finset.mem_range.1 hj
        rw [hz j (by omega), show v.val[j]! = w.val[b.val + j]! by rw [v1]; simp_lists] :
        bit z.val j • el v.val[j]! = _ • (fun j => el w.val[b.val + j]!) j),
      sum_shifted _ (fun u j => bit l.val[t.first_bit.val + u]!.masks.val[m.val]!.val j) _
        fun u hu j hj => by rw [sh u (by omega), dif_neg (by omega)], t1]
    refine congrArg _ (congrArg _ ?_)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_range]
    refine (Eq.trans (w2 ⟨_, hi'⟩ u _) (Finset.sum_congr rfl fun j _ => ?_)).symm
    rw [sh u u.2, dif_pos j.2, hb, ha, t2]
  · intro it it' y e hy
    unfold recombine_loop0_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hy, hn, Finset.sum_range, Fintype.sum_sigma]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => dif_pos i.2)
theorem recombine_spec (a : Array U16 312#usize) {z : s.G.E → Bits (PP s).S.Mask}
    (ha : ∀ e m, bit a.val[Crt.index e]!.val (mno _ m) = z e m) : recombine p l a ⦃ b => MasksIs s b (maskTag r z) ⦄ := by
  unfold recombine
  step as ⟨w, hw⟩
  step as ⟨v, v1, v2⟩
  step as ⟨o, _, _⟩
  step with masks_count as ⟨n, hn⟩
  unfold recombine_loop0
  refine spec_mono (fill_loop _ (fun j (y : U128) => ∀ m, mno (PP s) m = j → el y = maskTag r z m) _ _ _ (by simp) (by simp [hn]) ?_ ?_)
    fun x hx m => hx.1 _ (by simp) (hn ▸ mno_lt s _ m) m rfl
  · intro i it it' x _ hi e _ _
    obtain ⟨m, hm⟩ := mno_onto s (Slice U8) (k := i.val) (by omega)
    unfold recombine_loop0.body
    simp only [e, bind_tc_ok]
    step with shares_sum as ⟨y, hy⟩
    step as ⟨t, ht⟩
    step with trees_sum hp l h v v1 v2 t i ht m hm as ⟨y', hy'⟩
    step as ⟨g, hg⟩
    step as ⟨b, hb⟩
    refine ⟨g, fun m' hm' => ?_, by rw [hb]⟩
    obtain rfl := mno_injective s _ (hm.trans hm'.symm)
    rw [hg, hy', hy, ← sum_index s, maskTag, add_comm, ← hm]
    simp only [ha, hw]
  · intro it it' x e
    unfold recombine_loop0.body
    simp [e]
theorem labels_spec : labels p l ⦃ a => ∀ e, blk a.val[Crt.index e]! = label r e ⦄ := by
  obtain ⟨-, -, -, b1, -⟩ := s.bounds Unit
  have := usize_big
  have hl := h.1
  have hP := products_val
  unfold labels
  have one : labels_loop0 ⟨0#usize, l.len⟩ l (alloc.vec.Vec.with_capacity U128 l.len) ⦃ v =>
      v.val.length = s.b ∧ ∀ j < s.b, v.val[j]! = l.val[j]!.witness.val[0]! ⦄ := by
    unfold labels_loop0
    refine spec_mono (append_loop _ (fun j (z : U128) => z = l.val[j]!.witness.val[0]!) _ _ (by simp; omega) ?_ ?_)
      fun v hv => by simpa [hl] using hv
    · intro i it it' x hi e hx
      unfold labels_loop0.body
      simp only [e, bind_tc_ok]
      step with sget as ⟨y, hy⟩
      step with aget as ⟨z, hz⟩
      step as ⟨t, ht⟩
      exact ⟨_, _, by rw [hz, hy], rfl, ht⟩
    · intro it it' x e
      unfold labels_loop0.body
      simp [e]
  step with one as ⟨v, v1, v2⟩
  step as ⟨f, f1, f2⟩
  step as ⟨z, _⟩
  unfold labels_loop1
  refine spec_mono (fill_loop _ (fun j (y : U128) => blk y = ∑ i ∈ Finset.range s.b, bit f.val[j]!.val i • blk v.val[i]!)
    _ _ _ (by simp) (by simp [hP]) ?_ ?_) fun x hx e => ?_
  · intro i it it' x _ hi e _ _
    unfold labels_loop1.body
    simp only [e, bind_tc_ok]
    step with aget as ⟨y, hy⟩
    step with combine_vartime_spec _ y (by rw [deref_val, v1, hy]; exact f1 _ (by omega)) as ⟨c, hc⟩
    step as ⟨c', hc'⟩
    step as ⟨b, hb⟩
    exact ⟨c', by rw [hc', hc, deref_val, v1, hy], by rw [hb]⟩
  · intro it it' x e
    unfold labels_loop1.body
    simp [e]
  · rw [hx.1 _ (by simp) (hP ▸ index_lt s e)]
    refine (Eq.trans (label_eq r e) (Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (sum_chal' _ _))).symm
    rw [← f2, chalAt, v2 _ (pos_lt s q.1)]
    refine congrArg (s.G.g e q • ·) (funext fun i => ?_)
    have := (h.2 q.1).1 i (by omega)
    rw [Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2, wire, dif_pos i.2] at this
    exact this.symm
end VrfRefine.AsconVrf
