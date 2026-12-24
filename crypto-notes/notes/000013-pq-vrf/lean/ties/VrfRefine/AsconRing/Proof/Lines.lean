import VrfRefine.AsconRing.Proof.Masks
/-! # Lines, the line check and the polynomial A -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open voleith voleith.vole

/-- v lists the slopes, intercepts or tags q. -/
structure Lined (v : List U128) (q : W.S.Tags) : Prop where
  (size : v.length = 1207) (wit : ∀ w, el v[wire w]! = q.1 (.inl (.inr w))) (masks : ∀ m, el v[1195 + mask (.inl m)]! = q.2 m)
theorem tail_spec (v : alloc.vec.Vec U128) (hv : v.val.length = 1207) (a : Array U128 12#usize) {β : Type} (k : alloc.vec.Vec U128 → Result β)
    (post : β → Prop) (h : ∀ r : alloc.vec.Vec U128, r.val = v.val.take 1195 ++ a.val → k r ⦃ post ⦄) :
    (do let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice primitives.field.Gf128) v { start := 1195#usize }
        let s2 ← core.slice.Slice.copy_from_slice primitives.field.Gf128.Insts.CoreMarkerCopy s a.to_slice
        k (back s2)) ⦃ post ⦄ := by
  step as ⟨s, back, h1, h2, h3⟩
  step as ⟨s2, hs2⟩
  refine h _ ?_
  rw [h3, hs2, to_slice_val]
  exact List.ext_getElem! (by simp [hv]) fun n => by
    by_cases c : n < 1195
    · simp_lists
    · by_cases d : n < 1207 <;> simp_lists
      simp [hv]
theorem Lined.of {v r : List U128} {a : Array U128 12#usize} {q : W.S.Tags} (hv : v.length = 1207) (e : r = v.take 1195 ++ a.val)
    (wit : ∀ w, el v[wire w]! = q.1 (.inl (.inr w))) (masks : ∀ m, el a.val[mask (.inl m)]! = q.2 m) : Lined r q := by
  refine ⟨by simp [e, hv], fun w => ?_, fun m => ?_⟩
  · have := wire_lt w
    rw [← wit]; simp_lists [e]
  · have := mask_lt (.inl m)
    rw [← masks]; simp_lists [e]; simp [hv]
theorem all_lines_spec {s r Z} (h : Rowed s r) (a : Array U128 12#usize)
    (ha : ∀ m, el a.val[mask (.inl m)]! = (Shape.tags (S := W.S) r Z).2 m) : all_lines s a ⦃ v => Lined v.val (Shape.tags (S := W.S) r Z) ⦄ := by
  unfold all_lines
  simp only [LINES_eq, WITNESS_BITS_eq, bind_tc_ok, lift]
  step as ⟨v, hv⟩
  · rfl
  have : all_lines_loop ⟨0#usize, 1195#usize⟩ s v ⦃ x => x.val.length = 1207 ∧ ∀ w, el x.val[wire w]! = G.lift fun p => (r p.1).1 (.inr w) ⦄ := by
    unfold all_lines_loop
    refine index_loop _ (fun k x => x.val.length = 1207 ∧ ∀ w, wire w < k → el x.val[wire w]! = G.lift fun p => (r p.1).1 (.inr w)) _ _ _ _
      (by simp) ⟨by rw [hv, List.length_replicate], by simp⟩ ?_ ?_
    · rintro i it it' x hi e ⟨h1, h2⟩
      have hi : i.val < 1195 := by simpa using hi
      simp only [all_lines_loop.body, e, bind_tc_ok]
      step with witness_tag_spec h i hi as ⟨g, hg⟩
      step as ⟨_, back, _, hb⟩
      subst hb
      refine ⟨_, rfl, by simp [h1], fun w hw => ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      by_cases d : wire w = i.val
      · rw [set_self (by omega) d]; exact hg w d
      · rw [set_ne (Ne.symm d)]; exact h2 w (by omega)
    · rintro it it' x e ⟨h1, h2⟩
      simp only [all_lines_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun w => h2 w (wire_lt w)⟩
  step with this as ⟨x, x1, x2⟩
  exact tail_spec x x1 a ok _ fun r e => (spec_ok _).2 (.of x1 e x2 ha)
theorem slopes_spec (w : Array U64 19#usize) (a : Array U128 12#usize) {y : W.S.Mask → Gf 128} (ha : ∀ m, el a.val[mask m]! = y m) :
    voleith.slopes w a ⦃ v => Lined v.val (up (Sum.elim 0 (label w) : Vrf.Vole.Bits W.S.Wit) fun a => y (.inr a), fun m => y (.inl m)) ⦄ := by
  unfold voleith.slopes
  simp only [LINES_eq, WITNESS_BITS_eq, bind_tc_ok, lift]
  step as ⟨v, hv⟩
  · rfl
  have : slopes_loop ⟨0#usize, 1195#usize⟩ w v ⦃ x => x.val.length = 1207 ∧ ∀ k, el x.val[wire k]! = algebraMap (ZMod 2) _ (label w k) ⦄ := by
    unfold slopes_loop
    refine index_loop _ (fun k x => x.1 = w ∧ x.2.val.length = 1207 ∧ ∀ n < k, el x.2.val[n]! = algebraMap (ZMod 2) _ (bit (words w.val) n)) _ _ _ _
      (by simp) ⟨rfl, by rw [hv, List.length_replicate], by simp⟩ ?_ ?_
    · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, h1, h2⟩
      have hi : i.val < 1195 := by simpa using hi
      dsimp only at h1 h2
      simp only [slopes_loop.body, e, bind_tc_ok]
      step as ⟨b, hb⟩
      have : b.val ≤ 1 := hb ▸ Bool.toNat_le _
      step as ⟨g, hg⟩
      step as ⟨_, back, _, hb'⟩
      subst hb'
      refine ⟨_, rfl, rfl, by simp [h1], fun n hn => ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      by_cases d : n = i.val
      · rw [set_self (by omega) d, hg, hb, bit_toNat, d]
      · rw [set_ne (Ne.symm d)]; exact h2 n (by omega)
    · rintro it it' ⟨_, x⟩ e ⟨rfl, h1, h2⟩
      simp only [slopes_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun w => h2 _ (wire_lt w)⟩
  step with this as ⟨x, x1, x2⟩
  exact tail_spec x x1 a ok _ fun r e => (spec_ok _).2 (.of x1 e x2 fun m => ha _)
theorem sum_column (f : ℕ → Gf 128) : ∑ k, f (column k) = ∑ n ∈ range 1203, f n := by
  rw [show 1203 = 1195 + 8 from rfl, sum_range_add, ← sum_wire, ← Fin.sum_univ_eq_sum_range (fun n => f (1195 + n))]
  simp only [Fintype.sum_sum_type]
  rw [sum_empty' , sum_empty', zero_add, add_zero]
  exact congrArg₂ _ rfl ((congrArg _ sum_empty').trans (add_zero _))
where sum_empty' {F : Fintype Empty} {g : Empty → Gf 128} : @Finset.sum _ _ _ (@univ _ F) g = 0 := sum_eq_zero fun e => e.elim
theorem line_check_spec (m l : Slice U128) {M : Rel.Mat (S := W.S) W.R} {q} (hm : m.val.length = 4812)
    (hM : ∀ (r : Fin 4) k, el m.val[1203 * r + column k]! = M r k) (hq : Lined l.val q) (y) :
    line_check m l ⦃ a => elements a.val = Rel.lines (S := W.S) W.R M q y ⦄ := by
  have := @usize_big
  have hl := hq.size
  unfold line_check line_check_loop
  refine spec_mono (fill_loop _ (fun i x => ∀ h : i < 4, el x = Rel.lines (S := W.S) W.R M q y ⟨i, h⟩) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => funext fun i => hr.1 i (by simp) (by simp) i.2
  · intro i it it' x _ hi e _ _
    have hi : i.val < 4 := by simpa using hi
    simp only [line_check_loop.body, e, bind_tc_ok, COLUMNS_eq]
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i5, h5⟩
    have h2 : i2.val = 1203 * i.val := by scalar_tac
    have h5 : i5.val = 1203 * i.val + 1203 := by scalar_tac
    step as ⟨row, r1, r2⟩
    step as ⟨s, s1, s2⟩
    have r3 : row.val.length = 1203 := by scalar_tac
    have s3 : s.val.length = 1203 := by scalar_tac
    step as ⟨g, hg⟩
    step as ⟨i8, h8⟩
    step as ⟨g1, hg1⟩
    step as ⟨g2, hg2⟩
    step as ⟨z, hz⟩
    refine ⟨g2, fun _ => ?_, by rw [hz]⟩
    rw [hg2, hg, r3, bang hg1, Rel.lines, ← hq.masks, sum_congr rfl (g := fun n => el m.val[1203 * i.val + n]! * el l.val[n]!) fun n hn => by
      have := mem_range.1 hn; simp_lists [r1, s1, h2], ← sum_column]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [hM ⟨_, hi⟩]; congr 1
      rcases k with ((k | k) | k) | k | k
      exacts [k.elim, hq.wit k, k.elim, hq.masks (.inl k), k.elim]
    · rw [h8]; congr 2; simp only [mask]; scalar_tac
  · intro it it' x e
    simp [line_check_loop.body, e]
theorem beta_spec (a α : Array U128 4#usize) (d) : solve_for_beta a α d
    ⦃ b => elements (n := 4) b.val = fun r => elements a.val r + elements α.val r * el d ⦄ := by
  unfold solve_for_beta solve_for_beta_loop
  refine spec_mono (fill_loop _ (fun i x => el x = el a.val[i]! + el α.val[i]! * el d) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => funext fun i => hr.1 i (by simp) (by simp)
  · intro i it it' x _ hi e _ h
    have hi : i.val < 4 := by simpa using hi
    simp only [solve_for_beta_loop.body, e, bind_tc_ok]
    step as ⟨g, back, hg, hb⟩
    subst hb
    step as ⟨g1, h1⟩
    step as ⟨g2, h2⟩
    step as ⟨g3, h3⟩
    exact ⟨g3, by rw [h3, h2, bang h1, bang hg, h _ (.inr le_rfl)], rfl⟩
  · intro it it' x e
    simp [solve_for_beta_loop.body, e]
theorem scale_spec (z) (l : Slice U128) (hl : l.val.length = 1207) : scale z l ⦃ p => p.val.length = 1195 ∧ ∀ n < 1195, el p.val[n]! = el z * el l.val[n]! ⦄ := by
  have := @usize_big
  unfold scale
  simp only [WITNESS_BITS_eq, bind_tc_ok]
  unfold scale_loop
  refine index_loop _ (fun k p => p.val.length = k ∧ ∀ n < k, el p.val[n]! = el z * el l.val[n]!) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < 1195 := by simpa using hi
    simp only [scale_loop.body, e, bind_tc_ok]
    step as ⟨g, hg⟩
    step as ⟨g1, hg1⟩
    step as ⟨p, hp⟩
    refine ⟨_, rfl, by simp [hp, h1], fun n hn => ?_⟩
    by_cases c : n = i.val
    · rw [c, ← bang hg, ← hg1]; simp_lists [hp]
    · rw [← h2 n (by omega)]; simp_lists [hp]
  · rintro it it' x e I
    simp only [scale_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
/-- Horner's rule. -/
def horn (s d : Gf 128) (p t : ℕ → Gf 128) : ℕ → Gf 128
  | 0 => s * d
  | k + 1 => (horn s d p t k + p k) * d + t (7 - k)
theorem constant_spec (s d) (p : Array U128 8#usize) (t : Array U128 12#usize) : solve_for_constant s p t d ⦃ a => el a =
    el d ^ 9 * el s + ∑ k : Fin 8, (el d ^ k.val * el t.val[k.val]! + elements p.val (Fin.rev k) * el d ^ (k.val + 1)) ⦄ := by
  unfold solve_for_constant
  simp only [POLYNOMIAL_MASKS_eq, bind_tc_ok]
  step as ⟨a, ha⟩
  unfold solve_for_constant_loop
  refine index_loop _ (fun k x => el x = horn (el s) (el d) (fun i => el p.val[i]!) (fun i => el t.val[i]!) k) _ _ _ _ (by simp) ha ?_ ?_
  · rintro i it it' x hi e I
    have hi : i.val < 8 := by simpa using hi
    simp only [solve_for_constant_loop.body, e, bind_tc_ok, POLYNOMIAL_MASKS_eq]
    step as ⟨g, hg⟩
    step as ⟨g1, h1⟩
    step as ⟨g2, h2⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨g3, h3⟩
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by rw [hy, h2, h1, I, bang hg, bang h3, show i3.val = 7 - i.val by scalar_tac, horn]⟩
  · rintro it it' x e I
    simp only [solve_for_constant_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.trans ?_⟩
    show horn _ _ _ _ 8 = _
    simp only [horn, Fin.sum_univ_succ, elements, Fin.val_rev, Fin.val_succ, Fin.val_zero, univ_eq_empty, sum_empty]
    ring
theorem polynomial_spec (a : Array U128 10#usize) (m : masks.Masks) {φ : (W.S.Wit ⊕ W.S.Pad → Gf 128) → Gf 128} {u v : W.S.Tags}
    (ha : ∀ k ≤ 9, el a.val[k]! = along φ u.1 v.1 k) (hu : ∀ k : Fin 8, el m.slopes.val[k.val]! = u.2 (.inl k))
    (hv : ∀ k : Fin 8, el m.intercepts.val[k.val]! = v.2 (.inl k)) : mask_polynomial a m ⦃ p c =>
      (fun k : Fin 8 => elements p.val (Fin.rev k)) = (fun k => Rel.coeffA (S := W.S) φ u v (k.val + 1)) ∧ el c = Rel.coeffA (S := W.S) φ u v 0 ⦄ := by
  unfold mask_polynomial
  simp only [POLYNOMIAL_MASKS_eq, bind_tc_ok, params.DEGREE]
  have : ∀ z, mask_polynomial_loop ⟨0#usize, 8#usize⟩ a m z ⦃ m' p => m' = m ∧ ∀ i < 8, el p.val[i]! = el a.val[i + 1]! + el m.slopes.val[7 - i]! +
      if i = 0 then 0 else el m.intercepts.val[8 - i]! ⦄ := fun z => by
    unfold mask_polynomial_loop
    refine index_loop _ (fun k p => ∀ i < k, el p.val[i]! = el a.val[i + 1]! + el m.slopes.val[7 - i]! +
      if i = 0 then 0 else el m.intercepts.val[8 - i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' x hi e I
      have hi : i.val < 8 := by simpa using hi
      simp only [mask_polynomial_loop.body, e, bind_tc_ok, POLYNOMIAL_MASKS_eq, params.DEGREE]
      step as ⟨i1, e1⟩
      step as ⟨w, ew⟩
      step as ⟨i2, e2⟩
      step as ⟨g, hg⟩
      step as ⟨i3, e3⟩
      step as ⟨g1, h1⟩
      step as ⟨g2, h2⟩
      step as ⟨_, back, _, hb⟩
      subst hb
      rw [bang hg, bang h1, e2, show i3.val = 7 - i.val by scalar_tac] at h2
      split
      · step as ⟨g3, back, h3, hb⟩
        subst hb
        step as ⟨g4, h4⟩
        step as ⟨g5, h5⟩
        refine ⟨_, rfl, fun k hk => ?_⟩
        rw [Array.set_val_eq, Array.set_val_eq]
        by_cases c : k = i.val
        · rw [set_self (by simpa) c, h5, bang h3, bang h4, Array.set_val_eq, set_self (by simpa) rfl, h2, c, if_neg (by scalar_tac),
            show w.val = 8 - i.val by scalar_tac]
        · rw [set_ne (Ne.symm c), set_ne (Ne.symm c)]; exact I k (by omega)
      · refine (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
        rw [Array.set_val_eq]
        by_cases c : k = i.val
        · rw [set_self (by simpa) c, h2, c, if_pos (by scalar_tac), add_zero]
        · rw [set_ne (Ne.symm c)]; exact I k (by omega)
    · rintro it it' x e I
      simp only [mask_polynomial_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, I⟩
  step with this as ⟨m', p, e, hp⟩
  subst e
  step as ⟨g, hg⟩
  step as ⟨g1, h1⟩
  step as ⟨g2, h2⟩
  have A : ∀ k, Rel.coeffA (S := W.S) φ u v k = along φ u.1 v.1 (9 - k) +
    ∑ j : Fin 8, ((if j.val = k then v.2 (.inl j) else 0) + if j.val + 1 = k then u.2 (.inl j) else 0) := fun _ => rfl
  simp only [A, ← hu, ← hv]
  refine ⟨funext fun k => ?_, ?_⟩
  · rw [elements, hp _ (Fin.rev k).2, ← ha _ (by omega)]
    fin_cases k <;> simp [Fin.sum_univ_succ] <;> ring
  · rw [h2, bang hg, bang h1, ← ha _ (by omega)]; simp [Fin.sum_univ_succ]
theorem hidden_spec (l : Slice (Array U64 4#usize)) (hl : l.val.length = 22528) {o c s H} (ho : Opens o c s H) : fill_in_hidden l o ⦃ r =>
    r.val.length = 22528 ∧ ∀ i j, commitments r.val i j = if j = Gadget.part c i then H i else commitments l.val i j ⦄ := by
  have := @usize_big
  have := platform
  unfold fill_in_hidden fill_in_hidden_loop
  refine index_loop _ (fun k r => r.val.length = 22528 ∧ ∀ (i : Fin 11) j,
    commitments r.val i j = if i.val < k ∧ j = Gadget.part c i then H i else commitments l.val i j) _ _ _ _ (by simp) (by simp [hl]) ?_ ?_
  · rintro g it it' x hg e ⟨h1, h2⟩
    have hg : g.val < 11 := by simpa using hg
    simp only [fill_in_hidden_loop.body, e, bind_tc_ok, params.INDEX_BITS]
    step as ⟨k, hk⟩
    rw [← ho.chal] at hk
    step as ⟨a, ha⟩
    step as ⟨j, hj, _⟩
    have hj : j.val = 2048 * g.val := by rw [hj, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by scalar_tac)]; simp [mul_comm]
    have := num_lt (Gadget.part c ⟨g.val, hg⟩)
    step as ⟨m, hm⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun i j => ?_⟩
    rw [commitments, hy, Slice.set_val_eq]
    by_cases d : i = ⟨g.val, hg⟩ ∧ j = Gadget.part c ⟨g.val, hg⟩
    · obtain ⟨rfl, rfl⟩ := d
      rw [set_self (by omega) (by dsimp only; omega), if_pos ⟨by simp, rfl⟩, ho.hidden, bang ha]
    · have := num_lt j
      rw [set_ne fun e => d (by
        obtain rfl : i = ⟨g.val, hg⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨rfl, by rw [← idx_num j, show num j = num (Gadget.part c ⟨g.val, hg⟩) by dsimp only at e; omega, idx_num]⟩)]
      refine (h2 i j).trans (if_congr ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩ rfl rfl)
      exact (Nat.lt_succ_iff_lt_or_eq.1 h.1).resolve_right fun e => d ⟨Fin.ext e, by rw [h.2, show i = ⟨g.val, hg⟩ from Fin.ext e]⟩
  · rintro it it' x e ⟨h1, h2⟩
    simp only [fill_in_hidden_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i j => (h2 i j).trans (if_congr (and_iff_right (by simp)) rfl rfl)⟩
end VrfRefine.AsconRing
