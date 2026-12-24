import VrfRefine.LatticeVrf.Proof.Stretch
import VrfRefine.LatticeVrf.Proof.Coder
import VrfRefine.LatticeVrf.Proof.Tables
import VrfRefine.LatticeVrf.Proof.Runs
/-! # Reading a body -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow Runs
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
omit X D in
theorem with_hint_spec (u h : I32) (w : U32) (hw : 1 ≤ w.val ∧ w.val ≤ 16) (hu : |u.val| ≤ 2 ^ 20) (hh : |h.val| ≤ 1) :
    expand.stretch.with_hint u w h ⦃ r => r.val = u.val / 2 ^ w.val + way (2 ^ w.val) u.val * h.val ⦄ := by
  unfold expand.stretch.with_hint
  step with shl_one as ⟨W, hW, W0, W1⟩
  step as ⟨m, hm⟩
  step as ⟨a, ha⟩
  have ea : a.val = u.val % 2 ^ w.val := ha.trans (Scalar.i32_and_low u m (by omega) (by omega))
  step as ⟨t, ht⟩
  have et : t.val = 2 ^ w.val / 2 := by rw [ht, Int.tdiv_eq_ediv_of_nonneg W0.le, hW]
  have := (Int.abs_ediv_le_abs u.val (2 ^ w.val)).trans hu
  rw [abs_le] at this hh
  unfold way
  split
  · step as ⟨s, hs⟩
    rw [Scalar.shr_eq] at hs
    step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)]; omega
  · step as ⟨s, hs⟩
    rw [Scalar.shr_eq] at hs
    step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac)]; omega
omit X D in
theorem bucket_spec (u δ : I32) (w : U32) (hw : w.val ≤ 16) (hδ : 0 < δ.val) :
    expand.stretch.bucket u w δ ⦃ r => r.val = bucket δ.val.toNat (2 ^ w.val) u.val ⦄ := by
  unfold expand.stretch.bucket
  step with shl_one as ⟨W, hW, W0, W1⟩
  step as ⟨m, hm⟩
  step as ⟨a, ha⟩
  have ea : a.val = u.val % W.val := hW ▸ ha.trans (Scalar.i32_and_low u m (by omega) (by omega))
  have := Int.emod_nonneg u.val W0.ne'
  have := Int.emod_lt_of_pos u.val W0
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun d : I32 => d.val = min a.val b.val) (by split <;> simp only [spec_ok] <;> scalar_tac) fun d hd => ?_
  step as ⟨q, hq⟩
  have d0 : 0 ≤ d.val := by omega
  rw [Int.tdiv_eq_ediv_of_nonneg d0] at hq
  have q0 : 0 ≤ q.val := hq ▸ Int.ediv_nonneg d0 hδ.le
  rw [bucket, ← hW, Int.toNat_of_nonneg hδ.le, ← ea, ← hm, ← hb, ← hd, ← hq]
  exact to_usize q0
/-- One coefficient of Cut with hints. -/
def hintedAt (δ : ℕ) (W x : ℤ) : StateM ℕ ℤ := do
  let h ← if bucket δ W x < 32 then (hintTable (bucket δ W x)).read else pure 0
  pure (x / W + way W x * h)
omit X D in
theorem decoder_follows (layer : params.StretchLayer) (δ : ℕ) (h0 : 0 < δ) (hδ : layer.hint_step.val = δ) (ℓ n : ℕ) (hn : n ≤ 9) :
    Follows coder.Decoder.Insts.Lattice_vrfExpandStretchCut (fun _ d M => dec d = M) layer (hinted δ : Cut ℕ ℓ n) := by
  intro _ _ d call w u s t _ w0 w1 lu hu hs
  have G := degree_val
  have := usize_big
  have e : hinted δ d (2 ^ w.val) (vec n u.val) = eachCoef n fun i k => hintedAt δ (2 ^ w.val) (co u.val (256 * i + k)) := by
    simp only [hinted, vec_co, hintedAt]
  simp only [StateT.run, e, eachCoef_after fun j => hintedAt δ (2 ^ w.val) (co u.val j)]
  generalize hF : (fun j => hintedAt δ (2 ^ w.val) (co u.val j)) = F
  unfold coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop
  step with zeros_spec as ⟨v, hv⟩
  step as ⟨b, hb⟩
  refine coef_loop _ n (fun k s => dec s = after F t k)
    (fun j x => x = (hintedAt δ (2 ^ w.val) (co u.val j) (after F t j)).1 ∧ |x - co u.val j / 2 ^ w.val| ≤ 4) _ _
    (by scalar_tac) _ _ (by scalar_tac) hs ?_ ?_
  · intro k it it' s v hk en hs lv
    simp only [coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨m, hm⟩
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    have ex := co_get (k := k.val) (by scalar_tac) ha hx
    have bx := within_co hu (k := k.val) (by omega)
    step with bucket_spec as ⟨c, hc⟩
    rw [hδ, Int.toNat_natCast, ex] at hc
    refine spec_bind (Pₘ := fun r : coder.Decoder × I32 => 0 ≤ r.2.val ∧ r.2.val ≤ 1 ∧
      F k (dec s) = (co u.val k / 2 ^ w.val + way (2 ^ w.val) (co u.val k) * r.2.val, dec r.1)) ?_ ?_
    · have B : expand.stretch.HINT_BUCKETS.val = 32 := by simp [expand.stretch.HINT_BUCKETS]
      rw [← hF]
      simp only [hintedAt, ← hc]
      split
      · have : c.val < 32 := by scalar_tac
        step with hint_table_spec as ⟨T, hT⟩
        step as ⟨T', hT'⟩
        step with read_spec s T' (table_slice hT' hT) as ⟨y, s', hy, by'⟩
        rw [length_hintTable] at by'
        step as ⟨z, hz⟩
        have ez : z.val = y.val := hz ▸ to_i32 (by omega)
        refine ⟨by omega, by omega, ?_⟩
        simp only [if_pos this, Bind.bind, StateT.bind, pure, StateT.pure, ez]
        rw [show (hintTable c.val).read (dec s) = _ from hy.symm]
      · rw [if_neg (by scalar_tac)]
        simp [Bind.bind, StateT.bind, pure, StateT.pure]
    · rintro ⟨s', h⟩ ⟨h0, h1, eF⟩
      dsimp only at h0 h1 eF
      step with with_hint_spec x h w (by omega) (abs_le.2 (by omega)) (abs_le.2 (by omega)) as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      step as ⟨a', back, ha', hb'⟩
      step as ⟨m', hm'⟩
      step as ⟨a'', ha''⟩
      refine ⟨_, _, y.val, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hb', alloc.vec.Vec.set_val_eq]; exact put_of (by scalar_tac) (by scalar_tac) ha' ha''
      · rw [after, ← hs, eF]
      · rw [← hs, hy, ex]; exact (congrArg Prod.fst (hF ▸ eF :)).symm
      · rw [hy, ex, add_sub_cancel_left, way, abs_le]; split_ifs <;> omega
  · intro it it' s v en hs lv hP
    simp only [coder.Decoder.Insts.Lattice_vrfExpandStretchCut.cut_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, lv, vec_eq_of fun j hj => by rw [zero_add]; exact (hP j hj).1, hs, fun j hj => (hP j hj).2⟩
omit X D in
theorem read_shift (d : coder.Decoder) (t : Slice U32) {f} (h : IsTable t.val f) (C : I32) (hC : f.length = 2 * C.val + 1) (hb : C.val ≤ 190)
    {β} (k : coder.Decoder → I32 → Result β) (post : β → Prop)
    (hk : ∀ d' x, (x.val, dec d') = ((fun s : ℕ => (s : ℤ) - C.val) <$> f.read) (dec d) → |x.val| ≤ C.val → k d' x ⦃ post ⦄) :
    (do let (i, d') ← d.read t; let i1 ← lift (UScalar.hcast .I32 i); let x ← i1 - C; k d' x) ⦃ post ⦄ := by
  step with read_spec d t h as ⟨y, d', hy, hl⟩
  step as ⟨z, hz⟩
  have ez : z.val = y.val := hz ▸ to_i32 (by omega)
  step as ⟨x, hx⟩
  refine hk d' x ?_ (abs_le.2 (by omega))
  simp only [Functor.map, StateT.map, Bind.bind, pure]
  rw [show f.read (dec d) = _ from hy.symm, hx, ez]
omit X D in
theorem decode_of {P : Params} (F : Tables) (K : Head P) (body : Bytes) {c s1 z s2 m}
    (h1 : (inOrder P.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> F.c.read) (Vrf.Lattice.le body) = (c, s1))
    (h2 : (eachCoef P.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - P.Z) <$> F.z.read) s1 = (z, s2))
    (h3 : (stretch K (hinted P.L1.step) (hinted P.L2.step) (low c) z).run s2 = m) : decode F K body = ((c, z, m.1), m.2) := by
  have := run_three _ _ (fun c z => stretch K (hinted P.L1.step) (hinted P.L2.step) (low c) z) h1 h2
  rw [h3] at this
  exact this
/-- stretch_spec, with a name for the model's result. -/
theorem stretch_named {C σ : Type} (I : expand.stretch.Cut C) (Rel : ℕ → C → σ → Prop) {cut1 cut2} (h1 : Follows I Rel layer1 cut1)
    (h2 : Follows I Rel layer2 cut2) {k K K7 pk} (hk : IsKey V k K K7 pk) {r c z} (hr : IsResponse r c z 256 1024) (s t) (h : Rel 0 s t) :
    expand.stretch.stretch I k r s ⦃ y s' => ∃ m, (stretch K cut1 cut2 (low c) z).run t = m ∧
      y.val.length = 9 ∧ vec _ y.val = m.1 ∧ Rel 12 s' m.2 ⦄ :=
  spec_mono (stretch_spec V I Rel h1 h2 hk hr s t h) fun _ h => ⟨_, rfl, h⟩
theorem decode_spec {k K K7 pk} (hk : IsKey V k K K7 pk) (body : Array U8 852#usize) : verify.decode k body ⦃ r y b =>
    let m := decode cat1.tables K (bytes body.val)
    IsResponse r m.1.1 m.1.2.1 8 190 ∧ y.val.length = 9 ∧ vec _ y.val = m.1.2.2 ∧ (b = true ↔ m.2 = 0) ⦄ := by
  have G := degree_val
  have C : params.C_BOUND.val = 8 := by simp [params.C_BOUND]
  have Z : params.Z_BOUND.val = 190 := by simp [params.Z_BOUND]
  obtain ⟨Fc, hFc⟩ : ∃ F : ℕ → StateM ℕ ℤ, F = fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> cat1.tables.c.read := ⟨_, rfl⟩
  obtain ⟨Fz, hFz⟩ : ∃ F : ℕ → StateM ℕ ℤ, F = fun _ => (fun s : ℕ => (s : ℤ) - cat1.Z) <$> cat1.tables.z.read := ⟨_, rfl⟩
  unfold verify.decode verify.decode_loop0 verify.decode_loop1
  step with decoder_new_spec as ⟨d0, h0⟩
  refine spec_bind (low_loop _ (fun k d => dec d = after Fc (dec d0) k) (fun k => (Fc k (after Fc (dec d0) k)).1) 8 (by norm_num) _ rfl
    ?_ ?_) ?_
  · intro k it it' s c hk en hs
    simp only [verify.decode_loop0.body, en, bind_tc_ok]
    step as ⟨T, hT⟩
    refine read_shift s T (table_slice hT c_table.1) _ (by rw [c_table.2, C]; rfl) (by omega) _ _ fun d x e bx => ?_
    step as ⟨c', hc'⟩
    rw [C, hs] at e
    refine ⟨d, x, by rw [hc'], ?_, ?_, C ▸ bx⟩
    · rw [after]; subst hFc; exact congrArg Prod.snd e
    · subst hFc; exact congrArg Prod.fst e
  · intro it it' s c en
    simp [verify.decode_loop0.body, en]
  rintro ⟨d1, c⟩ ⟨h1, ec, bc⟩
  step with Array.index_usize_spec as ⟨r, hr⟩
  have er : r.val = 3 := by simp [hr, params.RANKS]
  step with zeros_spec as ⟨v, hv⟩
  step with Array.index_usize_spec as ⟨r', hr'⟩
  have er' : r'.val = 3 := by simp [hr', params.RANKS]
  step as ⟨b, hb⟩
  refine spec_bind (coef_loop _ 3 (fun k d => dec d = after Fz (dec d1) k) (fun k x => x = (Fz k (after Fz (dec d1) k)).1 ∧ |x| ≤ 190)
    (fun r => dec r.1 = after Fz (dec d1) (256 * 3) ∧ r.2.val.length = 3 ∧
      vec 3 r.2.val = Vec.of 3 (fun k => (Fz k (after Fz (dec d1) k)).1) ∧ Within (-190) 190 r.2.val) _ (by scalar_tac) _ _ (by omega) rfl ?_ ?_) ?_
  · intro k it it' s v hk en hs lv
    simp only [verify.decode_loop1.body, en, bind_tc_ok]
    step as ⟨T, hT⟩
    refine read_shift s T (table_slice hT z_table.1) _ (by rw [z_table.2, Z]; rfl) (by omega) _ _ fun d x e bx => ?_
    step as ⟨i', hi'⟩
    step as ⟨a', back, ha', hb'⟩
    step as ⟨m', hm'⟩
    step as ⟨a'', ha''⟩
    rw [Z, hs] at e
    refine ⟨d, _, x.val, rfl, ?_, ?_, ?_, Z ▸ bx⟩
    · rw [hb', alloc.vec.Vec.set_val_eq]; exact put_of (by scalar_tac) (by scalar_tac) ha' ha''
    · rw [after]; subst hFz; exact congrArg Prod.snd e
    · subst hFz; exact congrArg Prod.fst e
  · intro it it' s v en hs lv hP
    simp only [verify.decode_loop1.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hs, lv, vec_eq_of fun j hj => by rw [zero_add]; exact (hP j hj).1,
      within_iff.2 fun j hj => abs_le.1 (hP j (lv ▸ hj)).2⟩
  rintro ⟨d2, z⟩ ⟨h2, lz, ez, bz⟩
  have hr : IsResponse ⟨c, z⟩ _ _ 8 190 := ⟨ec, lz, ez, bc, bz⟩
  have hr' : IsResponse ⟨c, z⟩ _ _ 256 1024 := ⟨ec, lz, ez, fun n hn => by have := bc n hn; dsimp only; omega,
    fun i hi n hn => by have := bz i hi n hn; dsimp only at *; omega⟩
  refine spec_bind (stretch_named V _ _ (decoder_follows layer1 cat1.L1.step (by decide) rfl _ _ (by decide))
    (decoder_follows layer2 cat1.L2.step (by decide) rfl _ _ (by decide)) hk hr' d2 _ rfl) ?_
  rintro ⟨y, d3⟩ ⟨m, hm, ly, ey, h3⟩
  step with is_exhausted_spec as ⟨e, he⟩
  have e1 := inOrder_after (n := cat1.T) Fc (dec d0)
  have e2 := eachCoef_after (n := cat1.n0) Fz (dec d1)
  rw [show after _ _ cat1.T = _ from h1.symm] at e1
  rw [show after _ _ (256 * cat1.n0) = _ from h2.symm] at e2
  have l1 : (inOrder cat1.T fun _ => (fun s : ℕ => (s : ℤ) - 8) <$> cat1.tables.c.read) = inOrder _ fun i => Fc i := by rw [hFc]
  have l2 : (eachCoef cat1.n0 fun _ _ => (fun s : ℕ => (s : ℤ) - cat1.Z) <$> cat1.tables.z.read) =
    eachCoef _ fun i k => Fz (256 * i + k) := by rw [hFz]
  rw [decode_of _ K _ (h0 ▸ (congrFun l1 _).trans e1) ((congrFun l2 _).trans e2) hm]
  exact ⟨hr, ly, ey, h3 ▸ he⟩
end VrfRefine.LatticeVrf
