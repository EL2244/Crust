import VrfRefine.LatticeVrf.Proof.Decode
/-! # Stretch with masks, and writing a body -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow Runs
theorem mask_moves {x a : ℤ} {w : ℕ} (hw : 12 ≤ w) (ha : -8192 ≤ a ∧ a ≤ 8192) : |(x - a) / 2 ^ w - x / 2 ^ w| ≤ 4 := by
  have h : (2 : ℤ) ^ 12 ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hw
  generalize (2 : ℤ) ^ w = W at *
  have h1 := Int.ediv_le_ediv (a := x - a) (b := x + 2 * W) (c := W) (by omega) (by omega)
  have h2 := Int.ediv_le_ediv (a := x + -2 * W) (b := x - a) (c := W) (by omega) (by omega)
  rw [Int.add_mul_ediv_right _ _ (by omega)] at h1 h2
  rw [abs_le]; omega
/-- Entry i of the masks serves the layer, with ℓ + 1 blocks of n elements. -/
structure Serves (s : prove.state.Masks) (layer : params.StretchLayer) (i ℓ n : ℕ) : Prop where
  (number : layer.number.val = i + 1) (two : i < 2) (small : n ≤ 9 ∧ ℓ ≤ 6) (length : s.val[i]!.val.length = n * (ℓ + 1))
  (bound : Within (-8192) 8192 s.val[i]!.val)
theorem masks_cut_spec {s layer i ℓ n} (h : Serves s layer i ℓ n) (call : Usize) (hc : call.val ≤ ℓ) (w : U32) (w1 : w.val ≤ 16)
    (u : Slice Poly) (lu : u.val.length = n) (hu : Within 0 (2 ^ 20) u.val) :
    prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut s layer call w u ⦃ r s' => s' = s ∧ r.val.length = n ∧
      ∀ j < 256 * n, co r.val j = (co u.val j - co s.val[i]!.val (256 * n * call.val + j)) / 2 ^ w.val ⦄ := by
  have G := degree_val
  have := usize_big
  obtain ⟨h1, h2, ⟨h3, h3'⟩, h4, h5⟩ := h
  have ls : s.val.length = 2 := s.property
  have hm : call.val * n + n ≤ n * (ℓ + 1) := by nlinarith
  have hm' : n * (ℓ + 1) ≤ 9 * 7 := Nat.mul_le_mul h3 (by omega)
  unfold prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop
  step with zeros_spec as ⟨v, hv⟩
  step as ⟨b, hb⟩
  refine coef_loop _ n (fun _ s' => s' = s) (fun j x => x = (co u.val j - co s.val[i]!.val (256 * n * call.val + j)) / 2 ^ w.val) _ _
    (by scalar_tac) _ _ (by scalar_tac) rfl ?_ ?_
  · rintro k it it' _ v hk en rfl lv
    simp only [prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨m, hm⟩
    rw [G] at ha hm
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    have ex := co_get (k := k.val) (by omega) hp hx
    have bx := within_co hu (k := k.val) (by omega)
    step as ⟨t, ht⟩
    step as ⟨M, hM⟩
    obtain rfl : i = t.val := by omega
    rw [getElem!_pos _ _ (by omega), ← hM] at h4 h5 ⊢
    have lu' : u.len.val = n := by simpa using lu
    have : call.val * u.len.val = call.val * n := by rw [lu']
    step as ⟨c, hc⟩
    step as ⟨e, he⟩
    step as ⟨q, hq⟩
    step as ⟨y, hy⟩
    have ek : e.val * 256 + m.val = 256 * n * call.val + k.val := by
      rw [mul_assoc, mul_comm n]; omega
    have ey := co_get ek hq hy
    have by' := within_co h5 (k := 256 * n * call.val + k.val) (by omega)
    step as ⟨z, hz⟩
    step as ⟨r, hr⟩
    step as ⟨a', back, ha', hb'⟩
    step as ⟨a'', ha''⟩
    refine ⟨_, _, r.val, rfl, ?_, rfl, by rw [hr, Scalar.shr_eq, hz, ex, ey]⟩
    rw [hb', alloc.vec.Vec.set_val_eq]; exact put_of ha hm ha' ha''
  · rintro it it' _ v en rfl lv hP
    simp only [prove.state.Masks.Insts.Lattice_vrfExpandStretchCut.cut_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, lv, hP⟩
theorem Serves.co {s layer i ℓ n} (h : Serves s layer i ℓ n) (d : Fin (ℓ + 1)) {j} (hj : j < 256 * n) :
    -8192 ≤ co s.val[i]!.val (256 * n * d + j) ∧ co s.val[i]!.val (256 * n * d + j) ≤ 8192 :=
  within_co h.bound (by have := Nat.mul_le_mul_left (256 * n) (Nat.le_of_lt_succ d.isLt); rw [h.length]; linarith)
theorem masks_follows {s layer i ℓ n} (h : Serves s layer i ℓ n) :
    Follows prove.state.Masks.Insts.Lattice_vrfExpandStretchCut (fun _ s' (_ : Unit) => s' = s) layer
      (masked (blocks (ℓ + 1) n s.val[i]!.val)) := by
  rintro _ _ d call w u _ t hc w0 w1 lu hu rfl
  refine spec_mono (masks_cut_spec h call (by omega) w w1 u lu hu) ?_
  rintro ⟨r, _⟩ ⟨rfl, lr, hr⟩
  refine ⟨lr, ?_, rfl, fun j hj => ?_⟩
  · funext a; ext b
    have := a.isLt; have := b.isLt
    rw [vec_co, hr _ (by omega), hc, ← vec_co, ← blocks_co]; rfl
  · rw [hr j hj, hc]; exact mask_moves w0 (h.co d hj)
theorem IsMasks.serves {s m1 m2} (h : IsMasks s m1 m2 8192 8192) :
    Serves s layer1 0 cat1.L1.ℓ cat1.n1 ∧ Serves s layer2 1 cat1.L2.ℓ cat1.n2 :=
  ⟨⟨rfl, by decide, by decide, h.l1, h.b1⟩, ⟨rfl, by decide, by decide, h.l2, h.b2⟩⟩

/-- The encoder and the flag hold what the model has written. -/
def Coded (e : coder.Encoder) (b : Bool) : Written → Prop
  | some l => b = true ∧ IsWritten e l
  | none => b = false
/-- One coefficient of Cut with masks and hints. -/
def hintingAt (δ : ℕ) (W x a : ℤ) : StateM Written ℤ := fun w =>
  let y := (x - a) / W; let h := (y - x / W) * way W x; let b := bucket δ W x
  (y, if b < 32 ∧ (h = 0 ∨ h = 1) then w.map ((hintTable b, h.toNat) :: ·) else if h = 0 then w else none)
theorem Coded.step {e e' b w} (hw : Coded e b w) {δ W x a} {h : ℤ} {c : Bool} (hc : c = true ↔ x / W + way W x * h = (x - a) / W)
    (h1 : bucket δ W x < 32 → (h = if (x - a) / W = x / W then 0 else 1) ∧
      ∀ l, IsWritten e l → IsWritten e' ((hintTable (bucket δ W x), h.toNat) :: l))
    (h2 : ¬ bucket δ W x < 32 → h = 0 ∧ e' = e) : Coded e' (b && c) (hintingAt δ W x a w).2 := by
  have hy : way W x = -1 ∨ way W x = 1 := by unfold way; split_ifs <;> simp
  simp only [hintingAt]
  generalize (x - a) / W = y at *
  generalize x / W = f at *
  obtain ⟨t, ht⟩ : ∃ t, t = (y - f) * way W x := ⟨_, rfl⟩
  have e1 : c = true ↔ t = h := by rw [hc, ht]; rcases hy with e | e <;> rw [e] <;> omega
  have e0 : y = f ↔ t = 0 := by rw [ht]; rcases hy with e | e <;> rw [e] <;> omega
  rw [← ht]
  simp only [e0] at h1
  split_ifs with p q
  · obtain ⟨rfl, h4⟩ : t = h ∧ _ := ⟨by have := (h1 p.1).1; split_ifs at this <;> omega, (h1 p.1).2⟩
    cases w with
    | none => simp only [Coded, Option.map_none] at hw ⊢; simp [hw]
    | some l => exact ⟨by simp [hw.1, e1], h4 l hw.2⟩
  · obtain ⟨rfl, rfl⟩ := h2 fun r => p ⟨r, .inl q⟩
    rwa [e1.2 q, Bool.and_true]
  · have : c = false := Bool.eq_false_iff.2 fun r => by
      by_cases s : bucket δ W x < 32
      · have := (h1 s).1; rw [if_neg q] at this; exact p ⟨s, .inr (this ▸ e1.1 r)⟩
      · exact q ((h2 s).1 ▸ e1.1 r)
    simp [Coded, this]
theorem hinting_follows {s layer i ℓ n} (h : Serves s layer i ℓ n) (δ : ℕ) (h0 : 0 < δ) (hδ : layer.hint_step.val = δ) :
    Follows prove.Hinting.Insts.Lattice_vrfExpandStretchCut (fun k f w => f.masks = s ∧ f.encoder.symbols.val.length ≤ 896 + 2304 * k ∧
      Coded f.encoder f.hints_suffice w) layer (hinting δ (blocks (ℓ + 1) n s.val[i]!.val)) := by
  rintro k hk d call w u f t hc w0 w1 lu hu ⟨rfl, le, hf⟩
  have G := degree_val
  have := usize_big
  have := h.small
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, A = fun j => co f.masks.val[i]!.val (256 * n * d + j) := ⟨_, rfl⟩
  have e : hinting δ (blocks (ℓ + 1) n f.masks.val[i]!.val) d (2 ^ w.val) (vec n u.val) =
      eachCoef n fun a b => hintingAt δ (2 ^ w.val) (co u.val (256 * a + b)) (A (256 * a + b)) := by
    simp only [hinting, vec_co, blocks_co, hA]; rfl
  simp only [StateT.run, e, eachCoef_after fun j => hintingAt δ (2 ^ w.val) (co u.val j) (A j)]
  obtain ⟨F, hF⟩ : ∃ F, F = fun j => hintingAt δ (2 ^ w.val) (co u.val j) (A j) := ⟨_, rfl⟩
  rw [← hF]
  unfold prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop
  step with masks_cut_spec h as ⟨r, m, em, lr, hr⟩
  have hr : ∀ j < 256 * n, co r.val j = (co u.val j - A j) / 2 ^ w.val := by rw [hA, ← hc]; exact hr
  have hm : ∀ j < 256 * n, |co r.val j - co u.val j / 2 ^ w.val| ≤ 4 := fun j hj => by
    rw [hr j hj, hA]; exact mask_moves w0 (h.co d hj)
  step as ⟨b, hb⟩
  have eb : b.val = 256 * n := by scalar_tac
  refine spec_bind (index_loop _ (fun j (x : coder.Encoder × Bool) => x.1.symbols.val.length ≤ 896 + 2304 * k + j ∧
    Coded x.1 x.2 (after F t j)) (fun x => x.1.symbols.val.length ≤ 896 + 2304 * (k + 1) ∧ Coded x.1 x.2 (after F t (256 * n)))
    _ _ _ (by simp) ⟨le, hf⟩ ?_ ?_) ?_
  · rintro j it it' ⟨e, c⟩ hj en ⟨le, hf⟩
    dsimp only at le hf
    simp only [prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨o, ho⟩
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    have ex := co_get (k := j.val) (by scalar_tac) hp hx
    have bx := within_co hu (k := j.val) (by omega)
    step as ⟨a', ha'⟩
    step as ⟨p', hp'⟩
    step as ⟨o', ho'⟩
    step as ⟨y, hy⟩
    have ey := (co_get (k := j.val) (by scalar_tac) hp' hy).trans (hr _ (by omega))
    step with bucket_spec as ⟨q, hq⟩
    rw [hδ, Int.toNat_natCast, ex] at hq
    refine spec_bind (Pₘ := fun z : coder.Encoder × Span × I32 => z.2.1 = it' ∧ |z.2.2.val| ≤ 1 ∧
      z.1.symbols.val.length ≤ e.symbols.val.length + 1 ∧ (q.val < 32 → (z.2.2.val = if y.val = x.val / 2 ^ w.val then 0 else 1) ∧
        ∀ l, IsWritten e l → IsWritten z.1 ((hintTable q.val, z.2.2.val.toNat) :: l)) ∧ (¬ q.val < 32 → z.2.2.val = 0 ∧ z.1 = e)) ?_ ?_
    · have B : expand.stretch.HINT_BUCKETS.val = 32 := by simp [expand.stretch.HINT_BUCKETS]
      split
      · have : q.val < 32 := by scalar_tac
        step with with_hint_spec x 0#i32 w (by omega) (abs_le.2 (by omega)) (by simp) as ⟨z, hz⟩
        have hz : z.val = x.val / 2 ^ w.val := by simpa using hz
        refine spec_bind (Pₘ := fun v : I32 => v.val = if y.val = x.val / 2 ^ w.val then 0 else 1) ?_ fun v hv => ?_
        · rw [← hz]
          by_cases c : y = z
          · simp [c]
          · simp [c, show y.val ≠ z.val from fun e => c (by scalar_tac)]
        have bv : 0 ≤ v.val ∧ v.val ≤ 1 := by split_ifs at hv <;> omega
        step with hint_table_spec as ⟨T, hT⟩
        step as ⟨T', hT'⟩
        step as ⟨v', hv'⟩
        have ev : v'.val = v.val.toNat := hv' ▸ to_usize bv.1
        step with write_spec e T' (table_slice hT' hT) v' (by rw [length_hintTable]; omega) (by omega) as ⟨e', l1, l2⟩
        exact ⟨abs_le.2 (by omega), l1.le, fun _ => ⟨hv, ev ▸ l2⟩, fun r => absurd this r⟩
      · have : ¬ q.val < 32 := by scalar_tac
        simp [this]
    · rintro ⟨e', _, v⟩ ⟨rfl, bv, le', h1, h2⟩
      dsimp only at bv le' h1 h2
      step with with_hint_spec x v w (by omega) (abs_le.2 (by omega)) bv as ⟨z, hz⟩
      refine ⟨_, rfl, by dsimp only; omega, ?_⟩
      rw [after, show F j.val = hintingAt δ (2 ^ w.val) (co u.val j) (A j) by rw [hF]]
      rw [hq, ey, ex] at h1
      rw [hq] at h2
      refine hf.step ?_ h1 h2
      rw [← ey, ← ex, ← hz, decide_eq_true_iff]; scalar_tac
  · rintro it it' ⟨e, c⟩ en ⟨le, hf⟩
    simp only [prove.Hinting.Insts.Lattice_vrfExpandStretchCut.cut_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by dsimp only at le ⊢; omega, eb ▸ hf⟩
  · rintro ⟨e, c⟩ ⟨le, hf⟩
    refine (spec_ok _).2 ?_
    exact ⟨lr, vec_eq_of fun j hj => by rw [zero_add, hr j hj, hF]; rfl, em, le, hf, hm⟩

variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem stretch_masks_spec {k K K7 pk} (hk : IsKey V k K K7 pk) {s y} (hs : IsState s y 256 1024 8192 8192) :
    expand.stretch.stretch prove.state.Masks.Insts.Lattice_vrfExpandStretchCut k s.response s.masks ⦃ z m =>
      m = s.masks ∧ z.val.length = 9 ∧ vec _ z.val = y.stretch K ⦄ := by
  refine spec_mono (stretch_named V _ _ (masks_follows hs.masks.serves.1) (masks_follows hs.masks.serves.2) hk hs.response _ () rfl) ?_
  rintro ⟨z, m⟩ ⟨r, hr, h1, h2, h3⟩
  exact ⟨h3, h1, by rw [State.stretch, ← hs.masks.e1, ← hs.masks.e2, hr]; exact h2⟩
omit X D in
theorem IsWritten.length {e l} (h : IsWritten e l) : e.symbols.val.length = l.length := by simpa using congrArg List.length h.symbols
theorem encode_spec {k K K7 pk} (hk : IsKey V k K K7 pk) {s y} (hs : IsState s y 8 190 8192 8192) :
    prove.encode k s ⦃ o => o.map (fun b => bytes b.val) = encode cat1.tables K y.1 y.2.1 y.2.2.1 y.2.2.2 ⦄ := by
  have G := degree_val
  have C : params.C_BOUND.val = 8 := by simp [params.C_BOUND]
  have Z : params.Z_BOUND.val = 190 := by simp [params.Z_BOUND]
  have T : params.TESTS.val = 128 := by simp [params.TESTS]
  obtain ⟨⟨ec, lz, ez, bc, bz⟩, hm⟩ := hs
  obtain ⟨fc, hfc⟩ : ∃ f : ℕ → Table × ℕ, f = fun j => (cat1.tables.c, ((s.response.c.val[j]!).val + 8).toNat) := ⟨_, rfl⟩
  obtain ⟨fz, hfz⟩ : ∃ f : ℕ → Table × ℕ, f = fun j => (cat1.tables.z, (co s.response.z.val j + 190).toNat) := ⟨_, rfl⟩
  unfold prove.encode prove.encode_loop0 prove.encode_loop1
  step with encoder_new_spec as ⟨e0, h0⟩
  refine spec_bind (index_loop _ (fun j e => IsWritten e ((List.range j).map fc).reverse)
    (fun r => r.1 = s ∧ IsWritten r.2 ((List.range 128).map fc).reverse) _ _ _ (by simp) h0 ?_ ?_) ?_
  · intro j it it' e hj en he
    have lc : s.response.c.val.length = 256 := s.response.c.property
    have le : e.symbols.val.length = j.val := by simpa using he.length
    simp only [prove.encode_loop0.body, en, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨x, hx⟩
    have ex : x = s.response.c.val[j.val]! := by rw [hx, getElem!_pos]
    have := ex ▸ bc j.val (by omega)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have eb : b.val = (x.val + 8).toNat := by rw [hb, to_usize (by omega), ha, C]
    step with write_spec e t (table_slice ht c_table.1) b (by rw [c_table.2]; omega) (by omega) as ⟨e', _, he'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, List.reverse_append]
    have := he' _ he
    rwa [eb, ex, show (cat1.tables.c, _) = fc j.val by rw [hfc]] at this
  · intro it it' e en he
    simp only [prove.encode_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, T ▸ he⟩
  rintro ⟨s', e1⟩ ⟨h, h1⟩
  obtain rfl : s = s' := h.symm
  step with Array.index_usize_spec as ⟨r, hr⟩
  have er : r.val = 3 := by simp [hr, params.RANKS]
  step as ⟨n, hn⟩
  have en : n.val = 768 := by scalar_tac
  refine spec_bind (index_loop _ (fun j e => IsWritten e ((List.range 128).map fc ++ (List.range j).map fz).reverse)
    (fun r => r.1 = s ∧ IsWritten r.2 ((List.range 128).map fc ++ (List.range 768).map fz).reverse) _ _ _ (by simp)
    (by rw [show (0#usize).val = 0 from rfl, List.range_zero, List.map_nil, List.append_nil]; exact h1) ?_ ?_) ?_
  · intro j it it' e hj en he
    have le : e.symbols.val.length = 128 + j.val := by
      rw [he.length, List.length_reverse, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
    simp only [prove.encode_loop1.body, en, bind_tc_ok]
    step as ⟨t, ht⟩
    step as ⟨i, hi⟩
    step as ⟨p, hp⟩
    step as ⟨m, hm⟩
    step as ⟨x, hx⟩
    have ex := co_get (k := j.val) (by scalar_tac) hp hx
    have := within_co bz (k := j.val) (by omega)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have eb : b.val = (x.val + 190).toNat := by rw [hb, to_usize (by omega), ha, Z]
    step with write_spec e t (table_slice ht z_table.1) b (by rw [z_table.2]; omega) (by omega) as ⟨e', _, he'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ (n := j.val), List.map_append, ← List.append_assoc, List.reverse_append]
    have := he' _ he
    rwa [eb, ex, show (cat1.tables.z, _) = fz j.val by rw [hfz]] at this
  · intro it it' e en' he
    simp only [prove.encode_loop1.body, en', bind_tc_ok, spec_ok]
    exact ⟨_, rfl, rfl, en ▸ he⟩
  rintro ⟨s', e3⟩ ⟨h, h2⟩
  obtain rfl : s = s' := h.symm
  have e1 : (List.ofFn y.1).map (fun a : ℤ => (cat1.tables.c, (a + 8).toNat)) = (List.range 128).map fc := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_ofFn, List.length_range]; rfl) fun j h h' => ?_
    rw [List.length_map, List.length_range] at h'
    have := congrArg (fun a : R => a ⟨j, by omega⟩) ec
    simp only [poly, low, Digest.Poly.of_apply, dif_pos (show j < cat1.T from h')] at this
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, hfc, this]
  have e2 : y.2.1.list.map (fun a : ℤ => (cat1.tables.z, (a + cat1.Z).toNat)) = (List.range 768).map fz := by
    rw [← ez, vec_eq_of (f := co _) (k := 0) fun j _ => by rw [zero_add], Vec.list_of, List.map_map, hfz]
    simp only [zero_add]; rfl
  have hr' : IsResponse _ _ _ 256 1024 := ⟨ec, lz, ez, fun n hn => by have := bc n hn; omega,
    fun i hi n hn => by have := bz i hi n hn; omega⟩
  have le : e3.symbols.val.length = 896 := by
    rw [h2.length, List.length_reverse, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range]
  refine spec_bind (stretch_named V _ _ (hinting_follows hm.serves.1 cat1.L1.step (by decide) rfl) (hinting_follows hm.serves.2 cat1.L2.step (by decide) rfl)
    hk hr' ⟨_, e3, true⟩ (some _) ⟨rfl, le.le, rfl, h2⟩) ?_
  rintro ⟨z, f⟩ ⟨m, em, -, -, -, -, hf⟩
  rw [encode, e1, e2, ← hm.e1, ← hm.e2, em]
  obtain ⟨_, _ | l⟩ := m <;> show (if f.hints_suffice = true then _ else _) ⦃ _ ⦄
  · rw [show f.hints_suffice = false from hf]; simp
  · rw [if_pos hf.1, show cat1.body = 852 from rfl]
    refine spec_mono (finish_spec hf.2) fun o h => ?_
    rw [h, Option.bind_some]
end VrfRefine.LatticeVrf
