import VrfRefine.LatticeVrf.Proof.MessageBind
/-! # The first message and the challenge -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
omit X D in
theorem low_get {a : Poly} {c : Fin cat1.T → ℤ} (ha : poly a = low c) (j : Fin cat1.T) : (a.val[j.val]!).val = c j := by
  have : j.val < 128 := j.isLt
  rw [← at'_low_val (by decide) c j, ← ha, at'_of_lt _ (by omega)]; rfl
theorem first_message_spec {k K K7 pk} (hk : IsKey V k K K7 pk) {h x b} (hi : IsInput V h pk x b) {cl claim} (hc : IsClaim cl claim)
    (a : Poly) (c : Fin cat1.T → ℤ) (ha : poly a = low c) (z : alloc.vec.Vec Poly) (hz : z.val.length = 9) :
    expand.message.first_message k h cl a z ⦃ m => bytes m.bytes.val = firstMessage K7 b claim c (fan K (low c) (vec _ z.val)) ∧
      Is m.guard_passed (FanGuards K (low c) (vec _ z.val) ∧ ∀ j, TestGuards K7 b claim (c j) (fan K (low c) (vec _ z.val) j)) ⦄ := by
  unfold expand.message.first_message expand.message.first_message_loop0 expand.message.first_message_loop1
  have := usize_big
  have hT : params.TESTS.val = 128 := by simp [params.TESTS]
  have hl := hc.facts.2.1
  have lb : cl.bytes.val.length = claim.length := by rw [← hc.bytes, bytes_length]
  step as ⟨r0, h0⟩
  refine WP.spec_bind (fan_spec V hk a z hz r0) ?_
  rintro ⟨v, r1⟩ ⟨lv, hv, h1⟩
  rw [ha] at hv h1
  generalize fan K (low c) (vec _ z.val) = zs at hv ⊢
  generalize FanGuards K (low c) (vec _ z.val) = G at h1 ⊢
  simp only [uncurry_apply_pair, lattice_vrf.claim.Claim.as_bytes, bind_tc_ok, lift]
  have ll : cl.bytes.deref.len.val = claim.length := by rw [Slice.len_val, Slice.length, deref_val, lb]
  step as ⟨i, hi'⟩
  refine WP.spec_bind (Pₘ := fun r => r.val = 6244) ?_ fun i1 hi1 => ?_
  · unfold expand.message.BYTES_PER_TEST
    have : params.BINDING_ROWS.val = 8 := by simp [params.BINDING_ROWS]
    have : expand.message.BINDING_CELL_BYTES.val = 3 := by simp [expand.message.BINDING_CELL_BYTES]
    have : function.SCALAR_BYTES.val = 25 := by simp [function.SCALAR_BYTES]
    have := degree_val; have := scalars_val
    step*
  step as ⟨i2, hi2⟩
  rw [hT, hi1] at hi2
  step as ⟨i3, hi3⟩
  refine WP.spec_bind (extend_spec _ _ (by simp; omega)) fun o1 ho1 => ?_
  have e1 : bytes o1.val = toLE 2 claim.length := by
    rw [ho1, with_capacity_val, List.nil_append, Array.val_to_slice, u16_to_le, le_eq,
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [ll]; exact hl.trans_lt (by decide)), ll]
  have l1 : o1.val.length = 2 := by rw [← bytes_length, e1, toLE_length]
  refine WP.spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun o2 ho2 => ?_
  rw [deref_val] at ho2
  have l2 : o2.val.length ≤ 101 := by rw [ho2, List.length_append]; omega
  have lc (j : Fin cat1.T) : ((bindPhase K7 (c j) (zs j)).list.flatMap fun φ : ℤ => toLE cat1.cell (φ / cat1.Δ).toNat).length = 6144 :=
    (flatMap_length (w := 3) (fun _ => toLE_length ..) _).trans (by rw [Vec.list_length]; rfl)
  refine WP.spec_bind (cells_loop (n := cat1.T) (fun s : ct.RangeChecks × alloc.vec.Vec U8 => bytes s.2.val) (fun s => Fine s.1) _
    (fun j => ∀ i u, Keeps (bindPhase K7 (c j) (zs j) i u % cat1.Δ) (c j % 2) cat1.Δ) lc _ _ hT (r1, o2) ?_ ?_) ?_
  · rintro i j it it' ⟨t, y⟩ hj e hy
    have jT : j.val < 128 := j.isLt
    replace hy : y.val.length + 6144 ≤ o2.val.length + 786432 := by rwa [bytes_length, bytes_length] at hy
    simp only [expand.message.first_message_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨w, hw⟩
    obtain ⟨h2, -, h3⟩ := hv j jT
    rw [← hj, ← get_bang hw, ← deref_val] at h2 h3
    refine WP.spec_bind (binding_cells_spec V hk p _ h2 y (by omega) t) ?_
    rintro ⟨y', t'⟩ h4
    rw [h3, get_bang hp, hj, low_get ha] at h4
    exact (WP.spec_ok _).2 ⟨_, rfl, h4⟩
  · rintro it it' ⟨t, y⟩ e
    simp only [expand.message.first_message_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  rintro ⟨r2, o3⟩ ⟨ho3, h2⟩
  have l3 : o3.val.length ≤ 101 + 786432 := by
    have := congrArg List.length ho3
    rw [List.length_append, length_rows lc, bytes_length, bytes_length, show cat1.T = 128 by rfl] at this
    dsimp only at this; omega
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (cells_loop (n := cat1.T) (w := 100) (fun s : ct.RangeChecks × alloc.vec.Vec U8 => bytes s.2.val)
    (fun s => Fine s.1) (fun j => (List.ofFn (valuePhase b claim (c j) (zs j))).flatMap fun ψ : ℤ =>
      toLE (cat1.logQ / 8) (ψ - ψ % (cat1.G * cat1.unit claim.length)).toNat)
    (fun j => ∀ i, Keeps (valuePhase b claim (c j) (zs j) i % (cat1.G * cat1.unit claim.length))
      (c j % 2 * (cat1.unit claim.length / 2)) (cat1.G * cat1.unit claim.length))
    (fun _ => (flatMap_length (w := 25) (fun _ => toLE_length ..) _).trans (by rw [List.length_ofFn]; rfl)) _ _ hT (r2, o3) ?_ ?_) ?_
  · rintro i j it it' ⟨t, y⟩ hj e hy
    have jT : j.val < 128 := j.isLt
    replace hy : y.val.length + 100 ≤ o3.val.length + 12800 := by rwa [bytes_length, bytes_length] at hy
    simp only [expand.message.first_message_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨w, hw⟩
    obtain ⟨h2, h5, h3⟩ := hv j jT
    rw [← hj, ← get_bang hw, ← deref_val] at h2 h3 h5
    refine WP.spec_bind (value_cells_spec V hi hc p _ h2 (fun l hl n hn => ?_) y (by omega) t) ?_
    · have := h5 l hl n hn; omega
    rintro ⟨y', t'⟩ h4
    rw [h3, get_bang hp, hj, low_get ha] at h4
    exact (WP.spec_ok _).2 ⟨_, rfl, h4⟩
  · rintro it it' ⟨t, y⟩ e
    simp only [expand.message.first_message_loop1.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  rintro ⟨r3, o4⟩ ⟨ho4, h3⟩
  simp only [uncurry_apply_pair]
  step as ⟨p, hp⟩
  refine ⟨?_, hp.congr ?_⟩
  · rw [ho4, ho3, ho2, bytes_append, e1, hc.bytes]; rfl
  · rw [h3, h2, h1, and_iff_right h0, and_assoc, ← forall_and]; rfl
omit D in
theorem challenge_spec {h pk x b} (hi : IsInput V h pk x b) (m) :
    expand.message.challenge h m ⦃ ch => bytes ch.val = read (g (hashIn cat1 pk x 1 (bytes m.bytes.val))) 0 16 ⦄ := by
  unfold expand.message.challenge
  refine WP.spec_bind (V.stream _ _ _ _ _ hi.hash) fun s hs => ?_
  rw [deref_val, show byte hash.CHALLENGE = 1 by simp [hash.CHALLENGE, byte]] at hs
  generalize g _ = f at hs ⊢
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine WP.spec_bind (V.fill s f 0 _ hs (by simp)) ?_
  rintro ⟨_, y⟩ ⟨-, hy⟩
  rw [show (Array.repeat 16#usize 0#u8).to_slice.val.length = 16 by simp] at hy
  simp only [uncurry_apply_pair, WP.spec_ok]
  rw [Array.from_slice_val _ _ (by rw [← bytes_length, hy, read_length]; rfl), hy]
omit X D in
theorem bit_spec (ch : expand.message.Challenge) (s : cat1.Stream) (h : bytes ch.val = read s 0 16) (j : Usize) (j' : Fin cat1.T)
    (hj : j.val = j') : ch.bit j ⦃ c => Is c (challenge s j' ≠ 0) ⦄ := by
  unfold expand.message.Challenge.bit
  have : j'.val < 128 := j'.isLt
  step as ⟨i, hi⟩
  step as ⟨y, hy⟩
  step as ⟨k, hk⟩
  step as ⟨t, ht, _⟩
  step as ⟨u, hu⟩
  refine WP.spec_mono (odd_spec u) fun c hc => hc.congr ?_
  have i16 : i.val < 16 := by omega
  have e : y.val = word s i.val 1 := by
    have m : i.val < cat1.stream := i16.trans (by decide)
    rw [hy, ← bytes_getD, h, read, List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
    simp [word, m]
  rw [hu, U8.cast_U64_val_eq, ht, Nat.shiftRight_eq_div_pow, e, hi, hk, hj, challenge]
  omega
omit X D in
theorem answered_spec (ch : expand.message.Challenge) (s : cat1.Stream) (h : bytes ch.val = read s 0 16) (a : Poly) (c : Fin cat1.T → ℤ)
    (ha : poly a = low c) : ch.is_answered_by a ⦃ r => r = true ↔ ∀ j, c j % 2 = challenge s j ⦄ := by
  unfold expand.message.Challenge.is_answered_by expand.message.Challenge.is_answered_by_loop
  have hT : params.TESTS.val = 128 := by simp [params.TESTS]
  refine WP.spec_mono (all_loop _ (fun i => ∀ j : Fin cat1.T, j.val = i → c j % 2 = challenge s j) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [expand.message.Challenge.is_answered_by_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    obtain ⟨j, hj⟩ : ∃ j : Fin cat1.T, i.val = j := ⟨⟨i.val, hi.trans_eq hT⟩, rfl⟩
    refine WP.spec_bind (bit_spec ch s h i j hj) fun b hb => ?_
    step as ⟨d, hd⟩
    step as ⟨p, hp⟩
    step as ⟨m, hm, _⟩
    rw [parity, get_bang hp, hj, low_get ha] at hm
    refine ⟨_, rfl, ?_⟩
    have : challenge s j = 0 ∨ challenge s j = 1 := by rw [challenge]; omega
    rw [Bool.and_eq_true, decide_eq_true_eq, hd, eq_iff_iff, IScalar.eq_equiv, hm,
      show (1#i32).val = 1 by simp]
    refine and_congr_right' ⟨fun u j' e => ?_, fun u => by have := u j hj.symm; omega⟩
    obtain rfl : j' = j := Fin.ext (e.trans hj)
    omega
  · intro it it' x e
    simp only [expand.message.Challenge.is_answered_by_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
  · intro r hr
    rw [hr, hT]
    exact ⟨fun u j => u.2 j (Nat.zero_le _) j.isLt j rfl, fun u => ⟨rfl, fun _ _ _ j _ => u j⟩⟩
end VrfRefine.LatticeVrf
