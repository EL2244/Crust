import VrfRefine.LatticeVrf.Proof.Claim
import VrfRefine.LatticeVrf.Proof.Ct
/-! # Loops that append cells, and the value cells -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
/-- A loop whose turn j appends F j and checks G j. -/
theorem cells_loop {σ : Type} (pb : σ → Bytes) (pg : σ → Prop) {n w : ℕ} (F : Fin n → Bytes) (G : Fin n → Prop)
    (hw : ∀ j, (F j).length = w) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (e : Usize) (he : e.val = n) (s : σ)
    (hs : ∀ (i : Usize) (j : Fin n) it it' x, i.val = j → nextOf it = ok (some i, it') → (pb x).length + w ≤ (pb s).length + w * n →
      body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ pb x' = pb x ++ F j ∧ (pg x' ↔ pg x ∧ G j) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, e⟩, s) ⦃ r => pb r = pb s ++ (List.ofFn F).flatten ∧ (pg r ↔ pg s ∧ ∀ j, G j) ⦄ := by
  refine index_loop body (fun k x => pb x = pb s ++ ((List.ofFn F).take k).flatten ∧ (pb x).length = (pb s).length + w * k ∧
    (pg x ↔ pg s ∧ ∀ j, j.val < k → G j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi n' ⟨h1, h2, h3⟩
    have m : w * (i.val + 1) ≤ w * n := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at m
    refine WP.spec_mono (hs i ⟨i.val, he ▸ hi⟩ it it' x rfl n' (by omega)) ?_
    rintro _ ⟨x', rfl, h4, h5⟩
    refine ⟨_, rfl, ?_, by rw [h4, List.length_append, hw, h2]; ring, ?_⟩
    · rw [h4, h1, List.take_add_one, List.getElem?_eq_getElem (by simpa [he] using hi)]; simp
    · rw [h5, h3, and_assoc]
      refine and_congr_right fun _ => ⟨fun ⟨u, v⟩ j hj => ?_, fun u => ⟨fun j hj => u j (by omega), u _ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
      exacts [u j c, (Fin.ext c : j = ⟨i.val, _⟩) ▸ v]
  · rintro it it' x n' ⟨h1, -, h3⟩
    refine WP.spec_mono (hd it it' x n') fun _ h => ⟨x, h, ?_, ?_⟩
    · rw [h1, List.take_of_length_le (by simp [he])]
    · simpa [he] using h3
theorem flatMap_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (h : α → List β) :
    (List.ofFn f).flatMap h = (List.ofFn fun i => h (f i)).flatten := by rw [List.flatMap_def, List.map_ofFn]; rfl
theorem parity (c : I32) : (c &&& 1#i32).val = c.val % 2 := Scalar.i32_and_low c _ (k := 1) (by norm_num) (by simp)
theorem round_mod (n : ℕ) {t : ℕ} (h : t ≤ 200) : (n - n % 2 ^ t) % 256 ^ 25 = (n % 2 ^ 200 - n % 2 ^ 200 % 2 ^ t) % 256 ^ 25 := by
  have := Nat.mod_le (n % 2 ^ 200) (2 ^ t)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)] at this ⊢
  omega
theorem keeps_half (y H : ℕ) (h : 0 < H) (m : ℤ) :
    Keeps ((y / H % 2 ^ 14 : ℕ) : ℤ) m 16384 ↔ Keeps ((y % (H * 2 ^ 14) : ℕ) : ℤ) (m * H) (H * 2 ^ 14 : ℕ) := by
  have h' : (0 : ℤ) < H := by omega
  rw [← Nat.mod_mul_right_div_self, Int.natCast_div, Keeps, Keeps, Int.le_ediv_iff_mul_le h', Int.ediv_lt_iff_lt_mul h']
  exact and_congr_right' (by rw [show (16384 - m) * H = (H * 2 ^ 14 : ℕ) - m * H by push_cast; ring])
variable [X : Ext] {g : Oracle} (V : Views X g)
theorem value_cells_spec {h pk x b} (hi : IsInput V h pk x b) {cl claim} (hc : IsClaim cl claim) (c : I32) (z : Slice Poly)
    (hl : z.val.length = 36) (hz : Within (-2 ^ 23) (2 ^ 23) z.val) (o : alloc.vec.Vec U8) (ho : o.val.length + 100 < 2 ^ 32) (r) :
    expand.message.value_cells o h cl c z r ⦃ s => bytes s.1.val = bytes o.val ++
      ((List.ofFn (valuePhase b claim c.val (vec _ z.val))).flatMap fun ψ : ℤ =>
        toLE (cat1.logQ / 8) (ψ - ψ % (cat1.G * cat1.unit claim.length)).toNat) ∧
      (Fine s.2 ↔ Fine r ∧ ∀ i, Keeps (valuePhase b claim c.val (vec _ z.val) i % (cat1.G * cat1.unit claim.length))
        (c.val % 2 * (cat1.unit claim.length / 2)) (cat1.G * cat1.unit claim.length)) ⦄ := by
  unfold expand.message.value_cells expand.message.value_cells_loop
  obtain ⟨l1, l2, hu, -⟩ := hc.facts
  have h13 : params.SLACK_BITS.val = 13 := by simp [params.SLACK_BITS]
  have h25 : function.SCALAR_BYTES.val = 25 := by simp [function.SCALAR_BYTES]
  have := usize_big
  refine WP.spec_bind (unit_bits_spec hc) fun u hu' => ?_
  refine WP.spec_bind (dot_spec V hi z hl hz) fun d hd => ?_
  rw [flatMap_ofFn]
  refine cells_loop (n := cat1.m) (fun s : alloc.vec.Vec U8 × ct.RangeChecks => bytes s.1.val) (fun s => Fine s.2) _ _ (w := 25)
    (fun _ => toLE_length ..) _ _ scalars_val (o, r) ?_ ?_
  · rintro i j it it' ⟨y, t⟩ hj e hy
    have j4 : j.val < 4 := j.isLt
    replace hy : y.val.length + 25 ≤ o.val.length + 100 := by rwa [bytes_length, bytes_length] at hy
    simp only [expand.message.value_cells_loop.body, lattice_vrf.claim.Claim.impl.centres, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨c', hc'⟩
    step as ⟨w, hw⟩
    step as ⟨p, hp⟩
    step as ⟨ψ, hψ⟩
    step as ⟨k, hk⟩
    step as ⟨cell, hcell⟩
    step as ⟨a1, ha1⟩
    step as ⟨s, hs, hs'⟩
    step as ⟨y', hy'⟩
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    step as ⟨q, hq⟩
    step as ⟨q', hq'⟩
    step as ⟨m, hm, _⟩
    step as ⟨W, hW, _⟩
    rw [show k2.val = 14 by omega] at hq
    replace hq' : q'.val = q.val := by rw [hq']; exact hcast32 _ (by omega)
    replace hW : W.val = 16384 := by rw [hW, h13]; simp [I32.size, I32.numBits, Int.bmod]; decide
    rw [parity] at hm
    have eψ : valuePhase b claim c.val (vec _ z.val) j = (num ψ % 2 ^ 200 : ℕ) := by
      have dv : (2 ^ 200 : ℤ) ∣ 2 ^ 256 := pow_dvd_pow 2 (by norm_num)
      rw [valuePhase, ← hd, ← hc.centres, value, value, ← hj, ← get_bang ha, ← get_bang hv, Q_cast, Int.natCast_mod, hψ, hp,
        Int.natCast_mod, Nat.cast_mul, hw, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Int.emod_emod_of_dvd _ dv,
        show c'.val = c.val by simp [hc'], mul_comm c.val]
      exact (Int.ModEq.sub_left _ (((Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul_left _)).of_dvd dv)).symm
    have eG : (cat1.G * cat1.unit claim.length : ℤ) = (2 ^ k.val : ℕ) := by
      rw [← Nat.cast_mul, hu, show cat1.G = 2 ^ 13 by rfl, ← pow_add]; congr 2; omega
    have eU : (cat1.unit claim.length / 2 : ℤ) = (2 ^ k1.val : ℕ) := by
      rw [hu, show 200 - 2 * claim.length = k1.val + 1 by omega, pow_succ, Nat.cast_mul]; exact Int.mul_ediv_cancel _ two_ne_zero
    refine WP.spec_bind (keeps_spec t q' m W (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)) fun t' ht => ?_
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hy', bytes_append, hs, h25, List.slice, List.drop_zero, bytes_take, Array.val_to_slice, ha1, toLE_take 25 7, eψ, eG, ← Int.natCast_mod,
        ← Nat.cast_sub (Nat.mod_le _ _), Int.toNat_natCast, hcell, toLE_congr 25 (round_mod _ (by omega))]
    · rw [ht, hq', hq, hm, hW, keeps_half _ _ (by positivity), eψ, eG, eU, ← Int.natCast_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), ← pow_add, show k1.val + 14 = k.val by omega]
  · rintro it it' ⟨y, t⟩ e
    simp only [expand.message.value_cells_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
end VrfRefine.LatticeVrf
