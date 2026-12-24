import VrfRefine.LatticeVrf.Proof.Ring
import VrfRefine.LatticeVrf.Proof.StretchLoops
/-! # Stretch, for any form of Cut -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice Ntt expand.stretch
open Common (Bytes)
namespace Stretch

theorem mul_small (f g : R) {a b : ℤ} (hf : ∀ u, |f u| ≤ a) (hg : ∀ u, |g u| ≤ b) (u) : |(f * g) u| ≤ 256 * a * b := by
  refine (Digest.Poly.abs_mul_le f g b hg u).trans (mul_le_mul_of_nonneg_right ?_ ((abs_nonneg _).trans (hg u)))
  simpa using Finset.sum_le_card_nsmul Finset.univ _ a fun v _ => hf v
theorem phase_small {r n n' : ℕ} {L : Layer r n n'} {Q a b : ℤ} (hL : Reduced Q L) {c : R} {z : Vec n'} (hc : ∀ u, |c u| ≤ a)
    (hz : ∀ l u, |z l u| ≤ b) (d i u) : |L.phase c z d i u| ≤ 256 * a * Q + n' * (256 * Q * b) := by
  have ab {x : ℤ} (h : 0 ≤ x ∧ x < Q) : |x| ≤ Q := abs_le.2 ⟨by omega, h.2.le⟩
  simp only [Layer.phase, Mat.app, Digest.Poly.add_apply, Digest.Poly.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add (mul_small _ _ hc (fun u => ab (hL.1 d i u)) u) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => mul_small _ _ (fun u => ab (hL.2 d i l u)) (hz l) u
theorem vec_eq {n} {l : List Poly} {v : Vec n} (h : ∀ i u, co l (256 * i.val + u.val) = v i u) : vec n l = v := by
  funext i; ext u; rw [vec_co, h]
theorem zeros_spec (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) (Array.repeat 256#usize 0#i32) n
    ⦃ v => v.val.length = n.val ∧ ∀ j < 256 * n.val, co v.val j = 0 ⦄ := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 (Array.repeat 256#usize 0#i32) fun _ _ => rfl)
  refine spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v h => ⟨h.2, fun j hj => ?_⟩
  rw [co, h.1, getElem!_pos (List.replicate _ _) _ (by simp; omega), List.getElem_replicate, arepeat _ _ (by simp; omega)]; rfl

theorem digit_bound {P B y r : ℤ} (hy : 0 ≤ y ∧ y < P) (r0 : 0 ≤ r) (r1 : r < B) : 0 ≤ y + P * r ∧ y + P * r < P * B := by
  constructor <;> nlinarith [hy.1, hy.2]
theorem last_bound {P y r : ℤ} (hy : 0 ≤ y ∧ y < P) (hr : |r| ≤ 4) : |y - P * r| ≤ 5 * P := by
  rw [abs_le] at *
  constructor <;> nlinarith [hy.1, hy.2, hr.1, hr.2]

/-- One digit of Masked.digits. -/
def digit (M : Masked) {σ : Type} {n : ℕ} (cut : Cut σ M.ℓ n) (φ : Blocks M.ℓ n) (y : Vec n) (d : Fin M.ℓ) : StateM σ (Vec n) := do
  let u ← cut d.castSucc (M.q / M.B : ℕ) fun i => .of fun k => (φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * y i k) % M.q
  pure fun i => .of fun k => y i k + M.B ^ d.val * (u i k % M.B)
theorem digit_run (M : Masked) {σ : Type} {n : ℕ} (cut : Cut σ M.ℓ n) (φ : Blocks M.ℓ n) (d : Fin M.ℓ) (t : σ) :
    (((List.finRange M.ℓ).take (d.val + 1)).foldlM (digit M cut φ) 0).run t =
      let m := (((List.finRange M.ℓ).take d.val).foldlM (digit M cut φ) 0).run t
      let u := (cut d.castSucc (M.q / M.B : ℕ) fun i => .of fun k => (φ d i k - (M.q / M.B ^ (d.val + 1) : ℕ) * m.1 i k) % M.q).run m.2
      (fun i => .of fun k => m.1 i k + M.B ^ d.val * (u.1 i k % M.B), u.2) := by
  rw [List.take_succ_eq_append_getElem (by simp), List.foldlM_append, List.getElem_finRange]; rfl
theorem digits_run (M : Masked) {σ : Type} {n : ℕ} (cut : Cut σ M.ℓ n) (φ : Blocks M.ℓ n) (t : σ) :
    (M.digits cut φ).run t = let m := ((List.finRange M.ℓ).foldlM (digit M cut φ) 0).run t
      let u := (cut (Fin.last _) (M.B ^ M.ℓ) m.1).run m.2
      (fun i => .of fun k => m.1 i k - M.B ^ M.ℓ * u.1 i k, u.2) := rfl
theorem stretch_run {P : Params} {σ : Type} (K : Head P) (cut1 cut2) (c z) (t : σ) :
    (Vrf.Lattice.stretch K cut1 cut2 c z).run t = let m := (P.L1.digits cut1 (K.K1.phase c z)).run t
      (P.L2.digits cut2 (K.K2.phase c m.1)).run m.2 := rfl
/-- The sizes that layers 1 and 2 share. -/
structure Fits (l : params.StretchLayer) (M : Masked) (n : ℕ) : Prop where
  (q : l.modulus_bits.val = M.logq) (B : l.base_bits.val = M.logB) (ℓ : l.digits.val = M.ℓ) (hn : n ≤ 9) (hℓ : M.ℓ ≤ 6) (hq : M.logq ≤ 20)
  (hB : M.logB ≤ 4) (w0 : 12 + M.logB ≤ M.logq) (w1 : M.logq ≤ 16 + M.logB) (t0 : 12 ≤ M.ℓ * M.logB) (t1 : M.ℓ * M.logB ≤ 16)
  (t2 : M.ℓ * M.logB ≤ M.logq)

section
variable {C σ : Type} (I : expand.stretch.Cut C) (Rel : ℕ → C → σ → Prop) {l : params.StretchLayer} {M : Masked} {n : ℕ} (F : Fits l M n)
  {cut : Cut σ M.ℓ n} (h : Follows I Rel l cut)
include F h
theorem digits_loop (rank : Usize) (hr : rank.val = n) (φ : alloc.vec.Vec Res) (lφ : φ.val.length = M.ℓ * n) (f : Blocks M.ℓ n)
    (hφ : blocks M.ℓ n φ.val = fun a i => coef (· % qq) (f a i)) (hf : ∀ a i u, |f a i u| ≤ 2 ^ 46) (y : Polys) (ly : y.val.length = n)
    (hy : ∀ j < 256 * n, co y.val j = 0) (k : ℕ) (hk : k + M.ℓ ≤ 12) (s t) (hs : Rel k s t) :
    stretch_layer_loop0 I ⟨0#u32, l.digits⟩ l.number l.modulus_bits l.base_bits l.digits l.mask_factor l.hint_step s rank φ y ⦃ s' y' =>
      let m := ((List.finRange M.ℓ).foldlM (digit M cut f) 0).run t
      y'.val.length = n ∧ vec n y'.val = m.1 ∧ Rel (k + M.ℓ) s' m.2 ∧ ∀ j < 256 * n, 0 ≤ co y'.val j ∧ co y'.val j < 2 ^ (M.ℓ * M.logB) ⦄ := by
  obtain ⟨eq, eB, eℓ, hn, hℓ, hq, hB, w0, w1, t0, t1, t2⟩ := F
  unfold stretch_layer_loop0
  refine span_loop steps32 _ (fun d x => let m := (((List.finRange M.ℓ).take d).foldlM (digit M cut f) 0).run t
      x.2.val.length = n ∧ vec n x.2.val = m.1 ∧ Rel (k + d) x.1 m.2 ∧ ∀ j < 256 * n, 0 ≤ co x.2.val j ∧ co x.2.val j < 2 ^ (d * M.logB))
    _ _ _ _ ?_ ?_ ?_
  · simp only [show (0#u32).val = 0 from rfl, List.take_zero, List.foldlM_nil]
    exact ⟨ly, vec_eq fun i u => hy _ (by omega), hs, fun j hj => by simp [hy j hj]⟩
  · rintro d it it' ⟨s, y⟩ - hd e ⟨ly, ey, hs, by'⟩
    dsimp only at ly ey hs by'
    simp only [stretch_layer_loop0.body, e, bind_tc_ok, ring.DEGREE]
    rw [eℓ] at hd
    have a0 : (d.val + 1) * M.logB ≤ M.ℓ * M.logB := Nat.mul_le_mul_right _ hd
    have a1 := add_one_mul d.val M.logB
    step as ⟨i6, e6⟩
    have a2 : i6.val * l.base_bits.val = (d.val + 1) * M.logB := by rw [e6, eB]
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    have p8 := pow_le (show i8.val ≤ 20 by omega)
    step with shl_u_spec as ⟨scale, es⟩
    step with zeros_spec as ⟨u, lu, _⟩
    step as ⟨i9, e9⟩
    have pd := pow_le (show d.val * M.logB ≤ 16 by omega)
    have b0 (j) (hj : j < 256 * n) : 0 ≤ co y.val j ∧ co y.val j ≤ 2 ^ 20 := by have := by' j hj; omega
    apply spec_bind (residue_loop i9 rank l.modulus_bits d φ y u scale
      (fun j => if hj : j < 256 * n then f ⟨d, hd⟩ ⟨j / 256, by omega⟩ ⟨j % 256, by omega⟩ else 0) (by rw [e9, hr]) hr hn hℓ hd (by omega)
      lφ ly (by omega) (by omega) (fun j hj => ?_) b0)
    swap
    · rw [dif_pos hj]
      refine ⟨?_, hf _ _ _⟩
      have := congrArg (fun b : Blocks M.ℓ n => b ⟨d, hd⟩ ⟨j / 256, by omega⟩ ⟨j % 256, by omega⟩) hφ
      simp only [blocks, poly, coef, Digest.Poly.of_apply] at this
      rw [← this, co, show (256 * (n * d.val) + j) / 256 = n * d.val + j / 256 by omega, show (256 * (n * d.val) + j) % 256 = j % 256 by omega]
    rintro u1 ⟨lu1, eu1⟩
    step with UScalar.cast_inBounds_spec as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    have pq := pow_le hq
    have := h (k + d.val) (by omega) (Fin.castSucc ⟨d, hd⟩) i10 i11 u1.deref s _ e10 (by omega) (by omega) (by simpa [Rust.deref_val] using lu1)
      (within_iff.2 fun j hj => by
        rw [Rust.deref_val, lu1] at hj
        rw [Rust.deref_val, eu1 j hj, eq]
        exact ⟨Int.emod_nonneg _ (by omega), (Int.emod_lt_of_pos _ (by omega)).le.trans pq.2⟩) hs
    apply spec_bind this
    rintro ⟨r, s'⟩ ⟨lr, er, hs', -⟩
    have a3 : d.val * l.base_bits.val = d.val * M.logB := by rw [eB]
    step as ⟨i12, e12⟩
    rw [← a3, ← e12] at pd
    step with shl_u_spec as ⟨place, ep⟩
    step as ⟨i13, e13⟩
    apply spec_bind (digit_loop i13 l.base_bits y r place (by rw [e13, hr]) (by omega) ly lr (by omega) b0)
    rintro y1 ⟨ly1, ey1⟩
    have W : (2 : ℤ) ^ i11.val = (M.q / M.B : ℕ) := by
      rw [Masked.q, Masked.B, Nat.pow_div (by omega) (by decide), e11, eq, eB]; norm_cast
    have U : vec n u1.deref.val = fun i => .of fun k => (f ⟨d, hd⟩ i k - (M.q / M.B ^ (d.val + 1) : ℕ) * vec n y.val i k) % M.q := by
      refine vec_eq fun i u => ?_
      have := i.isLt
      have := u.isLt
      rw [Rust.deref_val, eu1 _ (by omega), dif_pos (by omega), Digest.Poly.of_apply, vec_co, Masked.q, Masked.B, ← pow_mul,
        Nat.pow_div (by rw [mul_comm]; omega) (by decide), es, one_mul, e8, e7, a2, eq, mul_comm M.logB]
      simp only [show (256 * i.val + u.val) / 256 = i.val by omega, show (256 * i.val + u.val) % 256 = u.val by omega]
      norm_cast
    rw [W, U, ey] at er hs'
    have pl : place.val = (M.B : ℤ) ^ d.val := by rw [ep, one_mul, e12, a3, Masked.B, mul_comm, pow_mul]; norm_cast
    have pB : (2 : ℤ) ^ l.base_bits.val = M.B := by rw [eB, Masked.B]; norm_cast
    refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [digit_run M cut f ⟨d, hd⟩]
    dsimp only at er hs' ⊢
    refine ⟨ly1, vec_eq fun i u => ?_, hs', fun j hj => ?_⟩
    · have := i.isLt
      have := u.isLt
      rw [ey1 _ (by omega), ← vec_co, ← vec_co, pl, pB, er, ey, Digest.Poly.of_apply]
    · rw [ey1 j hj, a1, pow_add, ep, one_mul, e12, a3, eB]
      exact digit_bound (by' j hj) (Int.emod_nonneg _ (by positivity)) (Int.emod_lt_of_pos _ (by positivity))
  · rintro it it' ⟨s, y⟩ e h
    simp only [stretch_layer_loop0.body, e, bind_tc_ok]
    rw [show max (0#u32).val l.digits.val = M.ℓ by simp [eℓ], List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, h⟩

theorem layer_spec [X : Ext] [D : Cache] {key : keys.PublicKey} {n' : ℕ} {L : Layer M.ℓ n n'} {i : Usize} (hL : IsLayer key i L)
    (hi : l.number.val = i.val + 1) (h7 : l.number.val < 7) (hr : params.RANKS.val[l.number.val]!.val = n) (c : Poly) (z : Slice Poly)
    (lz : z.val.length = n') (hf : ∀ a i u, |L.phase (poly c) (vec n' z.val) a i u| ≤ 2 ^ 46) (k : ℕ) (hk : k + M.ℓ < 12) (s t)
    (hs : Rel k s t) : stretch_layer I key l c z s ⦃ y s' => let m := (M.digits cut (L.phase (poly c) (vec n' z.val))).run t
      y.val.length = n ∧ vec n y.val = m.1 ∧ Rel (k + M.ℓ + 1) s' m.2 ∧ ∀ j < 256 * n, |co y.val j| ≤ 5 * 2 ^ (M.ℓ * M.logB) ⦄ := by
  have ⟨eq, eB, eℓ, hn, hℓ, hq, hB, w0, w1, t0, t1, t2⟩ := F
  unfold stretch_layer ring.DEGREE
  step with aread as ⟨rank, er⟩
  rw [← er] at hr
  step as ⟨i', ei⟩
  obtain rfl : i' = i := by scalar_tac
  apply spec_bind (hL c z lz); rintro φ ⟨lφ, -, eφ⟩
  step with zeros_spec as ⟨y, ly, hy⟩
  apply spec_bind (digits_loop I Rel F h rank hr φ lφ _ eφ hf y (by omega) (hr ▸ hy) k (by omega) s t hs)
  rintro ⟨s1, y1⟩ ⟨ly1, ey1, hs1, b1⟩
  have a : l.digits.val * l.base_bits.val = M.ℓ * M.logB := by rw [eℓ, eB]
  step as ⟨w, ew⟩
  step with UScalar.cast_inBounds_spec as ⟨i1, e1⟩
  have p := pow_le t1
  have b0 (j) (hj : j < 256 * n) : 0 ≤ co y1.val j ∧ co y1.val j ≤ 2 ^ 20 := by have := b1 j hj; omega
  have := h (k + M.ℓ) hk (Fin.last _) i1 w y1.deref s1 _ (by simp [e1, eℓ]) (by omega) (by omega) (by simpa [Rust.deref_val] using ly1)
    (within_iff.2 fun j hj => by rw [Rust.deref_val, ly1] at hj; rw [Rust.deref_val]; exact b0 j hj) hs1
  apply spec_bind this
  rintro ⟨r, s2⟩ ⟨lr, er, hs2, br⟩
  rw [a] at ew
  have br' (j) (hj : j < 256 * n) : |co r.val j| ≤ 4 := by
    have := br j hj
    rwa [Rust.deref_val, ew, Int.ediv_eq_zero_of_lt (b1 j hj).1 (b1 j hj).2, sub_zero] at this
  step as ⟨i2, e2⟩
  apply spec_bind (last_loop i2 w y1 r (by rw [e2, hr]) (by omega) ly1 lr b0 br')
  rintro y2 ⟨ly2, ey2⟩
  have W : (2 : ℤ) ^ w.val = (M.B : ℤ) ^ M.ℓ := by rw [ew, Masked.B, mul_comm, pow_mul]; norm_cast
  rw [Rust.deref_val, W, ey1] at er hs2
  rw [digits_run]
  dsimp only at er hs2 ⊢
  refine (spec_ok _).2 ⟨ly2, vec_eq fun i u => ?_, hs2, fun j hj => ?_⟩
  · have := i.isLt
    have := u.isLt
    rw [ey2 _ (by omega), ← vec_co, ← vec_co, W, er, ey1, Digest.Poly.of_apply]
  · rw [ey2 j hj, ew]; exact last_bound (b1 j hj) (br' j hj)
end
end Stretch
open Stretch

variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
theorem stretch_spec {C σ : Type} (I : expand.stretch.Cut C) (Rel : ℕ → C → σ → Prop) {cut1 cut2} (h1 : Follows I Rel layer1 cut1)
    (h2 : Follows I Rel layer2 cut2) {k K K7 pk} (hk : IsKey V k K K7 pk) {r c z} (hr : IsResponse r c z 256 1024) (s t) (h : Rel 0 s t) :
    expand.stretch.stretch I k r s ⦃ y s' => let m := (stretch K cut1 cut2 (low c) z).run t
      y.val.length = 9 ∧ vec _ y.val = m.1 ∧ Rel 12 s' m.2 ⦄ := by
  have F1 : Fits layer1 cat1.L1 cat1.n1 := by constructor <;> decide
  have F2 : Fits layer2 cat1.L2 cat1.n2 := by constructor <;> decide
  have hc (u) : |poly r.c u| ≤ 256 := abs_le.2 (hr.bc u u.isLt)
  have s1 : Array.index_usize params.STRETCH_LAYERS 0#usize = ok layer1 := by unfold params.STRETCH_LAYERS; rfl
  have s2 : Array.index_usize params.STRETCH_LAYERS 1#usize = ok layer2 := by unfold params.STRETCH_LAYERS; rfl
  simp only [expand.stretch.stretch, s1, s2, bind_tc_ok, stretch_run]
  apply spec_bind (layer_spec I Rel F1 h1 hk.l1 rfl (by decide) (by unfold params.RANKS; rfl) r.c r.z.deref (by rw [Rust.deref_val]; exact hr.lz)
    (fun a i u => (phase_small hk.r1 hc (b := 1024) (fun l u => abs_le.2 (Rust.deref_val r.z ▸ hr.bz l (hr.lz ▸ l.isLt) u u.isLt)) a i u).trans (by decide))
    0 (by decide) s t h)
  rintro ⟨z1, s1⟩ ⟨lz, ez, hs, bz⟩
  refine spec_mono (layer_spec I Rel F2 h2 hk.l2 rfl (by decide) (by unfold params.RANKS; rfl) r.c z1.deref (by simpa [Rust.deref_val] using lz)
    (fun a i u => (phase_small hk.r2 hc (b := 5 * 2 ^ 12) (fun l u => ?_) a i u).trans (by decide)) 7 (by decide) s1 _ hs) ?_
  · have := l.isLt
    have := u.isLt
    rw [vec_co, Rust.deref_val]; exact bz _ (by omega)
  · rintro ⟨y, s2⟩ ⟨ly, ey, hs2, -⟩
    simp only [Rust.deref_val, ez, hr.ez, hr.ec] at ey hs2 ez
    exact ⟨ly, ey, hs2⟩
end VrfRefine.LatticeVrf
