import VrfRefine.LatticeVrf.Proof.Sample
import VrfRefine.LatticeVrf.Proof.Ring
/-! # The layers of a key as matrices -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
/-- The modulus, rows and columns of layer i + 1. -/
abbrev modOf (i : ℕ) : ℕ := (cat1.layers.getD i (0, 0)).1
abbrev rowsOf (i : ℕ) : ℕ := (cat1.layers.getD i (0, 0)).2
def colsOf (i : ℕ) : ℕ := [3, 4, 9, 9, 9, 9, 36][i]!
theorem sizes : ∀ i < 7, rowsOf i ≤ 72 ∧ 0 < colsOf i ∧ colsOf i ≤ 36 ∧ rowsOf i * colsOf i ≤ 648 ∧ (modOf i : ℤ) ≤ qq ∧ 0 < bits (modOf i) ∧
    bits (modOf i) ≤ 48 ∧ ((modOf i : ℤ), bits (modOf i)) ∈ [(2 ^ 15, 15), (2 ^ 20, 20), (qq, 48)] ∧ cat1.offset (i + 1) ≤ 323328 := by
  decide +kernel
theorem shapes_spec (i : Usize) (h : i.val < 7) : Array.index_usize params.SHAPES i ⦃ s => s.rows.val = rowsOf i.val ∧
    s.columns.val = colsOf i.val ∧ s.modulus.val = modOf i.val ∧ s.bits.val = bits (modOf i.val) ⦄ := by
  step as ⟨s, e⟩
  have : ∀ i < 7, let s := params.SHAPES.val[i]!
      s.rows.val = rowsOf i ∧ s.columns.val = colsOf i ∧ s.modulus.val = modOf i ∧ s.bits.val = bits (modOf i) := by
    unfold params.SHAPES params.PRIME params.BINDING_ROWS; decide +kernel
  rw [e, ← getElem!_pos]; exact this _ h
theorem ranks_spec (i : Usize) (h : i.val < 7) : Array.index_usize params.RANKS i ⦃ r => r.val = colsOf i.val ⦄ := by
  step as ⟨s, e⟩
  have : ∀ i < 7, (params.RANKS.val[i]!).val = colsOf i := by unfold params.RANKS; decide +kernel
  rw [e, ← getElem!_pos]; exact this _ h
theorem forall_push {α} [Inhabited α] {P : ℕ → α → Prop} {l : List α} {i x} (hl : l.length = i) (h : ∀ j < i, P j l[j]!) (hx : P i x) :
    ∀ j < i + 1, P j (l ++ [x])[j]! := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h j hj
  · rwa [List.getElem!_append_right _ _ _ (by omega), hl, Nat.sub_self]
/-- The matrix with the coefficients t 0, t 1, .., row by row. -/
def flat (t : ℕ → ℤ) (cols i l : ℕ) : R := .of fun u => t (256 * (i * cols + l) + u)
theorem matrix_flat (e : Slice Res) (cols : Usize) (rows : ℕ) (t : ℕ → ℤ) (h0 : 0 < cols.val) (hc : cols.val ≤ 36) (hr : rows ≤ 72)
    (hl : e.val.length = rows * cols.val) {q : ℤ} (hq : q ≤ qq) (hb : Within 0 (q - 1) e.val) (ht : ∀ k < 256 * e.val.length, co e.val k = t k) :
    ring.Matrix.new e cols ⦃ m => IsMatrix m rows cols.val (flat t cols.val) ⦄ := by
  refine WP.spec_mono (matrix_new_spec e cols rows h0 hc hr hl fun i hi n hn => ?_) fun m h => h.congr fun i hi l hl' => ?_
  · have := hb i hi n hn; unfold qq at *; omega
  · have : i * cols.val + l < e.val.length := by nlinarith
    ext u
    exact (vec_co _ e.val ⟨_, this⟩ u).trans (ht _ (by have := u.isLt; dsimp only; omega))
variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
include V
omit D in
theorem drawn_spec (s f) (h : V.At s f 0) {i : ℕ} (hi : i < 7) (sh : params.Shape) (h1 : sh.rows.val = rowsOf i)
    (h2 : sh.columns.val = colsOf i) (h3 : sh.modulus.val = modOf i) (h4 : sh.bits.val = bits (modOf i)) :
    sample.uniform s sh ⦃ v _ => ∀ c : Usize, c.val = colsOf i →
      ring.Matrix.new v.deref c ⦃ m => IsMatrix m (rowsOf i) (colsOf i) (flat (uniform f 0 (modOf i)) (colsOf i)) ⦄ ⦄ := by
  obtain ⟨a, b, c, d, e, -, -, k, -⟩ := sizes _ hi
  refine WP.spec_mono (uniform_spec V s f h sh (by rwa [h1, h2]) (by rwa [h3, h4])) fun ⟨v, _⟩ ⟨lv, bv, ev⟩ n hn => ?_
  rw [h1, h2, ← hn] at lv
  rw [h3] at bv ev
  rw [← hn] at b c ⊢
  exact matrix_flat _ _ _ _ b c a (by simpa using lv) e (by simpa using bv) (by simpa using ev)
omit D in
theorem binding_spec (head : Slice U8) : keys.binding_matrix head ⦃ m =>
    IsMatrix m 8 36 (flat (uniform (g (xofIn cat1 2 (bytes head.val))) 0 cat1.q) 36) ⦄ := by
  unfold keys.binding_matrix
  simp only [hash.xof, hash.BINDING_MATRIX]
  step with V.xof _ _ as ⟨s, h⟩
  step with shapes_spec as ⟨sh, h1, h2, h3, h4⟩
  step with drawn_spec V s _ h (i := 6) (by simp) sh h1 h2 h3 h4 as ⟨v, _, hv⟩
  step with shapes_spec as ⟨sh', _, h2'⟩
  exact hv _ h2'
omit V X D in
/-- The stream of A_(i + 1). -/
def sharedStream (g : Oracle) (i : ℕ) : cat1.Stream := g (xofIn cat1 0 [Fin.ofNat 256 (i + 1)])
omit V X D in
def IsShared (g : Oracle) (i : ℕ) (m : ring.Matrix) : Prop :=
  IsMatrix m (rowsOf i) (colsOf i) (flat (uniform (sharedStream g i) 0 (modOf i)) (colsOf i))
theorem shared_spec (hD : Cached X D) (i : Usize) (hi : i.val < 6) : cache.shared i ⦃ m => IsShared g i.val m ⦄ := by
  have : keys.expand_shared ⦃ v => v.val.length = 6 ∧ ∀ j < 6, IsShared g j v.val[j]! ⦄ := by
    unfold keys.expand_shared keys.expand_shared_loop
    refine index_loop _ (fun i (v : alloc.vec.Vec ring.Matrix) => v.val.length = i ∧ ∀ j < i, IsShared g j v.val[j]!) _ _ _ _ (by simp)
      ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' v hi en ⟨lv, h⟩
      have hi : i.val < 6 := hi
      unfold keys.expand_shared_loop.body keys.shared_entries
      simp only [en, bind_tc_ok, hash.xof, hash.SHARED_MATRIX, bind_assoc]
      step with UScalar.cast_inBounds_spec as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨d, hd⟩
      step with V.xof _ _ as ⟨s, hs⟩
      have : bytes d.val = [Fin.ofNat 256 (i.val + 1)] := by
        rw [hd]; simp only [Array.val_to_slice, Array.make]
        exact congrArg (fun x => [x]) (Fin.ext (by simp; omega))
      rw [this] at hs
      step with shapes_spec as ⟨sh, h1, h2, h3, h4⟩
      step with drawn_spec V s _ hs (i := i.val) (by omega) sh h1 h2 h3 h4 as ⟨e, he⟩
      obtain ⟨e, _⟩ := e
      refine WP.spec_bind (Pₘ := (· = e)) ((WP.spec_ok _).2 rfl) ?_
      rintro _ rfl
      step with shapes_spec as ⟨sh', _, h2'⟩
      step with he _ h2' as ⟨m, hm⟩
      step as ⟨v', hv⟩
      exact ⟨_, rfl, by simp [hv, lv], hv ▸ forall_push lv h hm⟩
    · rintro it it' v en h
      unfold keys.expand_shared_loop.body
      simp only [en, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
  rw [cache.shared, hD]
  step with this as ⟨v, lv, h⟩
  step as ⟨m, hm⟩
  rw [hm, ← getElem!_pos]; exact h _ hi
omit V X D in
theorem phase_flat {r n n' : ℕ} {t a : ℕ → ℤ} {m m' : ring.Matrix} (h : IsMatrix m (r * n) 1 (flat t 1))
    (h' : IsMatrix m' (r * n) n' (flat a n')) (hn : n' ≤ 36) (c : Poly) (x z : Slice Poly) (hx : x.val = [c]) (hz : z.val.length = n') :
    m.sum_of_products x m' z ⦃ φ => φ.val.length = r * n ∧ Within 0 (qq - 1) φ.val ∧ blocks r n φ.val = fun b i => coef (· % qq)
      (Layer.phase ⟨.of r n t, fun b i => Vec.of n' a (256 * n' * (n * b + i))⟩ (poly c) (vec n' z.val) b i) ⦄ := by
  refine WP.spec_mono (sum_of_products_spec h h' (by omega) x z (by simp [hx]) hz) fun φ ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
  funext b i
  have : n * b.val + i.val < r * n := by have := b.isLt; have := i.isLt; nlinarith
  rw [blocks, h3 _ this, Finset.sum_range_one, hx, mul_comm (flat t 1 _ _), Finset.sum_range]
  simp only [Layer.phase, Mat.app]
  congr 3
  · ext u; simp only [flat, Digest.Poly.of_apply, Blocks.of_apply]; congr 1; ring
  · funext l; congr 1; ext u; simp only [flat, Digest.Poly.of_apply, Vec.of_apply]; congr 1; ring
omit V D in
/-- The matrices that a key holds. -/
def Stored (k : keys.PublicKey) (pk : Bytes) (f : cat1.Stream) : Prop := k.t.val.length = 7 ∧
  (∀ i < 7, IsMatrix k.t.val[i]! (rowsOf i) 1 (flat (readT cat1 pk i) 1)) ∧ IsMatrix k.binding 8 36 (flat (uniform f 0 cat1.q) 36)
theorem Stored.layer (hD : Cached X D) {k pk f} (h : Stored k pk f) (i : Usize) (hi : i.val < 6) {r n : ℕ} (e : rowsOf i.val = r * n) :
    IsLayer k i ⟨.of r n (readT cat1 pk i.val), .draw r n (colsOf i.val) (modOf i.val) (sharedStream g i.val)⟩ := by
  intro c z hz
  unfold keys.PublicKey.phase
  rw [if_pos (by scalar_tac)]
  have := h.1
  step as ⟨m, hm⟩
  step as ⟨x, hx⟩
  step with shared_spec V hD as ⟨m', hm'⟩
  have := h.2.1 i.val (by omega)
  rw [getElem!_pos _ _ (by omega), ← hm, e] at this
  rw [IsShared, e] at hm'
  exact phase_flat this hm' (sizes _ (by omega)).2.2.1 c x z (by simp [hx, Array.make]) hz
theorem Stored.isKey (hD : Cached X D) {k pk f} (h : Stored k pk f) (ok : KeyOk cat1 pk) (hb : bytes k.bytes.val = pk)
    (hh : V.Keyed k.hash pk) : IsKey V k (.read cat1 (sharedOf g) pk) (.read cat1 f pk) pk := by
  have u (f : cat1.Stream) {M} (hM : 0 < M) (i) : 0 ≤ uniform f 0 M i ∧ uniform f 0 M i < M := ⟨uniform_nonneg .., uniform_lt _ _ hM _⟩
  refine ⟨hb, hh, h.layer V hD 0#usize (by simp) rfl, h.layer V hD 1#usize (by simp) rfl, h.layer V hD 2#usize (by simp) rfl,
    h.layer V hD 3#usize (by simp) rfl, h.layer V hD 4#usize (by simp) rfl, h.layer V hD 5#usize (by simp) rfl, fun c z hz => ?_,
    ⟨(ok.head _).t1, fun _ _ _ _ => u _ (M := 2 ^ 15) (by norm_num) _⟩, ⟨(ok.head _).t2, fun _ _ _ _ => u _ (M := 2 ^ 20) (by norm_num) _⟩⟩
  unfold keys.PublicKey.phase
  rw [if_neg (by scalar_tac)]
  have := h.1
  step as ⟨m, hm⟩
  step as ⟨x, hx⟩
  have := h.2.1 6 (by omega)
  rw [getElem!_pos _ _ (by omega)] at this
  exact phase_flat (r := 1) (n := 8) (hm ▸ this) h.2.2 le_rfl c x z (by simp [hx, Array.make]) hz
end VrfRefine.LatticeVrf
