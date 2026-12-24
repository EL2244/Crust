import VrfRefine.LatticeVrf.Proof.RingProducts
/-! # Products in the ring, modulo q -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice Ntt
open Common (Bytes)
/-- m holds the transformed entries A i l, for i < rows and l < cols. Only the files on the ring unfold it. -/
def IsMatrix (m : ring.Matrix) (rows cols : ℕ) (A : ℕ → ℕ → R) : Prop :=
  m.rows.val.length = rows ∧ cols ≤ 40 ∧ ∀ i < rows, IsSpectra m.rows.val[i]! cols fun l x => κ * ev (A i l) x
theorem IsMatrix.congr {m rows cols A A'} (h : IsMatrix m rows cols A) (e : ∀ i < rows, ∀ l < cols, A i l = A' i l) :
    IsMatrix m rows cols A' :=
  ⟨h.1, h.2.1, fun i hi => ⟨(h.2.2 i hi).1, fun l hl => by simpa only [← e i hi l hl] using (h.2.2 i hi).2 l hl⟩⟩
theorem Ntt.concat_get {T : Type} [Inhabited T] (l : List T) (a : T) (j : ℕ) : (l ++ [a])[j]! = if j = l.length then a else l[j]! := by
  rcases lt_trichotomy j l.length with c | rfl | c
  · rw [if_neg c.ne]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
  · simp
  · rw [if_neg c.ne', getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by omega)]
theorem matrix_new_spec (e : Slice Res) (cols : Usize) (rows : ℕ) (h0 : 0 < cols.val) (hc : cols.val ≤ 36) (hr : rows ≤ 72)
    (hl : e.val.length = rows * cols.val) (_hb : Within (-qq) qq e.val) :
    ring.Matrix.new e cols ⦃ m => IsMatrix m rows cols.val fun i l => poly e.val[i * cols.val + l]! ⦄ := by
  unfold ring.Matrix.new
  step as ⟨n, en⟩
  have en : n.val = rows := by rw [en, Slice.len_val, Slice.length, hl, Nat.mul_div_cancel _ h0]
  refine spec_bind (Pₘ := fun r => r.val.length = rows ∧
    ∀ i < rows, IsSpectra r.val[i]! cols fun l x => κ * ev (poly e.val[i * cols.val + l]!) x) ?_
    fun r h => (spec_ok _).2 ⟨h.1, by omega, h.2⟩
  unfold ring.Matrix.new_loop
  refine index_loop _ (fun j r => r.val.length = j ∧
    ∀ i < j, IsSpectra r.val[i]! cols fun l x => κ * ev (poly e.val[i * cols.val + l]!) x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi eq ⟨h1, h2⟩
    simp only [ring.Matrix.new_loop.body, eq, bind_tc_ok]
    have a : (i.val + 1) * cols.val ≤ rows * cols.val := Nat.mul_le_mul_right _ (by omega)
    have b : rows * cols.val ≤ 72 * 36 := Nat.mul_le_mul hr hc
    have c : (i.val + 1) * cols.val = i.val * cols.val + cols.val := add_one_mul _ _
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [← e2] at a c
    step as ⟨i3, e3⟩
    step as ⟨s, es, ls⟩
    have ls : s.val.length = cols.val := by scalar_tac
    apply spec_bind (of_row_spec s (by omega)); intro t ht
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, h1], fun j hj => ?_⟩
    rw [er, concat_get]
    split_ifs with d
    · rw [ls] at ht
      refine ⟨ht.1, fun l hl => ?_⟩
      have := ht.2 l hl
      simp only [es] at this
      rwa [slice_get _ _ _ _ (by omega), e1, ← h1, ← d] at this
    · exact h2 j (by omega)
  · rintro it it' r eq h
    simp only [ring.Matrix.new_loop.body, eq, bind_tc_ok]
    rw [en] at h
    exact ⟨_, rfl, h⟩
theorem product_matrix_spec {m rows cols A} (h : IsMatrix m rows cols A) (v : Slice Poly) (hv : v.val.length = cols) :
    m.product v ⦃ r => r.val.length = rows ∧ Within 0 (qq - 1) r.val ∧
      ∀ i < rows, poly r.val[i]! = coef (· % qq) (∑ l ∈ Finset.range cols, A i l * poly v.val[l]!) ⦄ := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold ring.Matrix.product ring.Matrix.product_loop
  apply spec_bind (of_vector_spec v (by omega)); intro z hz
  rw [hv] at hz
  refine index_loop _ (fun j r => r.val.length = j ∧ ∀ i < j, In 0 (qq - 1) r.val[i]! ∧
    poly r.val[i]! = coef (· % qq) (∑ l ∈ Finset.range cols, A i l * poly v.val[l]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi eq ⟨a, b⟩
    have hi : i.val < m.rows.val.length := by simpa using hi
    simp only [ring.Matrix.product_loop.body, eq, bind_tc_ok]
    step with vread as ⟨s, es⟩
    apply spec_bind (inner_product_spec s z (es ▸ h2 i.val (by omega)) hz); intro t ht
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, a], fun j hj => ?_⟩
    rw [er, concat_get]
    split_ifs with d
    · rwa [d, a]
    · exact b j (by omega)
  · rintro it it' r eq ⟨a, b⟩
    simp only [ring.Matrix.product_loop.body, eq, bind_tc_ok]
    rw [vec_len_val, h0] at a b
    exact ⟨_, rfl, a, fun i hi => (b i (a ▸ hi)).1, fun i hi => (b i hi).2⟩
theorem sum_of_products_spec {m m' rows cols cols' A A'} (h : IsMatrix m rows cols A) (h' : IsMatrix m' rows cols' A')
    (hc : cols + cols' ≤ 40) (v w : Slice Poly) (hv : v.val.length = cols) (hw : w.val.length = cols') :
    m.sum_of_products v m' w ⦃ r => r.val.length = rows ∧ Within 0 (qq - 1) r.val ∧ ∀ i < rows, poly r.val[i]! =
      coef (· % qq) (∑ l ∈ Finset.range cols, A i l * poly v.val[l]! + ∑ l ∈ Finset.range cols', A' i l * poly w.val[l]!) ⦄ := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨g0, g1, g2⟩ := h'
  unfold ring.Matrix.sum_of_products ring.Matrix.sum_of_products_loop
  apply spec_bind (of_vector_spec v (by omega)); intro z hz
  apply spec_bind (of_vector_spec w (by omega)); intro y hy
  rw [hv] at hz
  rw [hw] at hy
  refine index_loop _ (fun j r => r.val.length = j ∧ ∀ i < j, In 0 (qq - 1) r.val[i]! ∧ poly r.val[i]! =
    coef (· % qq) (∑ l ∈ Finset.range cols, A i l * poly v.val[l]! + ∑ l ∈ Finset.range cols', A' i l * poly w.val[l]!))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi eq ⟨a, b⟩
    have hi : i.val < m.rows.val.length := by simpa using hi
    simp only [ring.Matrix.sum_of_products_loop.body, eq, bind_tc_ok]
    step with vread as ⟨s, es⟩
    step with vread as ⟨s', es'⟩
    apply spec_bind (sum_of_inner_products_spec s z s' y (es ▸ h2 i.val (by omega)) hz (es' ▸ g2 i.val (by omega)) hy hc); intro t ht
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, a], fun j hj => ?_⟩
    rw [er, concat_get]
    split_ifs with d
    · rwa [d, a]
    · exact b j (by omega)
  · rintro it it' r eq ⟨a, b⟩
    simp only [ring.Matrix.sum_of_products_loop.body, eq, bind_tc_ok]
    rw [vec_len_val, h0] at a b
    exact ⟨_, rfl, a, fun i hi => (b i (a ▸ hi)).1, fun i hi => (b i hi).2⟩
theorem Ntt.x_mul (f : R) (u : Fin 256) : (Vrf.Lattice.X * f) u = if u.val = 0 then -f 255 else f (u - 1) := by
  rw [Digest.Poly.mul_apply, Finset.sum_eq_single (u - 1)]
  · have : u - (u - 1) = 1 := by simp
    rw [this, Digest.Poly.sign]
    by_cases c : u.val = 0
    · obtain rfl : u = 0 := Fin.ext c
      simp [Vrf.Lattice.X, show (0 - 1 : Fin 256) = 255 by decide]
    · rw [if_neg c, if_pos (by omega)]; simp [Vrf.Lattice.X]
  · intro v _ hv
    rw [Vrf.Lattice.X, Digest.Poly.of_apply, if_neg (by omega), zero_mul, mul_zero]
  · simp
theorem multiply_by_x_spec (f : Poly) {B : ℤ} (hB : B < 2 ^ 31) (h : In (-B) B f) :
    ring.multiply_by_x f ⦃ r => poly r = Vrf.Lattice.X * poly f ∧ In (-B) B r ⦄ := by
  unfold ring.multiply_by_x ring.multiply_by_x_loop ring.DEGREE
  step as ⟨i, ei⟩
  step with aread as ⟨t, et⟩
  have ht := h 255 (by decide)
  rw [show i.val = 255 by scalar_tac] at et
  rw [← et] at ht
  step as ⟨n, en⟩
  step as ⟨a, ea⟩
  refine spec_mono (fill_loop _ (fun x (y : I32) => y = f.val[x - 1]!) _ _ _ (by simp) (by simp) ?_ ?_) fun r ⟨h1, h2⟩ => ?_
  · intro j it it' y hj hj' e _ _
    simp only [ring.multiply_by_x_loop.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    step with aread as ⟨x, ex⟩
    step as ⟨r, er⟩
    rw [er, ex, ek]
  · intro it it' y e
    simp [ring.multiply_by_x_loop.body, e]
  · have r0 : r.val[0]!.val = -t.val := by rw [h2 0 (by simp), ea, aset _ _ _ _ (by simp), if_pos (by simp), en]
    refine ⟨?_, fun x hx => ?_⟩
    · ext u
      rw [x_mul]
      split_ifs with c
      · simp only [poly, Digest.Poly.of_apply, c, r0, et]; rfl
      · simp only [poly, Digest.Poly.of_apply]
        rw [h1 u (by simp; omega) u.isLt, show (u - 1).val = u.val - 1 by omega]
    · by_cases c : x = 0
      · rw [c, r0]; omega
      · rw [h1 x (by simp; omega) hx]; exact h _ (by omega)
end VrfRefine.LatticeVrf
