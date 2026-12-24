import VrfRefine.LatticeVrf.Proof.RingSpectra
/-! # Inner products of transformed vectors -/
noncomputable section
namespace VrfRefine.LatticeVrf.Ntt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust lattice_vrf Vrf.Lattice ring.field ring.ntt
open Finset

theorem slice_get {T : Type} [Inhabited T] (l : List T) (a b i : ℕ) (h : a + i < b) : (l.slice a b)[i]! = l[a + i]! := by
  simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
abbrev Sums := Array I128 4#usize
/-- The size of a product of two values. -/
abbrev unit : ℤ := 324 * (281474305622017 : ℤ) ^ 2

theorem accumulate_spec (s : Sums) (a z : Spectra) (g : Usize) (hg : g.val < 64) {n F G} (ha : IsSpectra a n F) (hz : IsSpectra z n G)
    {m : ℕ} {u : ℕ → Zq} (hs : ∀ k < 4, Rep (m * unit) s.val[k]! (u k)) (hm : m + n ≤ 40) :
    accumulate s a z g ⦃ r => ∀ k < 4, Rep ((m + n : ℕ) * unit) r.val[k]! (u k + ∑ l ∈ range n, F l (g.val * 4 + k) * G l (g.val * 4 + k)) ⦄ := by
  have r0 := ha.1.rank
  have := ha.1.length
  have := hz.1.length
  have b : g.val * n + n ≤ n * 64 := by nlinarith
  have : g.val * a.rank.val ≤ 64 * 40 := Nat.mul_le_mul (by omega) (by omega)
  have : (g.val + 1) * a.rank.val ≤ 64 * 40 := Nat.mul_le_mul (by omega) (by omega)
  unfold accumulate accumulate_loop0
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e1, r0, add_one_mul] at e2
  rw [r0] at ei
  step as ⟨A, eA, lA⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  rw [e4, r0, add_one_mul] at e5
  rw [r0] at e3
  step as ⟨Z, eZ, lZ⟩
  have lA : A.val.length = n := by scalar_tac
  have lZ : Z.val.length = n := by scalar_tac
  refine index_loop _ (fun j r => ∀ k < 4, Rep ((m + j : ℕ) * unit) r.val[k]! (u k + ∑ l ∈ range j, F l (g.val * 4 + k) * G l (g.val * 4 + k)))
    _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
  · intro l it it' r hl e h
    simp only [accumulate_loop0.body, e, bind_tc_ok]
    have : accumulate_loop0_loop0 ⟨0#usize, LANES⟩ r A Z l ⦃ r' => ∀ k < 4, Rep ((m + (l.val + 1) : ℕ) * unit) r'.val[k]!
        (u k + ∑ l ∈ range (l.val + 1), F l (g.val * 4 + k) * G l (g.val * 4 + k)) ⦄ := by
      unfold accumulate_loop0_loop0 LANES
      refine spec_mono (fill_loop _ (fun k (t : I128) => Rep ((m + (l.val + 1) : ℕ) * unit) t
        (u k + ∑ l ∈ range (l.val + 1), F l (g.val * 4 + k) * G l (g.val * 4 + k))) _ _ _ (by simp) (by simp) ?_ ?_)
        fun r h x hx => h.1 x (by simp) hx
      · intro k it it' y _ hk e _ hy
        have hk : k.val < 4 := hk
        simp only [accumulate_loop0_loop0.body, e, bind_tc_ok]
        step with aread as ⟨c, ec⟩
        step with sread as ⟨t, et⟩
        step with aread as ⟨f, ef⟩
        step with sread as ⟨t1, et1⟩
        step with aread as ⟨f1, ef1⟩
        rw [hy _ (.inr le_rfl)] at ec
        rw [eA, slice_get _ _ _ _ (by omega), ei] at et
        rw [eZ, slice_get _ _ _ _ (by omega), e3] at et1
        have hf := ha.2 l.val (by omega) g.val hg k.val hk
        have hf1 := hz.2 l.val (by omega) g.val hg k.val hk
        rw [← et, ← ef] at hf
        rw [← et1, ← ef1] at hf1
        apply spec_bind (add_product_spec c f f1 (ec ▸ h k.val hk) hf hf1 (by unfold unit; omega)); intro c' hc
        step as ⟨r, er⟩
        refine ⟨c', ?_, by rw [er]⟩
        rw [sum_range_succ, ← add_assoc (u _)]
        refine hc.mono ?_
        unfold unit; omega
      · intro it it' y e
        simp [accumulate_loop0_loop0.body, e]
    apply spec_bind this; intro r' hr
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' r e h
    simp only [accumulate_loop0.body, e, bind_tc_ok]
    rw [r0] at h
    exact ⟨_, rfl, h⟩

theorem store_spec (v : Values) (g : Usize) (hg : g.val < 64) (s : Sums) {m : ℕ} (hm : m ≤ 40) {w : ℕ → Zq}
    (hs : ∀ k < 4, Rep (m * unit) s.val[k]! (w (g.val * 4 + k))) (hv : ∀ x < g.val * 4, Rep (4 * (281474305622017 : ℤ)) v.val[x]! (w x)) :
    store v g s ⦃ r => ∀ x < (g.val + 1) * 4, Rep (4 * (281474305622017 : ℤ)) r.val[x]! (w x) ⦄ := by
  unfold store store_loop LANES
  refine index_loop _ (fun j r => ∀ x < g.val * 4 + j, Rep (4 * (281474305622017 : ℤ)) r.val[x]! (w x)) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · intro k it it' r hk e h
    have hk : k.val < 4 := hk
    simp only [store_loop.body, e, bind_tc_ok, LANES]
    step with aread as ⟨c, ec⟩
    apply spec_bind (finish_spec c ((ec ▸ hs k.val hk).mono (by unfold unit; omega))); intro f hf
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, fun x hx => ?_⟩
    rw [er, aset _ _ _ _ (by scalar_tac)]
    split_ifs with c
    · rwa [c, e1, ei]
    · exact h x (by omega)
  · intro it it' r e h
    simp only [store_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun x hx => h x (by simp; omega)⟩

theorem zero_sums (k : ℕ) (hk : k < 4) : Rep ((0 : ℕ) * unit) (Array.repeat 4#usize Accumulator.ZERO).val[k]! 0 := by
  rw [arepeat _ _ hk]; unfold Accumulator.ZERO; simp [Rep]
theorem ev_dot (n : ℕ) (A v : ℕ → R) (x : ℕ) :
    ∑ l ∈ range n, κ * ev (A l) x * ev (v l) x = κ * ev (∑ l ∈ range n, A l * v l) x := by
  simp only [ev_sum, ev_mul, mul_sum, mul_assoc]

theorem inner_product_spec (a z : Spectra) {n} {A v : ℕ → R} (ha : IsSpectra a n fun l x => κ * ev (A l) x)
    (hz : IsSpectra z n fun l => ev (v l)) :
    inner_product a z ⦃ r => In 0 (qq - 1) r ∧ poly r = coef (· % qq) (∑ l ∈ range n, A l * v l) ⦄ := by
  have := ha.1.small
  unfold inner_product
  step with groups_spec as ⟨m, em⟩
  refine spec_bind (Pₘ := fun r => Reps (4 * (281474305622017 : ℤ)) r fun x => κ * ev (∑ l ∈ range n, A l * v l) x) ?_ fun r h => poly_spec r _ h
  unfold inner_product_loop
  refine index_loop _ (fun g r => ∀ x < g * 4, Rep (4 * (281474305622017 : ℤ)) r.val[x]! (κ * ev (∑ l ∈ range n, A l * v l) x)) _ _ _ _ (by simp)
    (fun x hx => absurd hx (by simp)) ?_ ?_
  · intro g it it' r hg e h
    simp only [inner_product_loop.body, e, bind_tc_ok]
    apply spec_bind (accumulate_spec _ a z g (by omega) ha hz zero_sums (by omega)); intro s hs
    simp only [zero_add, ev_dot] at hs
    apply spec_bind (store_spec r g (by omega) s this (w := fun x => κ * ev _ x) hs h); intro r' hr
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' r e h
    simp only [inner_product_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun x hx => h x (by omega)⟩

theorem sum_of_inner_products_spec (a z b y : Spectra) {n n'} {A v B w : ℕ → R} (ha : IsSpectra a n fun l x => κ * ev (A l) x)
    (hz : IsSpectra z n fun l => ev (v l)) (hb : IsSpectra b n' fun l x => κ * ev (B l) x) (hy : IsSpectra y n' fun l => ev (w l))
    (hn : n + n' ≤ 40) : sum_of_inner_products a z b y ⦃ r => In 0 (qq - 1) r ∧
      poly r = coef (· % qq) (∑ l ∈ range n, A l * v l + ∑ l ∈ range n', B l * w l) ⦄ := by
  unfold sum_of_inner_products
  step with groups_spec as ⟨m, em⟩
  refine spec_bind (Pₘ := fun r => Reps (4 * (281474305622017 : ℤ)) r fun x => κ * ev (∑ l ∈ range n, A l * v l + ∑ l ∈ range n', B l * w l) x) ?_
    fun r h => poly_spec r _ h
  unfold sum_of_inner_products_loop
  refine index_loop _ (fun g r => ∀ x < g * 4, Rep (4 * (281474305622017 : ℤ)) r.val[x]!
    (κ * ev (∑ l ∈ range n, A l * v l + ∑ l ∈ range n', B l * w l) x)) _ _ _ _ (by simp) (fun x hx => absurd hx (by simp)) ?_ ?_
  · intro g it it' r hg e h
    simp only [sum_of_inner_products_loop.body, e, bind_tc_ok]
    apply spec_bind (accumulate_spec _ a z g (by omega) ha hz zero_sums (by omega)); intro s hs
    apply spec_bind (accumulate_spec _ b y g (by omega) hb hy hs (by omega)); intro s' hs'
    simp only [zero_add, ev_dot, ← mul_add, ← ev_add] at hs'
    apply spec_bind (store_spec r g (by omega) s' hn (w := fun x => κ * ev _ x) hs' h); intro r' hr
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' r e h
    simp only [sum_of_inner_products_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun x hx => h x (by omega)⟩
end VrfRefine.LatticeVrf.Ntt
