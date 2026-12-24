import VrfRefine.LatticeVrf.Proof.Ring
import VrfRefine.LatticeVrf.Proof.Runs
import Vrf.Lattice.Proof.Bytes.Coef
/-! # States: products, sums and shifts of slices -/
noncomputable section
namespace VrfRefine.LatticeVrf.Runs
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP ControlFlow Finset
theorem sum_rows (w n : ℕ) (f : ℕ → ℤ) : ∑ i : Fin n, ∑ k ∈ range w, f (w * i + k) = ∑ j ∈ range (w * n), f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc, Nat.mul_succ, sum_range_add, ← ih]; rfl
theorem sum_coefs (n : ℕ) (f : ℕ → ℤ) : ∑ i : Fin n, ∑ k : Fin 256, f (256 * i + k) = ∑ j ∈ range (256 * n), f j := by
  rw [← sum_rows]; exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun k => f (256 * i + k)) 256
/-- The sum of the first k products of coefficients. -/
def dots (a b : List Poly) (k : ℕ) : ℤ := ∑ j ∈ range k, co a j * co b j
theorem inner_vec (n) (a b : List Poly) : (vec n a).inner (vec n b) = dots a b (256 * n) := by
  simp only [Vec.inner, vec_co]; exact sum_coefs n fun j => co a j * co b j
theorem inner_blocks (r n) (a b : List Poly) : ∑ d, (blocks r n a d).inner (blocks r n b d) = dots a b (256 * (n * r)) := by
  simp only [Vec.inner, blocks_co]
  rw [dots, ← mul_assoc, ← sum_rows]
  exact sum_congr rfl fun d _ => sum_coefs n fun j => co a (256 * n * d + j) * co b (256 * n * d + j)
theorem dots_spec (a b : Slice Poly) (n : ℕ) (la : a.val.length = n) (lb : b.val.length = n) (hn : n ≤ 45) {A : ℤ} (hA : 0 ≤ A ∧ A ≤ 5595)
    (ha : Within (-A) A a.val) (hb : Within (-1) 1 b.val) :
    prove.state.inner_product a b ⦃ r => r.val = dots a.val b.val (256 * n) ∧ |r.val| ≤ 256 * n * A ⦄ := by
  have G := degree_val
  unfold prove.state.inner_product prove.state.inner_product_loop0
  refine spec_bind (index_loop _ (fun i (x : I32) => x.val = dots a.val b.val (256 * i) ∧ |x.val| ≤ (256 * i : ℕ) * A)
    (fun x : I32 => x.val = dots a.val b.val (256 * n) ∧ |x.val| ≤ (256 * n : ℕ) * A) _ _ _ (by simp) (by simp [dots]) ?_ ?_) fun x hx => ?_
  · intro i it it' x hi en hx
    have hi : i.val < n := by simpa [la] using hi
    simp only [prove.state.inner_product_loop0.body, en, bind_tc_ok]
    unfold prove.state.inner_product_loop0_loop0
    refine spec_bind (index_loop _ (fun k (x : I32) => x.val = dots a.val b.val (256 * i + k) ∧ |x.val| ≤ (256 * i + k : ℕ) * A)
      (fun x : I32 => x.val = dots a.val b.val (256 * (i + 1)) ∧ |x.val| ≤ (256 * (i + 1) : ℕ) * A) _ _ _ (by simp) hx ?_ ?_) fun y hy => ?_
    · intro k it it' x hk en ⟨h1, h2⟩
      simp only [prove.state.inner_product_loop0_loop0.body, en, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨u, hu⟩
      step as ⟨q, hq⟩
      step as ⟨v, hv⟩
      have eu := co_get (k := 256 * i + k) (by omega) hp hu
      have ev := co_get (k := 256 * i + k) (by omega) hq hv
      have bu := eu ▸ within_co ha (k := 256 * i + k) (by omega)
      have bv := ev ▸ within_co hb (k := 256 * i + k) (by omega)
      have bp : -A ≤ u.val * v.val ∧ u.val * v.val ≤ A := by constructor <;> nlinarith
      have : ((256 * i.val + k.val : ℕ) : ℤ) * A ≤ 11520 * 5595 := mul_le_mul (by omega) hA.2 hA.1 (by norm_num)
      rw [abs_le] at h2
      step as ⟨m, hm⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by rw [hy, h1, hm, eu, ev]; exact (sum_range_succ ..).symm, ?_⟩
      rw [← add_assoc, Nat.cast_succ, add_mul, abs_le]; omega
    · intro it it' x en hx
      simp only [prove.state.inner_product_loop0_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [G] at hx⟩
    · rw [spec_ok]; exact ⟨_, rfl, hy⟩
  · intro it it' x en hx
    simp only [prove.state.inner_product_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rwa [show a.len.val = n by simpa using la] at hx⟩
  · have : (IScalar.cast .I64 x).val = x.val := by scalar_tac
    rw [spec_ok, this]; exact_mod_cast hx
theorem small_step {x y ε A : ℤ} (hx : -A ≤ x ∧ x ≤ A) (hy : -1 ≤ y ∧ y ≤ 1) (hε : |ε| ≤ 1) :
    (-1 ≤ ε * y ∧ ε * y ≤ 1) ∧ -(A + 1) ≤ x + ε * y ∧ x + ε * y ≤ A + 1 := by
  rw [abs_le] at hε
  have : -1 ≤ ε * y ∧ ε * y ≤ 1 := by constructor <;> nlinarith
  omega
theorem add_slices_spec (a b : Slice Poly) (ε : I32) (hε : |ε.val| ≤ 1) (n : ℕ) (la : a.val.length = n) (lb : b.val.length = n) {A : ℤ}
    (hA : A < 2 ^ 30) (ha : Within (-A) A a.val) (hb : Within (-1) 1 b.val) : prove.state.add_multiple a ε b ⦃ r => r.val.length = n ∧
      Within (-(A + 1)) (A + 1) r.val ∧ ∀ j < 256 * n, co r.val j = co a.val j + ε.val * co b.val j ⦄ := by
  have G := degree_val
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Slice Poly → Prop, I = fun k x => x.val.length = n ∧
    ∀ j, co x.val j = co a.val j + if j < k then ε.val * co b.val j else 0 := ⟨_, rfl⟩
  unfold prove.state.add_multiple prove.state.add_multiple_loop0
  refine index_loop _ (fun i x => I (256 * i) x) _ _ _ _ (by simp) (by simp [hI, la]) ?_ ?_
  · intro i it it' x hi en hx
    have hi : i.val < n := by simpa [la] using hi
    simp only [prove.state.add_multiple_loop0.body, en, bind_tc_ok]
    unfold prove.state.add_multiple_loop0_loop0
    refine spec_bind (index_loop _ (fun k x => I (256 * i + k) x) (I (256 * (i + 1))) _ _ _ (by simp) hx ?_ ?_) fun y hy => ?_
    · subst hI
      intro k it it' x hk en ⟨h1, h2⟩
      simp only [prove.state.add_multiple_loop0_loop0.body, en, bind_tc_ok]
      step as ⟨q, hq⟩
      step as ⟨v, hv⟩
      have ev := co_get (k := 256 * i + k) (by omega) hq hv
      have := small_step (within_co ha (k := 256 * i + k) (by omega)) (within_co hb (k := 256 * i + k) (by omega)) hε
      rw [← ev] at this
      step as ⟨m, hm⟩
      step as ⟨p, hp⟩
      step as ⟨u, hu⟩
      have eu := (co_get (k := 256 * i + k) (by omega) hp hu).trans (h2 _)
      rw [if_neg (by omega), add_zero] at eu
      step as ⟨y, hy⟩
      step as ⟨a', back, ha', hb'⟩
      step as ⟨a'', ha''⟩
      have := put_of (k := 256 * i + k) (by omega) (by omega) ha' ha''
      refine ⟨_, rfl, ?_⟩
      rw [hb', Slice.set_val_eq]
      refine ⟨this.1.trans h1, fun j => ?_⟩
      rw [this.2]
      split_ifs with c c' c'
      · rw [hy, eu, hm, ev, c]
      · omega
      · rw [h2, if_pos (by omega)]
      · rw [h2, if_neg (by omega)]
    · intro it it' x en hx
      simp only [prove.state.add_multiple_loop0_loop0.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by rwa [G] at hx⟩
    · rw [spec_ok]; exact ⟨_, rfl, hy⟩
  · subst hI
    intro it it' x en ⟨h1, h2⟩
    simp only [prove.state.add_multiple_loop0.body, en, bind_tc_ok, spec_ok]
    rw [show a.len.val = n by simpa using la] at h2
    have h3 : ∀ j < 256 * n, co x.val j = co a.val j + ε.val * co b.val j := fun j hj => by rw [h2, if_pos hj]
    exact ⟨_, rfl, h1, within_iff.2 fun j hj => h3 j (h1 ▸ hj) ▸
      (small_step (within_co ha (by omega)) (within_co hb (by omega)) hε).2, h3⟩
theorem vec_add {n} {r a b : List Poly} {ε : ℤ} (h : ∀ j < 256 * n, co r j = co a j + ε * co b j) : vec n r = vec n a + ε • vec n b := by
  funext i; ext u
  have := i.isLt; have := u.isLt
  simp only [Pi.add_apply, Pi.smul_apply, Digest.Poly.add_apply, smul_apply', vec_co]; exact h _ (by omega)
theorem blocks_add {m n} {r a b : List Poly} {ε : ℤ} (h : ∀ j < 256 * (n * m), co r j = co a j + ε * co b j) :
    blocks m n r = blocks m n a + ε • blocks m n b := by
  funext d i; ext u
  have := u.isLt; have := i.isLt; have := Nat.mul_le_mul_left (256 * n) d.isLt
  simp only [Pi.add_apply, Pi.smul_apply, Digest.Poly.add_apply, smul_apply', blocks_co]
  exact h _ (by simp only [Nat.mul_succ, mul_assoc] at this ⊢; omega)
theorem shift_slice_spec (a : Slice Poly) (ha : Within (-1) 1 a.val) : prove.state.multiply_by_x a ⦃ r => r.val.length = a.val.length ∧
    Within (-1) 1 r.val ∧ ∀ i < a.val.length, poly r.val[i]! = Vrf.Lattice.X * poly a.val[i]! ⦄ := by
  unfold prove.state.multiply_by_x prove.state.multiply_by_x_loop
  refine index_loop _ (fun k (x : Slice Poly) => x.val.length = a.val.length ∧ Within (-1) 1 x.val ∧
    ∀ i < a.val.length, poly x.val[i]! = if i < k then Vrf.Lattice.X * poly a.val[i]! else poly a.val[i]!) _ _ _ _ (by simp)
    ⟨rfl, ha, by simp⟩ ?_ ?_
  · intro k it it' x hk en ⟨h1, h2, h3⟩
    have hk : k.val < a.val.length := by simpa using hk
    simp only [prove.state.multiply_by_x_loop.body, en, bind_tc_ok]
    step as ⟨p, back, hp, hb⟩
    rw [← getElem!_pos] at hp
    step with multiply_by_x_spec p (B := 1) (by norm_num) (hp ▸ h2 _ (by omega)) as ⟨q, hq, bq⟩
    have e (i) : (back q).val[i]! = if i = k.val then q else x.val[i]! := by
      rw [hb, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
      split_ifs with c
      · rw [c, List.getElem?_set_self (by omega)]; rfl
      · rw [List.getElem?_set_ne (Ne.symm c)]
    have l : (back q).val.length = a.val.length := by rw [hb, Slice.set_val_eq, List.length_set, h1]
    refine ⟨_, rfl, l, fun i hi => ?_, fun i hi => ?_⟩ <;> rw [e]
    · split_ifs; exacts [bq, h2 i (by omega)]
    · by_cases c : i = k.val
      · rw [if_pos c, if_pos (by omega), hq, hp, h3 _ hk, if_neg (by omega), c]
      · rw [if_neg c, h3 i hi]; exact if_congr (by omega) rfl rfl
  · intro it it' x en ⟨h1, h2, h3⟩
    simp only [prove.state.multiply_by_x_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2, fun i hi => by rw [h3 i hi, if_pos (by simpa using hi)]⟩
end VrfRefine.LatticeVrf.Runs
