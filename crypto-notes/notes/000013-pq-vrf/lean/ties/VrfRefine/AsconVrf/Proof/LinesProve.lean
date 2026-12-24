import VrfRefine.AsconVrf.Proof.Degree
/-! # The prover's lines -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.line_check Polynomial
variable {s : Size} {H : Tables s}

theorem along_quad {ι K : Type} [Field K] [Fintype K] (big : 2 < Fintype.card K) {φ : (ι → K) → K} {w v} {a b c : K}
    (h : ∀ t, φ (w + t • v) = a + b * t + c * t ^ 2) : along φ w v 1 = b ∧ along φ w v 2 = c := by
  have : Polynomial.C a + Polynomial.C b * X + Polynomial.C c * X ^ 2 = Lagrange.interpolate Finset.univ id fun t => φ (w + t • v) :=
    Lagrange.eq_interpolate_of_eval_eq _ (fun _ _ _ _ e => e)
      (lt_of_le_of_lt (show degree _ ≤ (2 : ℕ) by compute_degree; rfl) (Nat.cast_lt.2 big)) fun t _ => by simp [h]
  simp [along, ← this, coeff_C]
theorem big : 2 < Fintype.card (Gf 128) := by rw [Gf.card]; norm_num
theorem bit_up {x : Bits Wit} {u : Wit → Gf 128} (hx : ∀ k, u k = algebraMap F2 _ (x k)) {b : Bool} {n} (l : n < 840)
    (h : (if b then 1 else 0 : F2) = wire x n) : wire u n = if b then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : Wit, k.num = n := by
    by_cases c : n < 128
    exacts [⟨.inl ⟨_, c⟩, rfl⟩, ⟨.inr ⟨n - 128, by omega⟩, by simp only [AsconVrf.Wit.num]; omega⟩]
  rw [AsconVrf.wire_num] at h ⊢
  rw [hx, ← h]; cases b <;> simp
theorem snoc_at {α : Type} [Inhabited α] {l : List α} {y : α} {Q : ℕ → α → Prop} {k} (a : l.length = k) (h : ∀ j < k, Q j l[j]!)
    (hy : Q k y) : ∀ j < k + 1, Q j (l ++ [y])[j]! := fun j hj => by
  by_cases c : j = k
  · subst c; simpa [← a] using hy
  · have := h j (by omega)
    rwa [getElem!_pos l j (by omega), ← List.getElem_append_left (bs := [y]) (h' := by simp; omega), ← getElem!_pos] at this
variable [Ext] [C : Computes s H]
theorem lines_prove_spec (h : Array U8 32#usize) (w) (l : Slice U128) (y z : Array U128 12#usize) {x} {u v : (PP s).S.Tags}
    (hw : WitIs w x) (hx : ∀ k, u.1 (.inl k) = algebraMap F2 _ (x k)) (hy : ∀ m, el y.val[mno (PP s) (.inl m)]! = u.2 m)
    (hv : TagsIs s l.val z v) (t : St (Slice U8)) : Lines.prove h w l y z ⦃ r =>
      Els (n := 4) r.slopes.val ((PP s).R.lines (matrix H (bits 256 h)) u fun k => along ((PP s).R.quad t () k) u.1 v.1 1) ∧
      Els (n := 4) r.intercepts.val ((PP s).R.lines (matrix H (bits 256 h)) v fun k => along ((PP s).R.quad t () k) u.1 v.1 2) ⦄ := by
  unfold Lines.prove Lines.prove_loop0 Lines.prove_loop1
  have l1 := hv.1.1
  have := usize_big
  have := LINES_val
  rw [LEN_eq]
  step as ⟨n, hn⟩
  refine spec_bind (push_loop _ (fun j g => el g = wire (u.1 ∘ .inl) j) _ _ (by simp; omega) ?_ ?_) ?_
  · intro j it it' p hj e hp
    simp only [Lines.prove_loop0.body, e, bind_tc_ok]
    have : j.val < 840 := by simpa using hj
    step*
    exact ⟨g, _, by rw [g_post, bit_up (u := u.1 ∘ .inl) hx this b_post], rfl, slopes1_post⟩
  · intro it it' x e
    simp [Lines.prove_loop0.body, e]
  rintro p ⟨q, q1, q2, q3⟩
  have hp := point_of q1 q2 q3
  rw [deref_val] at hp
  step as ⟨y', ey⟩
  refine spec_bind (extend_gf _ _ (by simp [hp.1, ey]; omega)) fun p2 e2 => ?_
  step as ⟨n', hn'⟩
  refine spec_bind (extend_gf _ _ (by simp)) fun v1 e1 => ?_
  step as ⟨z', ez⟩
  refine spec_bind (extend_gf _ _ (by simp [e1, ez]; omega)) fun v2 e3 => ?_
  step with PRODUCTS_spec as ⟨k, hk⟩
  let Q (d j : ℕ) (g : U128) := ∀ hj : j < 904, el g = along ((PP s).R.quad t () ⟨j, hj⟩) u.1 v.1 d
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec U128 × alloc.vec.Vec U128) => ∃ a b, r.1.val = p.val ++ y.val ++ a ∧
    r.2.val = l.val ++ z.val ++ b ∧ a.length = k ∧ b.length = k ∧ (∀ j < k, Q 1 j a[j]!) ∧ ∀ j < k, Q 2 j b[j]!)
    (fun r => ∃ a b, r.1.val = p.val ++ y.val ++ a ∧ r.2.val = l.val ++ z.val ++ b ∧ a.length = 904 ∧ b.length = 904 ∧
      (∀ j < 904, Q 1 j a[j]!) ∧ ∀ j < 904, Q 2 j b[j]!) _ _ _ (by simp) ⟨[], [], by simp [e2, ey], by simp [e3, e1, ez], by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨r1, r2⟩ hi e ⟨a', b', a1, a2, a3, a4, a5, a6⟩
    simp only [Lines.prove_loop1.body, e, bind_tc_ok]
    have : r1.val.length < Usize.max := by simp only at a1; simp [a1, hp.1]; omega
    have : r2.val.length < Usize.max := by simp only at a2; simp [a2]; omega
    step as ⟨a, b, c, p1, p2, p3, p4⟩
    step*
    have key := along_quad big (φ := (PP s).R.quad t () ⟨i.val, show i.val < 904 by omega⟩) (w := u.1) (v := v.1)
      (a := wire (u.1 ∘ .inl) a * wire (u.1 ∘ .inl) b + wire (u.1 ∘ .inl) c) (b := el g6) (c := el g9) fun τ => by
        refine (p4 (u.1 ∘ .inl + τ • (v.1 ∘ .inl))).trans ?_
        rw [g6_post, g4_post, g1_post, g3_post, g9_post, g_post, g2_post, g5_post, g7_post, g8_post]
        simp only [VrfRefine.AsconVrf.Fn.bang, hv.1.wire, p1, p2, p3]
        rw [wire_plus, wire_plus, wire_plus, wire_smul, wire_smul, wire_smul, bit_up (u := u.1 ∘ .inl) hx p1 b2_post, bit_up (u := u.1 ∘ .inl) hx p2 b1_post]
        cases b1 <;> cases b2 <;> simp <;> ring
    exact ⟨_, rfl, a' ++ [g6], b' ++ [g9], by rw [slopes1_post, a1, List.append_assoc], by rw [intercepts1_post, a2, List.append_assoc],
      by simp [a3], by simp [a4], snoc_at a3 a5 fun _ => key.1.symm, snoc_at a4 a6 fun _ => key.2.symm⟩
  · rintro it it' ⟨r1, r2⟩ e h
    simp only [Lines.prove_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
  rintro ⟨r1, r2⟩ ⟨a, b, a1, a2, a3, a4, a5, a6⟩
  step as ⟨n1, hn1⟩
  step as ⟨n2, hn2⟩
  step as ⟨ws, w1, w2⟩
  have n3 : n2.val = 7024 := by rw [hn2, hn1, this]
  simp only at a1 a2
  refine spec_bind (lines_combine_spec _ _ (by simp [w1, n3]) (by simp [a1, a3, hp.1])) fun c1 hc1 => ?_
  refine spec_bind (lines_combine_spec _ _ (by simp [w1, n3]) (by simp [a2, a4, l1])) fun c2 hc2 => ?_
  refine (spec_ok _).2 ⟨⟨by simp, fun r => ?_⟩, by simp, fun r => ?_⟩
  · rw [hc1 r r.2, deref_val, deref_val, a1, line_congr (W' := fun k => toK (ctr H (bits 256 h) k)) (fun k l => w2 k (by omega)) r.2,
      terms_line ⟨hp, hy⟩ fun n => a5 n n.2 n.2]
    rfl
  · rw [hc2 r r.2, deref_val, deref_val, a2, line_congr (W' := fun k => toK (ctr H (bits 256 h) k)) (fun k l => w2 k (by omega)) r.2,
      terms_line hv fun n => a6 n n.2 n.2]
    rfl
end VrfRefine.AsconVrf
