import VrfRefine.AsconVrf.Proof.AsconLayers
import VrfRefine.AsconVrf.Proof.AsconMatrix
/-! # The constraints of degree 9 -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open ascon ascon.constraints ascon.wires ascon.statement
open AsconVrf (lifted affine flat gap)

theorem point_wire {l x} (h : PointIs l x) {n : ℕ} (hn : n < 840) : el l[n]! = wire x n := by
  unfold AsconVrf.wire
  split
  · exact h.2 (.inl ⟨n, ‹_›⟩)
  · rw [← h.2]; show _ = el l[128 + (n - 128)]!; rw [show 128 + (n - 128) = n by omega]
@[step] theorem load_wires_spec (p : Slice U128) (a : Usize) {x} (h : PointIs p.val x) (l : a.val + 320 ≤ 840) :
    load_wires p a ⦃ s => lanes wv s = AsconVrf.state x a.val ⦄ := by
  unfold load_wires load_wires_loop
  have := h.1
  step as ⟨g, _, _⟩
  step with fill_loop (N := 5#usize) _ (fun i (v : Wires) => wv v = fun j => wire x (a.val + 64 * i + j.val)) 0#usize 5#usize _
    (by simp) le_rfl as ⟨w, h1, _⟩
  · intro i it it' y _ hi e _ _
    simp only [load_wires_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, ?_, by rw [a_post]⟩
    rw [w_post]; funext j
    have := j.val_lt
    rw [if_pos (by exact this), point_wire h (by scalar_tac), i2_post, i1_post]
  · intro it it' x e
    simp [load_wires_loop.body, e]
  · funext i; rw [lanes_wv, h1 _ (by simp) i.isLt]; rfl
@[step] theorem weigh_spec (w : Slice U128) (s) (l : 320 ≤ w.val.length) :
    weigh w s ⦃ r => el r = ∑ k ∈ Finset.range 320, el w.val[k]! * flat (lanes wv s) k ⦄ := by
  unfold weigh weigh_loop
  step as ⟨g, _, hg⟩
  refine index_loop _ (fun n q => q.1 = s ∧ el q.2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range 64,
    el w.val[64 * i + j]! * flat (lanes wv s) (64 * i + j)) _ _ _ _ (by simp) ⟨rfl, by simpa⟩ ?_ ?_
  · rintro n it it' ⟨s, y⟩ hn e ⟨⟨⟩, hy⟩
    have hn : n.val < 5 := hn
    simp only [weigh_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨t, ht⟩
    step*
    refine ⟨_, rfl, rfl, ?_⟩
    rw [Finset.sum_range_succ, sum1_post, hy, g_post, show t.val.length = 64 by simp [ht]]
    refine congrArg _ (Finset.sum_congr rfl fun u hu => ?_)
    have hu : u < 64 := by simpa using hu
    rw [mul_comm, flat, lanes_wv, wv, ZMod.val_natCast, Fin.val_ofNat, s1_post, ht, hv, bang, Array.val_to_slice,
      show (64 * n.val + u) / 64 % 5 = n.val by omega, show (64 * n.val + u) % 64 = u by omega, ← i1_post]
    congr 2; simp_lists
  · rintro it it' ⟨s, y⟩ e ⟨⟨⟩, hy⟩
    simp only [weigh_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy.trans (sum_blocks (fun k => el w.val[k]! * flat (lanes wv s) k) 5 64)⟩
@[step] theorem weigh_call_spec (w : Slice U128) (a m z) (l : 640 ≤ w.val.length) : weigh_call w a m z ⦃ r => el r =
    ∑ k ∈ Finset.range 320, el w.val[k]! * flat (gap (lanes wv a) (lanes wv m) (lanes wv z) false) k +
    ∑ k ∈ Finset.range 320, el w.val[320 + k]! * flat (gap (lanes wv a) (lanes wv m) (lanes wv z) true) k ⦄ := by
  unfold weigh_call
  have := wires_lawful
  have := STATE_BITS_val
  step*
  rw [r_post, g_post, g1_post, after_round_4_post, after_round_9_post, s_post, s1_post, s2_post, s3_post, start1_post]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) (Finset.sum_congr rfl fun k hk => ?_) <;>
    have hk : k < 320 := by simpa using hk
  · rw [show s4.val[k]! = w.val[k]! by rw [s4_post]; simp_lists]; rfl
  · rw [show s5.val[k]! = w.val[320 + k]! by rw [s5_post, this]; simp_lists]; rfl
theorem high_sum (x : Wit → Gf 128) (t : St (Slice U8)) (f : ℕ → Gf 128) :
    let a := gap (AsconVrf.start x t.h) (AsconVrf.state x 192) (AsconVrf.finish x t.y)
    let b := gap (AsconVrf.start x t.d.1) (AsconVrf.state x 512) (AsconVrf.unmask x t)
    ∑ k : Fin 1280, f k * high x t k = (∑ k ∈ Finset.range 320, f k * flat (a false) k + ∑ k ∈ Finset.range 320, f (320 + k) * flat (a true) k) +
    (∑ k ∈ Finset.range 320, f (640 + k) * flat (b false) k + ∑ k ∈ Finset.range 320, f (640 + (320 + k)) * flat (b true) k) := by
  intro a b
  let g (n : ℕ) := f n * flat ((if n < 640 then a else b) (decide (320 ≤ n % 640))) (n % 320)
  rw [show ∑ k : Fin 1280, f k * high x t k = ∑ k ∈ Finset.range (320 + 320 + (320 + 320)), g k from (Finset.sum_range g).symm,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_) <;> refine Finset.sum_congr rfl fun k hk => ?_ <;>
    have hk : k < 320 := by simpa using hk
  · have : decide (320 ≤ k % 640) = false := decide_eq_false (by omega)
    simp only [g, this, if_pos (show k < 640 by omega), Nat.mod_eq_of_lt hk]
  · have : decide (320 ≤ (320 + k) % 640) = true := decide_eq_true (by omega)
    simp only [g, this, if_pos (show 320 + k < 640 by omega), show (320 + k) % 320 = k by omega]
  · have : decide (320 ≤ (640 + k) % 640) = false := decide_eq_false (by omega)
    simp only [g, Nat.reduceAdd, this, if_neg (show ¬ 640 + k < 640 by omega), show (640 + k) % 320 = k by omega]
  · have : decide (320 ≤ (640 + (320 + k)) % 640) = true := decide_eq_true (by omega)
    simp only [g, Nat.reduceAdd, this, if_neg (show ¬ 640 + (320 + k) < 640 by omega), show (640 + (320 + k)) % 320 = k by omega]
theorem key_is {p : List U128} {x} (h : PointIs p x) {a b c d : Wires} (ha : wv a = fun j => if j.val < 64 then el p[0 + j.val]! else 0)
    (hb : wv b = fun j => if j.val < 64 then el p[64 + j.val]! else 0) (hc : wv c = fun j => if j.val < 64 then el p[128 + j.val]! else 0)
    (hd : wv d = fun j => if j.val < 8 then el p[832 + j.val]! else 0) : KeyIs (Array.make 4#usize [a, b, c, d]) x := by
  intro n hn j hj
  have ha := congrFun ha j; have hb := congrFun hb j; have hc := congrFun hc j; have hd := congrFun hd j
  simp only [wv, ZMod.val_cast_of_lt hj, hj, if_true] at ha hb hc hd
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  unfold lifted
  rcases this with rfl | rfl | rfl | rfl
  · rw [if_pos (by omega)]; exact ha.trans (point_wire h (by omega))
  · rw [if_pos (by omega)]; exact hb.trans (point_wire h (by omega))
  · rw [if_pos (by omega)]; exact hc.trans (point_wire h (by omega))
  · rw [if_neg (by omega)]; refine hd.trans ?_
    split
    · rw [point_wire h (by omega)]; congr 1; omega
    · rw [AsconVrf.wire, dif_neg (by omega), dif_neg (by omega)]
theorem evals_of {r : RoundConstraints} {t : St (Slice U8)} (h1 : Layered r.value_start (acts .First t.h))
    (h2 : Layered r.value_end (acts .Last (Vrf.Ascon.unlin t.y))) (h3 : Layered r.commitment_start (acts .First t.d.1))
    (l : r.commitment_end.matrix.val.length = 320) (m1 : MatIs r.commitment_end.matrix.val 0 t.d.2.1)
    (m2 : MatIs r.commitment_end.matrix.val 160 t.d.2.2) (hp : ∀ (i : Fin 5) (j : ZMod 64), sv r.commitment_end.masked i j =
      if 64 * i.val + j.val < 160 then t.pk.2.1 (Fin.ofNat _ (64 * i.val + j.val)) else t.pk.2.2 (Fin.ofNat _ (64 * i.val + j.val - 160))) :
    Evals r t := by
  intro w p χ x hw hx
  unfold RoundConstraints.evaluate
  have := STATE_BITS_val
  have := hw.1
  have := hx.1
  step as ⟨w0, h0⟩
  iterate 5 step
  have hk : KeyIs (Array.make 4#usize [w0, w1, w2, w3]) x := key_is hx h0 w1_post w2_post (by rw [w3_post, show i1.val = 832 by omega])
  step*
  have hw' (k : Fin 1280) : χ k = el w.val[k.val]! := (hw.2 k).symm
  simp only [hw']
  rw [high_sum x t fun k => el w.val[k]!, y_post, value_call_post, commitment_call_post, s1_post, s2_post, s3_post, s5_post, s6_post, s7_post,
    show i6.val = 512 by omega]
  have um : (fun (i : Fin 5) (j : ZMod 64) => emb (sv r.commitment_end.masked i j) + ∑ c : Fin 200,
      emb (bit r.commitment_end.matrix.val[64 * i.val + j.val]!.val[c.val / 64]!.val (c.val % 64)) * lifted x c) = AsconVrf.unmask x t := by
    funext i j
    have := j.val_lt
    unfold MatIs at m1 m2
    simp only [AsconVrf.unmask, hp]
    split
    · simp only [← m1, Fin.val_ofNat, zero_add, Nat.mod_eq_of_lt ‹_›]
    · simp only [← m2, Fin.val_ofNat, show 160 + (64 * i.val + j.val - 160) % 160 = 64 * i.val + j.val by omega]
  rw [um]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_) <;> refine Finset.sum_congr rfl fun k hk => ?_ <;>
    have hk : k < 320 := by simpa using hk
  · rw [show s.val[k]! = w.val[k]! by rw [s_post]; simp_lists]; rfl
  · rw [show s.val[320 + k]! = w.val[320 + k]! by rw [s_post]; simp_lists]; rfl
  · rw [show s4.val[k]! = w.val[640 + k]! by rw [s4_post, show i5.val = 640 by omega]; simp_lists]; rfl
  · rw [show s4.val[320 + k]! = w.val[640 + (320 + k)]! by rw [s4_post, show i5.val = 640 by omega]; simp_lists]; rfl
theorem constraints_new [Ext] {s : Size} {H : Tables s} [Computes s H] (t : Statement) :
    RoundConstraints.new t ⦃ r => Evals r (stmtOf H t) ⦄ := by
  unfold RoundConstraints.new
  have := words_lawful
  step*
  rw [stmtOf, stmt_eq]
  refine evals_of (s1_post ▸ kl_post) ?_ (s2_post ▸ kl2_post) v_post v_post1 v_post2 fun i j => ?_
  · rw [sv, value1_post, ← sv, value_post, s_post] at kl1_post
    simpa [AsconVrf.value] using kl1_post
  · have := j.val_lt
    simp only [s3_post, blockAt, keyAt, Coded.get, Fin.val_ofNat]
    split
    · rw [Nat.mod_eq_of_lt ‹_›]
    · rw [show 128 + (64 * i.val + j.val) = 8 * 36 + (64 * i.val + j.val - 160) % 160 by omega]
end VrfRefine.AsconVrf.Fn
