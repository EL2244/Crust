import VrfRefine.AsconVrf.Proof.Transcript
import VrfRefine.AsconVrf.Proof.Ascon
/-! # The line check -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el)
open Gadget Shape
open lean lean.line_check

theorem PRODUCTS_spec : ascon.constraints.PRODUCT_CONSTRAINTS ⦃ r => r.val = 904 ⦄ := by
  unfold ascon.constraints.PRODUCT_CONSTRAINTS; rw [LEN_eq]; step*
attribute [local step] PRODUCTS_spec
@[step] theorem TERMS_spec : TERMS ⦃ r => r.val = 1756 ⦄ := by unfold TERMS; rw [LEN_eq]; step*
theorem get_slice {α : Type} [Inhabited α] (l : List α) (a b i : ℕ) (h : a + i < b) : (l.slice a b)[i]! = l[a + i]! := by
  simp [List.slice, List.getElem!_eq_getElem?_getD, show i < b - a by omega]
theorem get_drop {α : Type} [Inhabited α] (l : List α) (a i : ℕ) : (l.drop a)[i]! = l[a + i]! := by
  simp [List.getElem!_eq_getElem?_getD]
/-- One line, by numbers. -/
def line (W T : ℕ → Gf 128) (r : ℕ) : Gf 128 := ∑ k ∈ Finset.range 848, W (r * 1756 + k) * T k + T (848 + r) +
  ∑ k ∈ Finset.range 904, W (r * 1756 + (852 + k)) * T (852 + k)
@[step] theorem lines_combine_spec (w t : Slice U128) (hw : w.val.length = 7024) (ht : t.val.length = 1756) :
    combine w t ⦃ a => ∀ r < 4, el a.val[r]! = line (fun k => el w.val[k]!) (fun k => el t.val[k]!) r ⦄ := by
  unfold combine combine_loop
  rw [LEN_eq]
  step*
  have := LINES_val
  refine spec_mono (fill_loop _ (fun r x => el x = line (fun k => el w.val[k]!) (fun k => el t.val[k]!) r) _ _ _ (by simp)
    (by simp [this]) ?_ ?_) fun a h r l => h.1 r (by simp) (by omega)
  · intro i it it' x _ hi e _ _
    simp only [combine_loop.body, e, bind_tc_ok]
    have b1 : before.val = 848 := by scalar_tac
    have b2 : after.val = 852 := by scalar_tac
    step as ⟨n, hn⟩
    step as ⟨a, r1⟩
    step as ⟨j, hj⟩
    step as ⟨n', hn'⟩
    step as ⟨b, r2⟩
    rw [hn] at r1; rw [hj, hn'] at r2
    step as ⟨row, w1, w2⟩
    have w2 : row.val.length = 1756 := by scalar_tac
    step as ⟨s0, s1, s2⟩
    step as ⟨t0, t1, t2⟩
    step as ⟨g, hg⟩
    step as ⟨k, hk⟩
    step as ⟨g1, hg1⟩
    step as ⟨g2, hg2⟩
    step as ⟨u0, u1, u2⟩
    step as ⟨v0, v1, v2⟩
    step as ⟨g3, hg3⟩
    step as ⟨g4, hg4⟩
    step as ⟨z, hz⟩
    refine ⟨g4, ?_, by rw [hz]⟩
    rw [hg4, hg2, hg, hg3, hg1, show s0.val.length = 848 by scalar_tac, show u0.val.length = 904 by scalar_tac, line,
      ← getElem!_pos t.val, hk, b1]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [s1, t1, w1, get_slice _ _ _ _ (by scalar_tac), get_slice _ _ _ _ (by scalar_tac), get_slice _ _ _ _ (by scalar_tac), r1,
        Nat.zero_add]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [u1, v1, w1, get_drop, get_drop, get_slice _ _ _ _ (by scalar_tac), r1, b2]
  · intro it it' x e
    simp [combine_loop.body, e]

variable {s : Size}
theorem lines_eq (W T : ℕ → Gf 128) (q : (PP s).S.Tags) (y : Fin 904 → Gf 128) (h1 : ∀ k : Wit, T k.num = q.1 (.inl k))
    (h2 : ∀ m, T (840 + mno (PP s) (.inl m)) = q.2 m) (h3 : ∀ n : Fin 904, T (852 + n) = y n) (r : Fin 4) :
    (PP s).R.lines (fun r k => W (r * 1756 + Cipher.col _ k)) q y r = line W T r := by
  have a := fun k => h1 (.inl k)
  have b := fun k => h1 (.inr k)
  have c := fun k => h2 (.inl k)
  have d := h2 (.inr r)
  simp only [AsconVrf.Wit.num, mno] at a b c d
  simp only [Rel.lines, line, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Cipher.col, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← a, ← b, ← c, ← d]
  rw [← funext h3]
  rw [show 848 = 128 + 712 + 8 from rfl, Finset.sum_range_add, Finset.sum_range_add, ← Finset.sum_range_reflect _ 8]
  simp only [Finset.sum_range]
  have e : ∀ a b c d f : Gf 128, a + b + (c + d) + f = a + b + c + f + d := fun _ _ _ _ _ => by ring
  rw [show 840 + (8 + r.val) = 128 + 712 + 8 + r.val by omega]
  exact e ..
variable {H : Tables s}
variable (H) in
/-- The matrix that the first digest gives. -/
def matrix (h : Dg) : (PP s).R.Mat := fun r k => toK (ctr H h (r * 1756 + Cipher.col _ k))
theorem val_one (h : Dg) : val (tab H) ((Cipher.chain (PP s)).one h) = (matrix H h, ()) := by
  simp only [Cipher.chain, val_map, val_all, tab_aes256]; rfl
theorem PointIs.wire {l : List U128} {x} (h : PointIs l x) {n} (hn : n < 840) : el l[n]! = wire x n := by
  unfold AsconVrf.wire
  split
  · exact h.2 (.inl ⟨n, ‹_›⟩)
  · have := h.2 (.inr ⟨n - 128, by omega⟩)
    rwa [AsconVrf.Wit.num, show 128 + (n - 128) = n by omega] at this
theorem wire_smul (c : Gf 128) (x : Wit → Gf 128) (n) : wire (c • x) n = c * wire x n := by
  unfold AsconVrf.wire; split_ifs <;> simp
theorem wire_plus (x y : Wit → Gf 128) (n) : wire (x + y) n = wire x n + wire y n := by
  unfold AsconVrf.wire; split_ifs <;> simp
@[step] theorem extend_gf (v : alloc.vec.Vec U128) (a : Slice U128) (h : v.val.length + a.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice primitives.field.Gf128.Insts.CoreCloneClone v a ⦃ r => r.val = v.val ++ a.val ⦄ :=
  extend_spec' _ (fun _ => rfl) v a h
/-- A line over the list of terms l ++ m ++ u is the model's line. -/
theorem terms_line {l u : List U128} {m : Array U128 12#usize} {q} (hq : TagsIs s l m q) {y : Fin 904 → Gf 128}
    (hu : ∀ n : Fin 904, el u[n.val]! = y n) (W : ℕ → Gf 128) (r : Fin 4) :
    line W (fun k => el (l ++ m.val ++ u)[k]!) r = (PP s).R.lines (fun r k => W (r * 1756 + Cipher.col _ k)) q y r := by
  have a := hq.1.1
  refine (lines_eq W _ q y (fun k => ?_) (fun k => ?_) (fun n => ?_) r).symm
  · have : k.num < 840 := by rcases k with k | k <;> simp only [AsconVrf.Wit.num] <;> omega
    have e := hq.1.2 k
    simp only [List.getElem!_eq_getElem?_getD] at e ⊢
    rwa [List.append_assoc, List.getElem?_append_left (by omega)]
  · have : mno (PP s) (.inl k) < 12 := mno_lt s (Slice U8) (.inl k)
    have e := hq.2 k
    simp only [List.getElem!_eq_getElem?_getD] at e ⊢
    rwa [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), a, Nat.add_sub_cancel_left]
  · have e := hu n
    simp only [List.getElem!_eq_getElem?_getD] at e ⊢
    rwa [List.getElem?_append_right (by simp; omega), List.length_append, a, m.property, show 852 + n.val - _ = n by simp]
theorem line_congr {W W' T : ℕ → Gf 128} (h : ∀ k < 7024, W k = W' k) {r} (l : r < 4) : line W T r = line W' T r := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_ <;>
    exact Finset.sum_congr rfl fun k hk => by rw [h _ (by have := Finset.mem_range.1 hk; omega)]
variable [Ext] [C : Computes s H]
@[step] theorem lines_recover_spec (h : Array U8 32#usize) (a : Array U128 4#usize) (l : Slice U128) (m : Array U128 12#usize) (Δ : U128)
    {α : Fin 4 → Gf 128} {q} (ha : Els a.val α) (hq : TagsIs s l.val m q) (hΔ : el Δ ≠ 0) (t : St (Slice U8)) :
    Lines.recover h a l m Δ ⦃ r => r.slopes = a ∧ Els (n := 4) r.intercepts.val ((PP s).R.beta t () (matrix H (bits 256 h)) α q (el Δ)) ⦄ := by
  unfold Lines.recover Lines.recover_loop0 Lines.recover_loop1
  have l1 := hq.1.1
  have := usize_big
  step as ⟨n, hn⟩
  refine spec_bind (extend_gf _ _ (by simp)) fun v1 e1 => ?_
  step as ⟨m', e⟩
  refine spec_bind (extend_gf _ _ (by simp [e1, e]; omega)) fun v2 e2 => ?_
  step as ⟨k, hk⟩
  have e3 : v2.val = l.val ++ m.val := by simp_all
  have := LINES_val
  refine spec_bind (push_loop _ (fun n y => ∀ hn : n < 904, el y = homog 2 ((PP s).R.quad t () ⟨n, hn⟩) q.1 (el Δ)) _ _
    (by simp [e3]; omega) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [Lines.recover_loop0.body, e, bind_tc_ok]
    step as ⟨a, b, c, p1, p2, p3, p4⟩
    step*
    refine ⟨g5, _, fun _ => ?_, rfl, terms1_post⟩
    have : (PP s).R.quad t () ⟨i.val, ‹_›⟩ ((el Δ)⁻¹ • q.1) = _ := p4 ((el Δ)⁻¹ • (q.1 ∘ .inl))
    rw [homog, if_neg hΔ, this, g5_post, g2_post, g4_post, g_post, g1_post, g3_post]
    simp only [← getElem!_pos, hq.1.wire, p1, p2, p3]
    rw [wire_smul, wire_smul, wire_smul]
    field_simp
  · intro it it' x e
    simp [Lines.recover_loop0.body, e]
  rintro v3 ⟨u, u1, u2, u3⟩
  step as ⟨n1, hn1⟩
  step as ⟨n2, hn2⟩
  step as ⟨w, w1, w2⟩
  have n3 : n2.val = 7024 := by rw [hn2, hn1, this]
  refine spec_bind (lines_combine_spec _ _ (by simp [w1, n3]) (by simp [u1, e3, u2, hk, l1])) fun y hy => ?_
  refine spec_bind (fill_loop _ (fun r x => el x = el y.val[r]! + el a.val[r]! * el Δ) _ _ _ (by simp) (by simp [this]) ?_ ?_) ?_
  · intro i it it' x _ hi e _ old
    simp only [Lines.recover_loop1.body, e, bind_tc_ok]
    step*
    refine ⟨g3, ?_, by rw [index_mut_back_post]⟩
    rw [g3_post, g2_post, g_post, g1_post, ← old _ (.inr le_rfl), getElem!_pos, getElem!_pos]
  · intro it it' x e
    simp [Lines.recover_loop1.body, e]
  rintro z ⟨z1, -⟩
  refine (spec_ok _).2 ⟨rfl, by simp, fun r => ?_⟩
  rw [z1 r (by simp) (by omega), hy r r.2, ha.2, deref_val, deref_val, u1, e3,
    line_congr (W' := fun k => toK (ctr H (bits 256 h) k)) (fun k l => w2 k (by omega)) r.2,
    terms_line hq (y := fun k => homog 2 ((PP s).R.quad t () k) q.1 (el Δ)) (fun n => u3 n (by omega) n.2)]
  rfl
end VrfRefine.AsconVrf
