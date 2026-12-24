import VrfRefine.AsconVrf.Proof.Tree
import VrfRefine.AsconVrf.Proof.MaskTags
/-! # The garbled bits, and the tags of the masks -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf bit_xor bit_of_lt)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire)
open VrfRefine.Primitives (el)
open VrfRefine.Vole
open Gadget Shape
variable [Ext] {s : Size} {H : Tables s} [C : Computes s H] {p : lean.params.Params}
open lean lean.vole lean.masks

/-- The block from which the hash of a label is cut. -/
def hashAt (H : Tables s) (d : Dg) (e : ℕ) (l : Blk) (j : ℕ) : F2 :=
  if h : j < 128 then (aes128 H (ctr H d (Cipher.labelAt e 0)) l + aes128 H (ctr H d (Cipher.labelAt e 1)) l) ⟨j, h⟩ else 0
omit C [ascon_vrf.Ext] in
theorem labelHash_eq (d e l m) : labelHash H d e l m = hashAt H d (Crt.index e) l (mno _ m) := by
  simp only [labelHash, Cipher.ops, val_bind, val_pure, tab_under]; rfl
def HashIs (H : Tables s) [C : Computes s H] (d : Dg) (e : ℕ) (h : LabelHash) : Prop :=
  C.Keyed128 h.first (ctr H d (Cipher.labelAt e 0)) ∧ C.Keyed128 h.second (ctr H d (Cipher.labelAt e 1))
theorem hash_new {d} (k : Slice U128) (e : Usize) (he : e.val < 312) (k1 : k.val.length = 624)
    (k2 : ∀ e < 312, ∀ b < 2, blk k.val[2 * e + b]! = ctr H d (Cipher.labelAt e b)) : LabelHash.new k e ⦃ h => HashIs H d e.val h ⦄ := by
  have := usize_big
  unfold LabelHash.new
  step as ⟨i, hi⟩
  step with sget as ⟨a, ha⟩
  step with o_key128 as ⟨c, hc⟩
  step as ⟨i', hi'⟩
  step as ⟨j, hj⟩
  step with sget as ⟨b, hb⟩
  step with o_key128 as ⟨c', hc'⟩
  rw [ha, hi, ← Nat.add_zero (2 * _), k2 _ he _ two_pos] at hc
  rw [hb, hj, hi', k2 _ he _ one_lt_two] at hc'
  exact ⟨hc, hc'⟩
theorem hash_of {d e} (h : LabelHash) (hh : HashIs H d e h) (l : U128) :
    h.of l ⦃ r => r.val < 2 ^ 12 ∧ ∀ j < 12, bit r.val j = hashAt H d e (blk l) j ⦄ := by
  unfold LabelHash.of
  step with o_one128 _ _ l hh.1 as ⟨a, ha⟩
  step with o_one128 _ _ l hh.2 as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨c', hc'⟩
  step with masks_count as ⟨n, hn⟩
  step as ⟨t, ht⟩
  have : (UScalar.cast .U16 t).val = c.val % 2 ^ 12 := by
    rw [UScalar.cast_val_eq, ht, hn, hc']; simp only [UScalarTy.numBits]; omega
  rw [this]
  refine ⟨by omega, fun j hj => ?_⟩
  rw [bit_mod, if_pos hj, hashAt, dif_pos (by omega), ← ha, ← hb, ← blk_xor, hc]; rfl
variable (σ : salt.Salt) {d : Dg} (hσ : SaltIs H σ d) (hp : size p = s) (l : Slice Share) {r} (h : RowsIs s l.val r)
include hσ hp h
@[step] theorem masks_evaluate_spec (g : Array U16 312#usize) (c : U128) {z x} (hg : MaskBitsIs s g z) (hc : ChalIs s c x) :
    evaluate p σ l g c ⦃ a => MasksIs s a (maskTag r fun e => labelHash H d e (label r e) + form e x • z e) ⦄ := by
  have hP := products_val
  obtain ⟨-, -, -, b1, -⟩ := s.bounds Unit
  unfold evaluate
  step with labels_spec hp l h as ⟨a, ha⟩
  step with label_keys_spec σ hσ _ hP as ⟨k, k1, k2⟩
  step as ⟨f, f1, f2⟩
  have : evaluate_loop ⟨0#usize, crt.PRODUCTS⟩ g c a k f (Array.repeat 312#usize 0#u16) ⦃ y => ∀ e < 312, ∀ j < 12, bit y.val[e]!.val j =
      hashAt H d e (blk a.val[e]!) j + (∑ i ∈ Finset.range 128, bit f.val[e]!.val i * bit c.val i) * bit g.val[e]!.val j ⦄ := by
    unfold evaluate_loop
    refine spec_mono (fill_loop _ (fun e (y : U16) => ∀ j < 12, bit y.val j =
      hashAt H d e (blk a.val[e]!) j + (∑ i ∈ Finset.range 128, bit f.val[e]!.val i * bit c.val i) * bit g.val[e]!.val j)
      _ _ _ (by simp) (by simp [hP]) ?_ ?_) fun y hy e he => hy.1 e (by simp) (hP ▸ he)
    · intro i it it' y _ hi e _ _
      unfold evaluate_loop.body
      simp only [e, bind_tc_ok, Std.lift]
      step with hash_new k.deref i (by omega) (by simpa using k1) (by simpa using k2) as ⟨u, hu⟩
      step with aget as ⟨b, hb⟩
      step with hash_of u hu as ⟨v, _, hv⟩
      step as ⟨_, back, _, hback⟩
      step with aget as ⟨w, hw⟩
      step as ⟨c', hc'⟩
      step as ⟨t, ht⟩
      rw [← hw, ← hc', ← ht, ← hb]
      split
      · step with aget as ⟨m, hm⟩
        step with aget as ⟨v', hv'⟩
        step as ⟨y', hy'⟩
        have : v' = v := by rw [hv', hback]; simp_lists
        refine ⟨v ^^^ m, fun j hj => by rw [UScalar.val_xor, bit_xor, hv j hj, hm, one_mul], ?_⟩
        rw [hy', hback, this]; congr 2; apply Std.Array.ext; simp
      · exact (spec_ok _).2 ⟨v, fun j hj => by rw [hv j hj]; simp, by rw [hback]⟩
    · intro it it' y e
      unfold evaluate_loop.body
      simp [e]
  step with this as ⟨y, hy⟩
  refine recombine_spec hp l h y fun e m => ?_
  rw [hy _ (index_lt s e) _ (mno_lt s _ m), ha, hg.2, sum_low hc.1 (by omega), ← labelHash_eq]
  have : form e x = ∑ i ∈ Finset.range s.b, bit f.val[Crt.index e]!.val i * bit c.val i :=
    Eq.trans (Finset.sum_congr rfl fun q _ => by rw [← f2, ← hc.2]) (sum_chal' _ _)
  rw [← this]; rfl
omit hσ hp h C [ascon_vrf.Ext] in
theorem forms_spec (a : Array U128 12#usize) (n e : Usize) (hn : n.val = 12) (he : e.val < 312) :
    garble_loop0_loop0 ⟨0#usize, n⟩ a e 0#u16 ⦃ r => ∀ j, bit r.val j = if j < 12 then
      ∑ i ∈ Finset.range 128, bit crt.tables.MASK_FORMS.val[e.val]!.val i * bit a.val[j]!.val i else 0 ⦄ := by
  unfold garble_loop0_loop0
  generalize hF : crt.tables.MASK_FORMS = F
  refine index_loop _ (fun k (r : U16) => ∀ j, bit r.val j = if j < k then
      ∑ i ∈ Finset.range 128, bit F.val[e.val]!.val i * bit a.val[j]!.val i else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    unfold garble_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.lift, hF]
    step with aget as ⟨x, hx⟩
    step with aget as ⟨y, hy⟩
    step as ⟨y', hy'⟩
    step as ⟨b, hb⟩
    step as ⟨t, ht, _⟩
    refine ⟨_, rfl, fun j => ?_⟩
    have one (k) : bit (UScalar.cast_fromBool .U16 b).val k = if k = 0 then (if b then 1 else 0) else 0 := by
      cases b
      · simp
      · simpa [eq_comm] using bit_two_pow 0 k
    rw [UScalar.val_or, bit_or, hr, ht, size16, bit_shl_mod, one, hb, hx, hy', hy]
    rcases lt_trichotomy j i.val with c | rfl | c
    · rw [if_pos c, if_neg (by omega), if_pos (by omega)]; simp
    · rw [if_neg (lt_irrefl _), if_pos (by omega), if_pos (by omega), if_pos (by omega)]; simp
    · rw [if_neg (by omega), if_neg (show ¬ j - i.val = 0 by omega), if_neg (show ¬ j < i.val + 1 by omega)]; simp
  · intro it it' r e hr
    unfold garble_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at hr⟩
@[step] theorem garble_spec (δ : U128) (a : Array U128 12#usize) {y} (hy : MasksIs s a y) :
    garble p σ l δ a ⦃ b g => MasksIs s b (maskTag r fun e => labelHash H d e (label r e)) ∧
      MaskBitsIs s g fun e m => labelHash H d e (label r e) m + labelHash H d e (label r e + blk δ) m + s.G.f e (y m) ⦄ := by
  have hP := products_val
  unfold garble
  step with labels_spec hp l h as ⟨b, hb⟩
  step with label_keys_spec σ hσ _ hP as ⟨k, k1, k2⟩
  generalize hF : crt.tables.MASK_FORMS = F
  have : garble_loop0 ⟨0#usize, crt.PRODUCTS⟩ δ a b k (Array.repeat 312#usize 0#u16) (Array.repeat 312#usize 0#u16) ⦃ u g => ∀ e < 312,
      g.val[e]!.val < 2 ^ 12 ∧ ∀ j < 12, bit u.val[e]!.val j = hashAt H d e (blk b.val[e]!) j ∧ bit g.val[e]!.val j =
        hashAt H d e (blk b.val[e]!) j + hashAt H d e (blk b.val[e]! + blk δ) j +
          ∑ i ∈ Finset.range 128, bit F.val[e]!.val i * bit a.val[j]!.val i ⦄ := by
    unfold garble_loop0
    refine index_loop _ (fun n (x : Array U16 312#usize × Array U16 312#usize) => ∀ e < n,
      x.2.val[e]!.val < 2 ^ 12 ∧ ∀ j < 12, bit x.1.val[e]!.val j = hashAt H d e (blk b.val[e]!) j ∧ bit x.2.val[e]!.val j =
        hashAt H d e (blk b.val[e]!) j + hashAt H d e (blk b.val[e]! + blk δ) j +
          ∑ i ∈ Finset.range 128, bit F.val[e]!.val i * bit a.val[j]!.val i) _ _ _ _ (by simp) (fun _ h => absurd h (by simp)) ?_ ?_
    · rintro i it it' ⟨u, g⟩ hi e hr
      unfold garble_loop0.body
      simp only [e, bind_tc_ok, Std.lift]
      step with hash_new k.deref i (by omega) (by simpa using k1) (by simpa using k2) as ⟨t, ht⟩
      step with masks_count as ⟨n, hn⟩
      step with forms_spec a n i hn (by omega) as ⟨f, hf⟩
      rw [hF] at hf
      step with aget as ⟨x, hx⟩
      step with hash_of t ht as ⟨v, v1, v2⟩
      step as ⟨u', hu⟩
      step with aget as ⟨v', hv'⟩
      step with aget as ⟨x', hx'⟩
      step as ⟨x'', hx''⟩
      step with hash_of t ht as ⟨w, w1, w2⟩
      step as ⟨g', hg⟩
      refine ⟨_, rfl, fun e he => ?_⟩
      have ev : u'.val[i.val]! = v := by rw [hu]; simp_lists
      by_cases c : e = i.val
      · have eg : g'.val[i.val]! = v ^^^ w ^^^ f := by rw [hg, hv', ev]; simp_lists
        have : f.val < 2 ^ 12 := lt_of_bit fun j hj => by rw [hf, if_neg (by omega)]
        rw [c, ev, eg, UScalar.val_xor, UScalar.val_xor]
        refine ⟨Nat.xor_lt_two_pow (Nat.xor_lt_two_pow v1 w1) this, fun j hj => ⟨hx ▸ v2 j hj, ?_⟩⟩
        rw [bit_xor, bit_xor, v2 j hj, w2 j hj, hf, if_pos hj, hx'', blk_xor, hx, hx']
      · have e1 : u'.val[e]! = u.val[e]! := by rw [hu]; simp_lists
        have e2 : g'.val[e]! = g.val[e]! := by rw [hg]; simp_lists
        rw [e1, e2]; exact hr e (by omega)
    · rintro it it' ⟨u, g⟩ e hr
      unfold garble_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hP] at hr⟩
  step with this as ⟨u, g, hr⟩
  have two := recombine_spec hp l h u (z := fun e => labelHash H d e (label r e)) fun e m => by
    rw [((hr _ (index_lt s e)).2 _ (mno_lt s _ m)).1, hb, labelHash_eq]
  refine spec_bind two fun t ht => (spec_ok _).2 ⟨ht, fun e he => (hr e he).1, fun e m => ?_⟩
  rw [((hr _ (index_lt s e)).2 _ (mno_lt s _ m)).2, hb, ← labelHash_eq, ← labelHash_eq, ← hF,
    ← word_el a.val[mno (PP s) m]!, hy, ← mask_forms]
end VrfRefine.AsconVrf
