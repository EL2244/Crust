import VrfRefine.TableVrfHash.Statement
import VrfRefine.TableVrfHash.Proof.Sha256
import Rust.Std.Spec
/-! # The compression function on one block -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash

theorem schedule_length (b : List Sha256.W) (n : ℕ) : (Sha256.schedule b n).length = b.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Sha256.schedule, ih, Nat.add_assoc]
theorem schedule_keep (b : List Sha256.W) {n m j : ℕ} (h : n ≤ m) (hj : j < b.length + n) :
    (Sha256.schedule b m)[j]! = (Sha256.schedule b n)[j]! := by
  induction h with
  | refl => rfl
  | @step m h ih =>
    have : j < (Sha256.schedule b m).length := by rw [schedule_length]; have : n ≤ m := h; omega
    rw [← ih, Sha256.schedule]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left this]
theorem schedule_next (b : List Sha256.W) (hb : b.length = 16) {n : ℕ} (h : n < 48) : let w := Sha256.schedule b 48
    w[n + 16]! = Sha256.s1 w[n + 14]! + w[n + 9]! + Sha256.s0 w[n + 1]! + w[n]! := by
  intro w
  have k (j) (hj : j < 16 + n) : w[j]! = (Sha256.schedule b n)[j]! := schedule_keep b h.le (by omega)
  rw [k (n + 14) (by omega), k (n + 9) (by omega), k (n + 1) (by omega), k n (by omega),
    show w[n + 16]! = _ from schedule_keep b (n := n + 1) h (by omega), Sha256.schedule]
  have : (Sha256.schedule b n).length = n + 16 := by rw [schedule_length]; omega
  simp [this]
theorem ch_eq (e f g : BitVec 32) : g ^^^ (e &&& (f ^^^ g)) = Sha256.ch e f g := by
  ext i hi; simp only [Sha256.ch, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases e[i] <;> cases f[i] <;> cases g[i] <;> rfl
theorem maj_eq (a b d : BitVec 32) : b ^^^ ((a ^^^ b) &&& (b ^^^ d)) = Sha256.maj a b d := by
  ext i hi; simp only [Sha256.maj, BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases d[i] <;> rfl
theorem rot (x k : U32) : (core.num.U32.rotate_right x k).bv = x.bv.rotateRight k.val := rfl
theorem constants : bits sha256.compress.ROUND_CONSTANTS.val = Sha256.K := by
  unfold sha256.compress.ROUND_CONSTANTS; rw [Array.make_val]; rfl
theorem bits_get (l : List U32) {i : ℕ} (h : i < l.length) : (bits l)[i]! = l[i].bv := by
  simp [bits, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
@[simp] theorem bits_length (l : List U32) : (bits l).length = l.length := by simp [bits]

/-- Before round t, the sixteen words w hold the last sixteen words of the schedule S. -/
def Window (S : List Sha256.W) (t : ℕ) (w : Array U32 16#usize) : Prop :=
  ∀ j, j < max t 16 → t ≤ j + 16 → (bits w.val)[j % 16]! = S[j]!
theorem round_spec (q : List Sha256.W) (hb : q.length = 16) (v : Array U32 8#usize) (w : Array U32 16#usize) (t : Usize)
    (ht : t.val < 64) (hw : Window (Sha256.schedule q 48) t.val w) : sha256.compress.round v w t ⦃ v' w' =>
      bits v'.val = Sha256.round (bits v.val) Sha256.K[t.val]! (Sha256.schedule q 48)[t.val]! ∧
      Window (Sha256.schedule q 48) (t.val + 1) w' ⦄ := by
  unfold sha256.compress.round
  refine spec_bind (Pₘ := Window (Sha256.schedule q 48) (t.val + 1)) ?_ fun w1 h1 => ?_
  · have lw : w.val.length = 16 := w.property
    split
    · rename_i c
      obtain ⟨n, hn⟩ : ∃ n, t.val = n + 16 := ⟨t.val - 16, by scalar_tac⟩
      step*
      rename_i e
      have e := ‹e = w.set i20 i19›
      have rd {x : U32} {k : Usize} {h} (e : x = w.val[k.val]'h) (j : ℕ) (hk : k.val = j % 16) (h1 : j < n + 16) (h2 : n ≤ j) :
          x.bv = (Sha256.schedule q 48)[j]! := by rw [← hw j (by omega) (by omega), ← hk, bits_get _ h, e]
      have nw : i19.bv = (Sha256.schedule q 48)[n + 16]! := by
        rw [schedule_next q hb (by omega), ← rd x_post (n + 1) (by omega) (by omega) (by omega),
          ← rd y_post (n + 14) (by omega) (by omega) (by omega), ← rd i13_post n (by omega) (by omega) (by omega),
          ← rd i17_post (n + 9) (by omega) (by omega) (by omega)]
        simp only [i19_post, i18_post, i14_post, core.num.U32.wrapping_add_bv_eq, sigma1_post1, sigma0_post1, i10_post1, i11_post1,
          i6_post1, i7_post1, i4_post, i5_post, i8_post, i9_post, rot, Sha256.s0, Sha256.s1]
        ac_rfl
      intro j h h'
      rw [e, Array.set_val_eq, bits, List.map_set, i20_post]
      by_cases c : j = n + 16
      · rw [c, ← nw, hn]; simp [show n % 16 < 16 by omega]
      · rw [← hw j (by omega) (by omega), bits]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show t.val % 16 ≠ j % 16 by omega)]
    · rename_i c
      have : t.val < 16 := by scalar_tac
      exact (spec_ok _).2 fun j h h' => hw j (by omega) (by omega)
  · have lv : v.val.length = 8 := v.property
    step*
    refine ⟨?_, h1⟩
    have k : i13.bv = Sha256.K[t.val]! := by rw [← constants, bits_get _ (by simpa), i13_post]
    have m : i16.bv = (Sha256.schedule q 48)[t.val]! := by
      rw [← h1 t.val (by omega) (by omega), ← i15_post, bits_get _ (by simp; omega), i16_post]
    simp only [Sha256.round, bits_get v.val (i := 0) (by omega), bits_get v.val (i := 1) (by omega), bits_get v.val (i := 2) (by omega),
      bits_get v.val (i := 3) (by omega), bits_get v.val (i := 4) (by omega), bits_get v.val (i := 5) (by omega),
      bits_get v.val (i := 6) (by omega), bits_get v.val (i := 7) (by omega), ← k, ← m, ← a_post, ← b_post, ← c_post, ← d_post,
      ← e_post, ← f_post, ← g_post, ← h_post]
    have u : t1.bv = h.bv + Sha256.bigS1 e.bv + Sha256.ch e.bv f.bv g.bv + i13.bv + i16.bv := by
      simp only [t1_post, i18_post, i17_post, i14_post, core.num.U32.wrapping_add_bv_eq, sum1_post1, i11_post1, i9_post, i10_post,
        i12_post, choice_post1, i1_post1, i_post1, rot, ← ch_eq, Sha256.bigS1]
      ac_rfl
    have u' : t2.bv = Sha256.bigS0 a.bv + Sha256.maj a.bv b.bv c.bv := by
      simp only [t2_post, core.num.U32.wrapping_add_bv_eq, sum0_post1, i7_post1, i5_post, i6_post, i8_post, majority_post1, i4_post1,
        i2_post1, i3_post1, rot, ← maj_eq, Sha256.bigS0]
      rfl
    simp only [bits, Array.make_val, List.map, i19_post, i20_post, core.num.U32.wrapping_add_bv_eq, u, u']

/-- The state after t rounds. -/
def After (h q : List Sha256.W) (t : ℕ) (x : Array U32 8#usize × Array U32 16#usize) : Prop :=
  bits x.1.val = (List.range t).foldl (fun s t => Sha256.round s Sha256.K[t]! (Sha256.schedule q 48)[t]!) h ∧
    Window (Sha256.schedule q 48) t x.2
theorem round_after {h q : List Sha256.W} (hb : q.length = 16) {v w} (t : Usize) {n : ℕ} (hx : After h q n (v, w)) (e : t.val = n)
    (ht : n < 64) : sha256.compress.round v w t ⦃ After h q (n + 1) ⦄ := by
  subst e
  refine spec_mono (round_spec q hb v w t ht hx.2) ?_
  rintro ⟨v', w'⟩ ⟨h1, h2⟩
  exact ⟨by rw [List.range_succ, List.foldl_concat, ← hx.1]; exact h1, h2⟩
theorem single_spec (h : Array U32 8#usize) (b : Array U32 16#usize) :
    sha256.compress.single h b ⦃ y => bits y.val = Sha256.compress (bits h.val) (bits b.val) ⦄ := by
  have hb : (bits b.val).length = 16 := by simp
  have hx : After (bits h.val) (bits b.val) 0 (h, b) :=
    ⟨rfl, fun j h1 _ => by rw [Nat.mod_eq_of_lt (by omega), schedule_keep _ (Nat.zero_le 48) (by omega)]; rfl⟩
  unfold sha256.compress.single
  iterate 64 (refine spec_bind (round_after hb _ hx rfl (by decide)) ?_; clear hx; rintro ⟨_, _⟩ hx)
  rename_i v w
  have hv : bits v.val = (List.range 64).foldl _ _ := hx.1
  rw [Sha256.compress, ← hv]
  clear hv hx
  show loop _ _ ⦃ _ ⦄
  refine spec_mono (fill_loop _ (fun j x => x.bv = h.val[j]!.bv + v.val[j]!.bv) _ _ h (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ h2
    have : i.val < 8 := by simpa using hi
    simp only [sha256.compress.single_loop.body, e, bind_tc_ok]
    step*
    refine ⟨i3, ?_, by rw [a_post]⟩
    rw [← h2 _ (.inr le_rfl), i3_post, i1_post, i2_post, getElem!_pos x.val i.val (by simpa), getElem!_pos v.val i.val (by simpa)]; rfl
  · intro it it' x e; simp [sha256.compress.single_loop.body, e]
  · rintro r ⟨h1, -⟩
    refine List.ext_getElem (by simp) fun j l1 l2 => ?_
    have : j < 8 := by simpa using l1
    have := h1 j (by simp) (by simpa)
    simp_all [bits]
theorem single_standard (h : Array U32 8#usize) (b : Array U32 16#usize) : sha256.compress.single h b ⦃ y => bits y.val =
    (Standards.Fips180.SHA256.processBlock (Standards.first 8 (bits h.val) (by simp [bits]))
      (Standards.first 16 (bits b.val) (by simp [bits]))).toList ⦄ := spec_mono (single_spec h b) fun _ e => by
  rw [e, ← Sha256.compress_eq, Standards.toList_first, Standards.toList_first, List.take_of_length_le (by simp [bits]),
    List.take_of_length_le (by simp [bits])]
end VrfRefine.TableVrfHash
