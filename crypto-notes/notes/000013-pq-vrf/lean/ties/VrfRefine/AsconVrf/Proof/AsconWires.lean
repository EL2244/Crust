import VrfRefine.AsconVrf.Proof.Params
/-! # Lanes of field elements -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open ascon.wires ascon.wires.Wires.Insts.Vrf_primitivesAsconLane

theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
theorem get_set {T : Type} [Inhabited T] {N : Usize} (x : Array T N) {i : Usize} (v : T) (h : i.val < N.val) (j : ℕ) :
    (x.set i v).val[j]! = if j = i.val then v else x.val[j]! := by
  have hl : i.val < x.val.length := by have := x.property; omega
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · next c => simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem get_repeat {T : Type} [Inhabited T] (N : Usize) (v : T) {j : ℕ} (h : j < N.val) : (Array.repeat N v).val[j]! = v := by
  simp [h]
theorem set_two {α : Type} {l a b : List α} {n : ℕ} (hn : a.length = n) (h : l.length = n + b.length) :
    (l.setSlice! 0 a).setSlice! n b = a ++ b := by
  subst hn; simp [List.setSlice!, h]
/-- A loop that writes place i of an array at turn i, where the state e x holds the array x and some constants. -/
theorem fill_via {T σ : Type} [Inhabited T] {N : Usize} (e : Array T N → σ)
    (body : Span × σ → Result (ControlFlow (Span × σ) (Array T N))) (P : ℕ → T → Prop) (b : Usize) (s : Array T N) (hb : b.val ≤ N.val)
    (hs : ∀ (i : Usize) it it' (x : Array T N), i.val < b.val → nextOf it = ok (some i, it') → x.val[i.val]! = s.val[i.val]! →
      body (it, e x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', e (x.set i v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, e x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, b⟩, e s) ⦃ r => (∀ j < b.val, P j r.val[j]!) ∧ ∀ j, b.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  refine index_loop body (fun k y => ∃ x, y = e x ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ b _ (by simp)
    ⟨s, rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' _ hi h ⟨x, rfl, h1, h2⟩
    refine spec_mono (hs i it it' x hi h (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, _, rfl, fun j hj => ?_, fun j hj => ?_⟩ <;> rw [get_set _ _ (by omega)]
    · split
      · subst j; exact hv
      · exact h1 j (by omega)
    · rw [if_neg (by omega)]; exact h2 j (by omega)
  · rintro it it' _ h ⟨x, rfl, h1⟩
    exact spec_mono (hd it it' x h) fun _ r => ⟨x, r, h1⟩

/-- The elements that wires hold. -/
def wv (w : Array U128 64#usize) : Lane (Gf 128) := fun j => el w.val[j.val]!
/-- A bit in the field. -/
abbrev emb (b : ZMod 2) : Gf 128 := algebraMap (ZMod 2) (Gf 128) b
theorem emb_bit (w j : ℕ) : emb (bit w j) = if w.testBit j then 1 else 0 := by unfold bit; split <;> simp
theorem bitsOf_apply (x : U64) (j : ZMod 64) : bitsOf x j = bit x.val j.val := rfl

@[step] theorem wires_load_spec (p : Slice U128) (a n : Usize) (h : n.val ≤ 64) (l : a.val + n.val ≤ p.val.length) :
    Wires.load p a n ⦃ w => wv w = fun j => if j.val < n.val then el p.val[a.val + j.val]! else 0 ⦄ := by
  unfold Wires.load Wires.load_loop
  step as ⟨g, hg, hg'⟩
  step with fill_via (N := 64#usize) (fun x => x) _ (fun j v => v = p.val[a.val + j]!) n _ (by exact h) as ⟨w, h1, h2⟩
  · intro i it it' x hi e _
    simp only [Wires.load_loop.body, e, bind_tc_ok]
    step*
    simp_all [bang]
  · intro it it' x e
    simp [Wires.load_loop.body, e]
  · funext j
    have := j.val_lt
    unfold wv; split
    · rw [h1 _ ‹_›]
    · rw [h2 _ (by omega), get_repeat _ _ (by simpa), hg']
theorem from_bits_run (x : U64) : from_bits x ⦃ y => wv y = fun j => if x.bv.getLsbD j.val then 1 else 0 ⦄ := by
  unfold from_bits from_bits_loop
  step as ⟨g, hg, hg'⟩
  step with fill_via (fun x => x) _ (fun j v => el v = if x.val.testBit j then 1 else 0) 64#usize _ le_rfl as ⟨w, h1, h2⟩
  · intro i it it' y hi e _
    simp only [from_bits_loop.body, e, bind_tc_ok]
    step as ⟨i0, h0, _⟩
    step*
    refine ⟨_, ?_, by rw [a_post]⟩
    have : g.val = x.val / 2 ^ i.val % 2 := by
      rw [g_post, i2_post, UScalar.cast_val_eq, i1_post, UScalar.val_and, h0, Nat.shiftRight_eq_div_pow]
      simp [Nat.and_one_is_mod]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with c | c <;> rw [c] at this ⊢
    · rw [show g = 0#u128 by scalar_tac, el_zero]; simp
    · rw [show g = 1#u128 by scalar_tac, el_one]; simp
  · intro it it' x e
    simp [from_bits_loop.body, e]
  · exact funext fun j => h1 _ j.val_lt
theorem xor_run (a b : Wires) : Wires.Insts.Vrf_primitivesAsconLane.xor a b ⦃ c => wv c = wv a + wv b ⦄ := by
  unfold Wires.Insts.Vrf_primitivesAsconLane.xor xor_loop
  step with fill_via (b, ·) _ (fun j v => el v = el a.val[j]! + el b.val[j]!) 64#usize _ le_rfl as ⟨w, h1, h2⟩
  · intro i it it' y hi e hy
    simp only [xor_loop.body, e, bind_tc_ok]
    step*
    simp_all only [bang]
    exact ⟨_, ‹_›, rfl⟩
  · intro it it' x e
    simp [xor_loop.body, e]
  · exact funext fun j => h1 _ j.val_lt
theorem and_run (a b : Wires) : Wires.Insts.Vrf_primitivesAsconLane.and a b ⦃ c => wv c = wv a * wv b ⦄ := by
  unfold Wires.Insts.Vrf_primitivesAsconLane.and and_loop
  step as ⟨g, hg, hg'⟩
  step with fill_via (a, b, ·) _ (fun j v => el v = el a.val[j]! * el b.val[j]!) 64#usize _ le_rfl as ⟨w, h1, h2⟩
  · intro i it it' y hi e hy
    simp only [and_loop.body, e, bind_tc_ok]
    step*
    simp_all only [bang]
    exact ⟨_, ‹_›, rfl⟩
  · intro it it' x e
    simp [and_loop.body, e]
  · exact funext fun j => h1 _ j.val_lt
theorem not_run (a : Wires) : Wires.Insts.Vrf_primitivesAsconLane.not a ⦃ c => wv c = wv a + 1 ⦄ := by
  unfold Wires.Insts.Vrf_primitivesAsconLane.not not_loop
  step with fill_via (fun x => x) _ (fun j v => el v = el a.val[j]! + 1) 64#usize _ le_rfl as ⟨w, h1, h2⟩
  · intro i it it' y hi e hy
    simp only [not_loop.body, e, bind_tc_ok]
    step*
    simp_all only [bang]
    exact ⟨_, ‹_›, rfl⟩
  · intro it it' x e
    simp [not_loop.body, e]
  · exact funext fun j => h1 _ j.val_lt
theorem turn_run (x : Wires) (a b : U32) :
    add_rotations x a b ⦃ y => wv y = fun j => wv x j + wv x (j + a.val) + wv x (j + b.val) ⦄ := by
  unfold add_rotations add_rotations_loop
  iterate 11 step
  have tw : (index_mut_back1 s5).val = x.val ++ x.val := by
    rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post]; refine (set_two ?_ ?_).trans ?_ <;> simp
  have tw' : ∀ (c : U32) (c1 : Usize), c1.val = (UScalar.cast .Usize c).val % 64 → ∀ j : ZMod 64,
      el (index_mut_back1 s5).val[c1.val + j.val]! = wv x (j + c.val) := fun c c1 hc j => by
    have := j.val_lt
    have l : x.val.length = 64 := by simp
    rw [show (UScalar.cast .Usize c).val = c.val by simp] at hc
    simp only [wv, tw, ZMod.val_add, ZMod.val_natCast, ← hc]
    by_cases l' : c1.val + j.val < 64
    · rw [Nat.mod_eq_of_lt (by omega), add_comm j.val, List.getElem!_append_left _ _ _ (by omega)]
    · rw [List.getElem!_append_right _ _ _ (by omega)]; congr 2; omega
  step with fill_via (fun x => x) _ (fun j v => el v = el x.val[j]! + (el (index_mut_back1 s5).val[a1.val + j]! + el (index_mut_back1 s5).val[b1.val + j]!))
    64#usize _ le_rfl as ⟨w, h1, h2⟩
  · intro i it it' y hi e hy
    simp only [add_rotations_loop.body, e, bind_tc_ok]
    step*
    simp_all only [bang]
    exact ⟨_, ‹_›, rfl⟩
  · intro it it' x e
    simp [add_rotations_loop.body, e]
  · funext j
    rw [add_assoc, ← tw' a a1 (i_post ▸ a1_post), ← tw' b b1 (i1_post ▸ b1_post)]
    exact h1 _ j.val_lt
theorem wires_lawful : Lawful Wires.Insts.Vrf_primitivesAsconLane wv :=
  ⟨from_bits_run, xor_run, and_run, not_run, fun x a b _ _ => turn_run x a b⟩
@[step] theorem from_bits_spec (x : U64) : from_bits x ⦃ y => wv y = fun j => emb (bitsOf x j) ⦄ :=
  spec_mono (from_bits_run x) fun _ h => h.trans (funext fun j => (emb_bit x.val j.val).symm)

/-- Clearing the lowest bit that is set. -/
theorem clear_low {n t : ℕ} (h : n.testBit t) (l : ∀ j < t, n.testBit j = false) (j : ℕ) :
    (n &&& (n - 1)).testBit j = (n.testBit j && decide (j ≠ t)) := by
  induction t generalizing n j with
  | zero =>
    have : n % 2 = 1 := by simpa [Nat.testBit_zero] using h
    cases j with
    | zero => simp [Nat.testBit_zero]; omega
    | succ j => simp [Nat.testBit_succ, Nat.and_div_two, show (n - 1) / 2 = n / 2 by omega]
  | succ t ih =>
    have e : n % 2 = 0 := by simpa [Nat.testBit_zero] using l 0 (by omega)
    cases j with
    | zero => simp [Nat.testBit_zero, e]
    | succ j =>
      rw [Nat.testBit_succ] at h
      have := ih h (fun j hj => by rw [← Nat.testBit_succ]; exact l _ (by omega)) j
      have p : 0 < n / 2 := Nat.pos_of_ne_zero fun z => by simp [z] at h
      rw [Nat.testBit_succ, Nat.and_div_two, show (n - 1) / 2 = n / 2 - 1 by omega, this, Nat.testBit_succ]; simp
theorem lowest {n k : ℕ} (h : n ≠ 0) (l : n < 2 ^ k) : let t := (List.range k).findIdx n.testBit
    t < k ∧ n.testBit t ∧ ∀ j < t, n.testBit j = false := by
  intro t
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  have : i < k := by by_contra c; rw [Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at hi; cases hi
  have a : t < (List.range k).length := List.findIdx_lt_length_of_exists ⟨i, by simpa, hi⟩
  exact ⟨by simpa using a, by simpa using List.findIdx_getElem (w := a), fun j hj => by simpa using List.not_of_lt_findIdx hj⟩
@[step] theorem add_selected_spec (a b : Wires) (x : U64) :
    a.add_selected b x ⦃ c => wv c = wv a + fun j => emb (bitsOf x j) * wv b j ⦄ := by
  unfold Wires.add_selected Wires.add_selected_loop
  apply loop.spec_decr_nat (fun q => q.2.2.val) fun q => q.2.1 = b ∧
    (wv q.1 + fun j => emb (bitsOf q.2.2 j) * wv b j) = wv a + fun j => emb (bitsOf x j) * wv b j
  · rintro ⟨c, _, y⟩ ⟨rfl, h⟩
    simp only [Wires.add_selected_loop.body] at h ⊢
    split
    · have y0 : y.val ≠ 0 := by scalar_tac
      obtain ⟨h1, h2, h3⟩ := lowest y0 (k := 64) y.hBounds
      step as ⟨t, ht⟩
      step as ⟨j, hj⟩
      have hj : j.val = t.val := by simp [hj]
      rw [← ht, ← hj] at h1 h2 h3
      step*
      have hb : bits1.val = y.val &&& (y.val - 1) := by rw [bits1_post, UScalar.val_and, i1_post]
      refine ⟨?_, by have := Nat.and_le_right (n := y.val) (m := y.val - 1); omega⟩
      rw [← h]; funext k
      simp only [Pi.add_apply, wv, index_mut_back_post, get_set _ _ (show j.val < (64#usize).val from h1), bitsOf_apply, emb_bit, hb, clear_low h2 h3]
      by_cases c : k.val = j.val
      · simp only [c, h2, if_true, g2_post, g_post, g1_post, bang]; simp
      · simp [c]
    · have : y.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [← h]; funext k; simp [bitsOf_apply, this]
  · exact ⟨rfl, rfl⟩
end VrfRefine.AsconVrf.Fn
