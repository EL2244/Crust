import VrfRefine.Rotatable.Proof.Places
/-! # The small routines of the wrapper -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset
variable {cap : ℕ} {g : Table cap} [X : Ext]

omit X in
@[step] theorem numbers_words_spec (s : Slice U128) : vole.numbers s ⦃ r => r.val = s.val ⦄ := by
  unfold vole.numbers
  have := s.property
  refine WP.spec_mono (append_loop _ id (fun i => s.val[i]!) (fun _ => True) _ _ ?_ ?_) fun r ⟨l, e, h, _⟩ => by
    rw [e]; simpa using h.trans (map_range_of_get (abs := id) (by simp) fun _ _ => rfl).symm
  · intro i it it' v hi e hl
    simp only [vole.numbers_loop.body, e, bind_tc_ok]
    simp only [with_capacity_val, List.length_nil] at hl
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, by simp [hb, ha, getElem!_pos s.val i.val (by scalar_tac)]⟩
  · intro it it' v e; simp [vole.numbers_loop.body, e]
omit X in
theorem nats_eq (l : List U128) : nats l = (l.map fe).map Gf.word := by simp [nats, word_fe]
theorem second_hash_spec (hX : Computes X g) (h) (a b : Slice U128) : vole.second_hash h a b
    ⦃ d => dig d = out g (.second (dig h) ((a.val.map fe).map Gf.word) ((b.val.map fe).map Gf.word)) 0 256 ⦄ := by
  unfold vole.second_hash
  step as ⟨u, hu⟩; step as ⟨v, hv⟩
  exact WP.spec_mono (hX.second h _ _) fun d e => by simpa [hu, hv, nats_eq] using e
theorem hash_label_spec (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (h : vole.proof.Shape) (hp : h.pads.val ≤ 2 ^ 11) (σ e)
    (l : Slice U64) (hl : Short l.val) : vole.hash_label h σ e l ⦃ v => v.val.length = (8 + h.pads.val + 4 + 63) / 64 ∧
      num v.val = out g (.label σ.val e.val (num l.val)) 0 (8 + h.pads.val + 4) ⦄ := by
  unfold vole.hash_label
  step as ⟨m, hm⟩; step as ⟨w, hw⟩
  dsimp only [hash.label]
  step with hX.label σ e l w hl (by omega) as ⟨u, u1, u2⟩
  step as ⟨m', hm'⟩; step as ⟨r, r1, r2⟩
  · simp [*]
  refine ⟨hm' ▸ r1, ?_⟩
  rw [r2, deref_val, u2, hm', ← field_out g _ (64 * w.val) 0 (8 + h.pads.val + 4) (by omega)]; simp [Bytes.field]
omit X in
theorem add_form_spec (s : Slice U64) (f : U128) (m : Slice U128) (h : m.val.length ≤ 64 * s.val.length) :
    vole.add_form s f m ⦃ r => r.val.length = s.val.length ∧ bit (num r.val) = bit (num s.val) +
      lowBits m.val.length fun i => ∑ j ∈ range 128, bit f.val j * bit m.val[i]!.val j ⦄ := by
  unfold vole.add_form
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = s.val.length ∧ bit (num r.val) = bit (num s.val) +
    lowBits k fun i => ∑ j ∈ range 128, bit f.val j * bit m.val[i]!.val j) _ _ _ _ (by simp) ⟨rfl, by funext i; simp [lowBits]⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < m.val.length := hi
    simp only [vole.add_form_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨w, w1, w2⟩
    refine ⟨_, rfl, w1.trans h1, funext fun j => ?_⟩
    have two : ∀ (v : F2) (j : ℕ), bit (v.val * 2 ^ i.val) j = if j = i.val then v else 0 := fun v j => by
      rcases (by decide : ∀ v : F2, v = 0 ∨ v = 1) v with rfl | rfl <;> simp [bit, Nat.testBit_two_pow, ZMod.val_one, eq_comm]
    rw [w2, bit_xor, h2, two, hb, ha, ← getElem!_pos m.val i.val hi]
    simp only [Pi.add_apply, lowBits]
    split_ifs <;> first | omega | simp [*]
  · rintro it it' r e h
    simp only [vole.add_form_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
/-- Line r of the check on a column c with n checked entries. -/
def lineOf (g : Table cap) (h n : ℕ) (c : ℕ → K) (r : ℕ) : K :=
  c (n + r) + ∑ i ∈ range n, Gf.ofWord (out g (.line h r i) 0 128) * c i
theorem line_check_spec (hX : Computes X g) (h) (s : Slice U128) {n c} (hs : s.val.map fe = (List.range (n + 4)).map c) :
    vole.line_check h s ⦃ r => r.val.map fe = (List.range 4).map (lineOf g (dig h) n c) ⦄ := by
  unfold vole.line_check
  simp only [global_simps]
  obtain ⟨len, get⟩ := map_range_get hs
  have := s.property; have := usize_big
  step as ⟨m, hm⟩
  have hm : m.val = n := by scalar_tac
  refine WP.spec_mono (append_loop _ fe (lineOf g (dig h) n c) (fun _ => True) _ _ ?_ ?_) fun r ⟨l, e, h, _⟩ => by rw [e]; exact h
  · intro r it it' v hr e hl
    have hr : r.val < 4 := hr
    simp only [vole.line_check_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩; step as ⟨a, ha⟩
    refine WP.spec_bind (sum_loop _ fe (fun i => Gf.ofWord (out g (.line (dig h) r.val i) 0 128) * c i) (fun _ => True) m a trivial
      ?_ ?_) fun u ⟨hu, _⟩ => ?_
    · intro j it it' v hj e _
      simp only [vole.line_check_loop0_loop0.body, e, bind_tc_ok, hash.line]
      step with hX.line h r j as ⟨y, hy⟩
      step*
      exact ⟨_, rfl, by simp only [*, ← get j.val (by omega), getElem!_pos s.val j.val (by omega), fe_eq y]⟩
    · intro it it' v e; simp [vole.line_check_loop0_loop0.body, e]
    step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, by rw [hu, lineOf, ← get (n + r.val) (by omega), ha, hm, getElem!_pos s.val (n + r.val) (by omega)]; simp [hi, hm]⟩
  · intro it it' v e; simp [vole.line_check_loop0.body, e]
omit X
@[step] theorem all_zero_spec (s : Slice U128) : vole.all_zero s ⦃ b => b = true ↔ ∀ x ∈ s.val, x.val = 0 ⦄ := by
  unfold vole.all_zero
  refine WP.spec_bind (index_loop _ (fun k (u : U128) => u.val = 0 ↔ ∀ x ∈ s.val.take k, x.val = 0)
    (fun u => u.val = 0 ↔ ∀ x ∈ s.val, x.val = 0) _ _ _ (by simp) (by simp) ?_ ?_) fun u h => by simp [← h, UScalar.eq_equiv]
  · intro i it it' u hi e h
    have hi : i.val < s.val.length := hi
    simp only [vole.all_zero_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.forall_mem_append, ← h]; simp [hb, ha]
  · intro it it' u e h
    simp only [vole.all_zero_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h⟩
@[step] theorem has_work_spec (w : U128) : vole.has_work w ⦃ b => b = true ↔ w.val % 512 = 0 ⦄ := by
  unfold vole.has_work
  simp only [global_simps]
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  simp [UScalar.eq_equiv, hj, hi, U128.size, U128.numBits]
@[step] theorem is_usable_spec (c : U128) : vole.is_usable c
    ⦃ b => b = true ↔ c.val % 2 ^ 121 ≠ 0 ∧ (copath (bits spotNo c.val)).length ≤ 106 ⦄ := by
  unfold vole.is_usable
  simp only [global_simps]
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 121 := by simp [hi, U128.size, U128.numBits]
  step as ⟨j, hj⟩
  split
  · step as ⟨v, hv⟩
    have : j.val ≠ 0 := by scalar_tac
    simp [← hv, nats, ← hi, ← hj, this]
  · have : j.val = 0 := by scalar_tac
    simp [← hi, ← hj, this]

variable [X : Ext] {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z} {F : Form cap L} {N : ℕ}
theorem batch_spec (hX : Computes X g) (hF : Numbered g F N) {Q R : Type} {I : vole.ring.Ring R} {v deg} (hI : Graded I v deg)
    {Rl : vole.Relation Q R} {x : Q} {s} (hR : Implements g Rl v deg x F N s) (h) (m : Slice U128) (hm : m.val.length = pads z)
    (c : Slice R) (hc : c.val.length = F.ℓ + masks z) (hd : ∀ a ∈ c.val, deg a ≤ 1) : vole.batch I Rl x h m c ⦃ d r =>
      let t := talk g z (dig h) (msgAt z (m.val.map fe)) z.steps.length
      dig d = t.1.1 ∧ deg r ≤ 9 ∧ v r = Rel.batch (S := shape T z) L.rel s () t.2
        (fun k => Gf.ofWord (out g (.weight t.1.1 (F.con k)) 0 128)) (point F (nth v c.val) fun i => nth v c.val (F.ℓ + 8 + i)) ⦄ := by
  unfold vole.batch
  have := hF.short; have := hF.few; have := hF.count; have := usize_big
  unfold masks at hc
  have sp := hR.shape
  step with sp as ⟨sh, s1, s2⟩
  step as ⟨w, w1, w2⟩; step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨p, p1, p2⟩
  step with alloc.slice.Slice.to_vec_spec _ p (fun x _ => hI.copy x) as ⟨p', hp'⟩
  step with alloc.slice.Slice.to_vec_spec arch.poly.Gf128.Insts.CoreCloneClone m (fun x _ => rfl) as ⟨m', hm'⟩
  simp only [vole.channel.Receiver.new, bind_tc_ok]
  have wv : w.val = c.val.take F.ℓ := by simp [w1, s1, List.slice]
  have pv : p'.val = (c.val.drop (F.ℓ + 8)).take (pads z) := by
    rw [← slice_val, ← hp', p1, List.slice, hb, ha, s1, s2]; simp
  have mv : m'.val = m.val := by rw [hm']; rfl
  step with hR.constraints w ⟨h, m', p', 0#usize⟩ (by simp [wv]; omega) (fun a k => hd a (List.mem_of_mem_take (wv ▸ k))) rfl
    (mv ▸ hm) (by simp [pv]; omega) (fun a k => hd a (List.mem_of_mem_drop (List.mem_of_mem_take (pv ▸ k)))) as ⟨u, rc, u1, u2, u3, u4⟩
  simp only [mv] at u1 u4
  have pt : point F (nth v w.val) (nth v p'.val) = point F (nth v c.val) fun i => nth v c.val (F.ℓ + 8 + i) := by
    funext k
    rcases k with (k | k) | k
    · cases k
    · simp [point, nth, wv, List.getD_eq_getElem?_getD, ← List.map_take, List.getElem?_take_of_lt ((fills_at F).lt k)]
    · simp [point, nth, pv, List.getD_eq_getElem?_getD, ← List.map_take, List.getElem?_take_of_lt ((fills_pad z).lt k)]
  have lw : w.val.length = F.ℓ := by simp [wv]; omega
  refine WP.spec_bind (append_loop _ v (fun i => nth v w.val i * nth v w.val i + nth v w.val i) (deg · ≤ 9) w.len u ?_ ?_)
    fun y ⟨l, y1, y2, y3⟩ => ?_
  · intro i it it' o hi e hl
    have hi : i.val < w.val.length := hi
    simp only [vole.batch_loop0.body, e, bind_tc_ok]
    step as ⟨t, ht⟩; step as ⟨t1, ht1⟩
    have d : deg t ≤ 1 := hd _ (List.mem_of_mem_take (wv ▸ show t ∈ w.val from ht ▸ List.getElem_mem hi))
    obtain rfl : t1 = t := ht1.trans ht.symm
    step with hI.times t1 t1 (by omega) as ⟨t2, a2, b2⟩
    step as ⟨t3, ht3⟩
    obtain rfl : t3 = t1 := ht3.trans ht.symm
    step with hI.plus t2 t3 (by omega) (by omega) as ⟨t4, a4, b4⟩
    step as ⟨o', ho⟩
    exact ⟨_, _, rfl, ho, by simp [a4, a2, nth, hi, ht], by omega⟩
  · intro it it' v e; simp [vole.batch_loop0.body, e]
  step as ⟨o, ho⟩
  step with hI.constant o as ⟨s0, a0, b0⟩
  have ll : l.length = F.ℓ := by simpa [lw] using congrArg List.length y2
  refine WP.spec_bind (sum_loop _ v (fun i => Gf.ofWord (out g (.weight (dig rc.transcript) i) 0 128) * nth v y.val i) (deg · ≤ 9)
    y.len s0 (by omega) ?_ ?_) fun r ⟨r1, r2⟩ => ?_
  · intro i it it' o hi e hd'
    have hi : i.val < y.val.length := hi
    simp only [vole.batch_loop1.body, e, bind_tc_ok, hash.weight]
    step with hX.weight rc.transcript i as ⟨k, hk⟩
    step as ⟨k', hk'⟩; step as ⟨t, ht⟩
    have d : deg t ≤ 9 := (List.mem_append.1 (y1 ▸ show t ∈ y.val from ht ▸ List.getElem_mem hi)).elim (u3 _) (y3 _)
    step with hI.scale t k' d as ⟨t1, a1, b1⟩
    step with hI.plus o t1 hd' (by omega) as ⟨t2, a2, b2⟩
    exact ⟨_, rfl, by rw [a2, a1, hk', fe_eq, hk, mul_comm]; simp [nth, hi, ht], by omega⟩
  · intro it it' v e; simp [vole.batch_loop1.body, e]
  refine (WP.spec_ok _).2 ⟨u1, r2, ?_⟩
  rw [← pt]
  refine Eq.trans ?_ (hF.sum s _ _ _ (fun i => Gf.ofWord (out g (.weight _ i) 0 128)) (nth v u.val) u4).symm
  rw [r1, a0, ho, zero_add, u1,
    show y.len.val = N + F.ℓ by simp [y1, u2, ll], sum_range_add,
    ← (fills_at F).sum fun i => _ * nth v y.val (N + i)]
  congr 1 <;> refine sum_congr rfl fun i m => congrArg _ ?_
  · simp [nth, y1, List.getD_eq_getElem?_getD, List.getElem?_append_left, u2, mem_range.1 m]
  · simp [nth, y1, List.getD_eq_getElem?_getD, List.getElem?_append_right, u2, y2, lw, (fills_at F).lt i, point]
end VrfRefine.Rotatable
