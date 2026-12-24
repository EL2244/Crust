import VrfRefine.Rotatable.Proof.Replay
/-! # The verifier -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable [X : Ext] {F : Form cap L} {N : ℕ} {Q : Type}

omit X in
theorem Numbered.small (hF : Numbered g F N) {h : vole.proof.Shape} (e : h.witness_bits.val = F.ℓ ∧ h.pads.val = pads z) :
    Small h ((F.tape + 63) / 64) := ⟨e.1 ▸ hF.short, e.2 ▸ hF.few, by rw [e.1, e.2]; rfl⟩
omit X in
theorem num_label {x n com tot row} (hx : Expanded x n com tot row) (e : x.shape.witness_bits.val = F.ℓ) (k : G.E) {v : alloc.vec.Vec U64}
    (hv : fn v = lowBits x.shape.witness_bits.val (∑ p ∈ range 121, bit (deltaForm (prodNo k)) p • row p)) :
    num v.val = numb F.at' (label (rowsOf F row) k) := by
  rw [label_rowsOf, (fills_at F).numb (e ▸ hv)]
/-- The verifier's shares of the products. -/
def sharesOf (g : Table cap) (F : Form cap L) (σ : ℕ) (row : ℕ → ℕ → F2) (c : ℕ) (garbled : ℕ → ℕ) (e : ℕ) : ℕ → F2 :=
  bit (out g (.label σ e (numb F.at' fun k => (∑ p ∈ range 121, bit (deltaForm e) p • row p) (F.at' k))) 0 (masks z)) +
    (∑ i ∈ range 128, bit (deltaForm e) i * bit c i) • bit (garbled e)
theorem shares_spec (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {x n com tot row} (hx : Expanded x n com tot row)
    (p : vole.proof.Proof) (e : p.shape.witness_bits.val = F.ℓ ∧ p.shape.pads.val = pads z) (hs : x.shape = p.shape) (v) (f : ℕ → ℕ)
    (hv : Strings v.val 312 ((masks z + 63) / 64) fun e => bit (f e)) :
    vole.verify_loop0 p ⟨0#usize, 312#usize⟩ v x (alloc.vec.Vec.new _)
      ⦃ r => Strings r.val 312 ((masks z + 63) / 64) (sharesOf g F p.salt.val row p.challenge.val f) ⦄ := by
  refine WP.spec_mono (append_loop _ fn (sharesOf g F p.salt.val row p.challenge.val f) (·.val.length = (masks z + 63) / 64) _ _ ?_ ?_)
    fun r ⟨l, e, h⟩ => by rw [e]; exact h
  · intro i it it' w hi e' hl
    have hi : i.val < 312 := hi
    have := usize_big; have := hF.short; have := hF.few
    obtain ⟨l0, a0, b0⟩ := hv.get hi
    simp only [vole.verify_loop0.body, e', bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift]
    step as ⟨d, hd⟩
    have hd : d.val = deltaForm i.val := by rw [hd, deltaForm, getElem!_pos]
    step with label_spec hx d as ⟨u, u1, u2⟩
    have un := (fills_at F).numb (show bit (num u.val) = lowBits F.ℓ (∑ p ∈ range 121, bit (deltaForm i.val) p • row p) by
      rw [← e.1, ← hs]; exact hd ▸ u2)
    step with hash_label_spec hX hc p.shape (by omega) p.salt i u.deref (by
      simp only [Short, deref_val, show u.val.length = _ from u1, hs]; omega) as ⟨s, s1, s2⟩
    rw [e.2, deref_val, ← un] at s2; rw [e.2] at s1
    step as ⟨b, hb⟩; step as ⟨c, hc⟩
    split
    · have o : ∑ j ∈ range 128, bit (deltaForm i.val) j * bit p.challenge.val j = 1 := by simpa [hc, hd] using ‹c = true›
      step as ⟨y, hy⟩
      have : y.deref.val.length ≤ s.slice.val.length := by simp [hy, b0, s1, masks]
      step as ⟨t, t1, t2⟩; step as ⟨w', hw⟩
      refine ⟨_, _, rfl, hw, ?_, by simp [t1, s1, masks]⟩
      rw [sharesOf, o, one_smul, ← a0, masks, ← s2]; simp [fn, t2, hy, bit_of_xor]
    · have o : ∑ j ∈ range 128, bit (deltaForm i.val) j * bit p.challenge.val j = 0 :=
        ((by decide : ∀ v : F2, v = 0 ∨ v = 1) _).resolve_right (by simpa [hc, hd] using ‹¬ c = true›)
      step as ⟨w', hw⟩
      exact ⟨_, _, rfl, hw, by rw [sharesOf, o, zero_smul, add_zero, masks, ← s2, fn], s1⟩
  · intro it it' v e; simp [vole.verify_loop0.body, e]
omit X
theorem intercepts_spec (a : alloc.vec.Vec U128) (Δ : U128) (v : alloc.vec.Vec U128) {α β} (ha : a.val.map fe = (List.range 4).map α)
    (hv : v.val.map fe = (List.range 4).map β) : vole.verify_loop1 ⟨0#usize, 4#usize⟩ a Δ v
      ⦃ r => r.val.map fe = (List.range 4).map fun i => β i + α i * fe Δ ⦄ := by
  obtain ⟨la, ga⟩ := map_range_get ha
  refine index_loop _ (fun k (r : alloc.vec.Vec U128) => r.val.length = 4 ∧ ∀ i < 4, fe r.val[i]! = if i < k then β i + α i * fe Δ else β i)
    _ _ _ _ (by simp) (by simpa using map_range_get hv) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < 4 := hi
    simp only [vole.verify_loop1.body, e, bind_tc_ok]
    step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨u, hu⟩; step as ⟨w, hw⟩; step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], fun j hj => ?_⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    by_cases d : j = i.val
    · rw [List.set_getElem!_eq _ _ _ _ (by omega), if_pos (by omega), hw, hu, d, ← ga _ hi, (if_neg (lt_irrefl _)).symm.trans (h2 _ hi).symm,
        hx, hy, getElem!_pos r.val i.val (by omega), getElem!_pos a.val i.val (by omega)]
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), h2 j hj]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [vole.verify_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, map_range_of_get h1 fun i hi => (h2 i hi).trans (if_pos hi)⟩
theorem scaled_spec (t : alloc.vec.Vec U128) (y : U128) : vole.verify_loop2 ⟨0#usize, t.len⟩ t y (alloc.vec.Vec.new _)
    ⦃ r => r.val.length = t.val.length ∧ ∀ i, nth fe r.val i = fe y * nth fe t.val i ⦄ := by
  have := t.property
  refine WP.spec_mono (append_loop _ fe (fun i => fe y * nth fe t.val i) (fun _ => True) _ _ ?_ ?_) fun r ⟨l, e, h, _⟩ => ?_
  · intro i it it' w hi e hl
    have hi : i.val < t.val.length := hi
    simp only [vole.verify_loop2.body, e, bind_tc_ok]
    step as ⟨x, hx⟩; step as ⟨u, hu⟩; step as ⟨w', hw⟩
    exact ⟨_, _, rfl, hw, by simp [hu, hx, nth, hi, mul_comm]⟩
  · intro it it' v e; simp [vole.verify_loop2.body, e]
  · have e : r.val = l := by simpa using e
    refine ⟨by simpa [e] using congrArg List.length h, fun i => ?_⟩
    by_cases hi : i < t.val.length <;> simp [nth, e, h, List.getD_eq_getElem?_getD, hi]
theorem horner_spec (p : vole.proof.Proof) (v t : alloc.vec.Vec U128) (Δ b : U128) (hv : v.val.length = 8)
    (ht : p.shape.witness_bits.val + 8 ≤ t.val.length) : vole.verify_loop3 p ⟨0#usize, 8#usize⟩ v Δ t b ⦃ r => fe r = fe Δ ^ 8 * fe b +
      ∑ k : Fin 8, (fe Δ ^ k.val * nth fe t.val (p.shape.witness_bits.val + k) + nth fe v.val k * fe Δ ^ (k.val + 1)) ⦄ := by
  have := t.property
  refine WP.spec_mono (fold_loop _ fe (fun c i => (c + nth fe v.val (7 - i)) * fe Δ + nth fe t.val (p.shape.witness_bits.val + (7 - i)))
    (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) fun r h => ?_
  · intro i it it' c _ hi e _
    have hi : i.val < 8 := hi
    simp only [vole.verify_loop3.body, e, bind_tc_ok, global_simps]
    step as ⟨j, hj⟩; step as ⟨k, hk⟩
    have hk : k.val = 7 - i.val := by scalar_tac
    step as ⟨x, hx⟩; step as ⟨u, hu⟩; step as ⟨w, hw⟩; step as ⟨m, hm⟩; step as ⟨y, hy⟩; step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, hw, hu, hx, hy, ← hk, ← hm]; simp [nth, show k.val < v.val.length by omega, show m.val < t.val.length by omega]
  · intro it it' v e; simp [vole.verify_loop3.body, e]
  · rw [h.1, show List.range' (0#usize).val ((8#usize).val - (0#usize).val) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, Fin.sum_univ_eight]
    simp only [List.foldl]; simp; ring
theorem Spells.strings {p x} (h : Spells F p x) : Strings p.corrections.val 11 ((F.ℓ + 63) / 64) (fun i => bit (F.item x 0 i)) ∧
    Strings p.garbled.val 312 ((masks z + 63) / 64) fun i => bit (F.item x 1 i) :=
  ⟨⟨by have := congrArg (List.map bit) h.fix.1; rwa [List.map_map, List.map_map] at this, h.fix.2⟩,
    by have := congrArg (List.map bit) h.garbled.1; rwa [List.map_map, List.map_map] at this, h.garbled.2⟩
theorem map_fe {l : List U128} {n f} (h : nats l = (List.range n).map f) : l.map fe = (List.range n).map fun i => Gf.ofWord (f i) := by
  simpa [nats, List.map_map, Function.comp_def, ← fe_eq] using congrArg (List.map (Gf.ofWord (n := 128))) h
theorem nth_range {R : Type} {v : R → K} {l : List R} {n f} (h : l.map v = (List.range n).map f) {i : ℕ} (hi : i < n) : nth v l i = f i := by
  simp [nth, h, List.getD_eq_getElem?_getD, hi]
theorem clone_strings (v : alloc.vec.Vec (alloc.vec.Vec U64)) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64) v = ok v := by
  obtain ⟨s, e, rfl⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneallocvecVec core.clone.CloneU64).clone)
    (s := v.slice) fun x _ => clone_words x)
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]
theorem point_congr {w w' u u' : ℕ → K} (h : ∀ i < F.ℓ, w i = w' i) (h' : ∀ i < pads z, u i = u' i) : point F w u = point F w' u' := by
  funext k
  rcases k with (k | k) | k
  exacts [k.elim, h _ ((fills_at F).lt k), h' _ ((fills_pad z).lt k)]
end VrfRefine.Rotatable
