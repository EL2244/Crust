import VrfRefine.Rotatable.Proof.ProverModel
/-! # The prover's first two messages -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats)
open Common (Bytes)
open Rust Finset Vrf.Vole.Gadget Vrf.Vole.Shape Classical
variable {cap : ℕ} {g : Table cap} {T R' J W : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists K (Empty ⊕ T) R' J W z}
variable {F : Form cap L} {N : ℕ} {Q : Type}

/-- The hash of the label f of product e. -/
def hashed (g : Table cap) (F : Form cap L) (σ e : ℕ) (f : ℕ → F2) : ℕ → F2 :=
  bit (out g (.label σ e (numb F.at' fun k => f (F.at' k))) 0 (masks z))
def labelAt (row : ℕ → ℕ → F2) (e : ℕ) : ℕ → F2 := ∑ p ∈ range 121, bit (deltaForm e) p • row p
def formAt (e : ℕ) (y : K) : F2 := ∑ j ∈ range 128, bit (maskForm e) j * bit y.word j
/-- The masks, from the sums of the groups and the coins. -/
def maskAt (tot : ℕ → ℕ → F2) (co : ℕ → Word 128) (ℓ m : ℕ) : K :=
  G.free (bits (121 + ·.val) (co (2 + m)).val) + ∑ p ∈ range 121, tot (p / 11) (ℓ + 11 * m + p % 11) • liftAt p
theorem low_out (g : Table cap) (q : Pt) (a n : ℕ) : bit (out g q a n) = lowBits n (bit (out g q a n)) := by
  rw [← bit_mod', out, Nat.mod_eq_of_lt (field_lt ..)]
theorem lowBits_add (n : ℕ) (f f' : ℕ → F2) : lowBits n (f + f') = lowBits n f + lowBits n f' := funext fun i => by
  simp only [lowBits, Pi.add_apply]; split <;> simp
theorem garble_spec [X : Ext] (hX : Computes X g) (hc : 2 ^ 25 ≤ cap) (hF : Numbered g F N) {x n com tot row}
    (hx : Expanded x n com tot row) (e : x.shape.witness_bits.val = F.ℓ ∧ x.shape.pads.val = pads z) (σ : U128) (w : Slice U64)
    (hw : Sized F.ℓ w.val) (lw : bit (num w.val) = lowBits F.ℓ (bit (num w.val))) (m : Slice U128) {y}
    (hm : m.val.map fe = (List.range (masks z)).map y) :
    vole.Prover.new_loop2 ⟨0#usize, 312#usize⟩ w x.shape.witness_bits x.shape.pads σ x m (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃ a b => Strings a.val 312 ((masks z + 63) / 64) (fun e => hashed g F σ.val e (labelAt row e)) ∧
        Strings b.val 312 ((masks z + 63) / 64) fun e => hashed g F σ.val e (labelAt row e + bit (num w.val)) +
          hashed g F σ.val e (labelAt row e) + lowBits (masks z) fun i => formAt e (y i) ⦄ := by
  obtain ⟨lm, gm⟩ := map_range_get hm
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec U64) × alloc.vec.Vec (alloc.vec.Vec U64)) =>
    Strings r.1.val k ((masks z + 63) / 64) (fun e => hashed g F σ.val e (labelAt row e)) ∧
    Strings r.2.val k ((masks z + 63) / 64) fun e => hashed g F σ.val e (labelAt row e + bit (num w.val)) +
      hashed g F σ.val e (labelAt row e) + lowBits (masks z) fun i => formAt e (y i)) _ _ _ _ (by simp) (by simp [Strings]) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e' ⟨h1, h2⟩
    have hi : i.val < 312 := hi
    have := usize_big; have := hF.short; have := hF.few; have := h1.length; have := h2.length
    unfold Sized at hw
    simp only [vole.Prover.new_loop2.body, e', bind_tc_ok, alloc.vec.Vec.deref_mut, Std.lift, uncurry_apply_pair]
    step as ⟨d, hd⟩
    have hd : d.val = deltaForm i.val := by rw [hd, deltaForm, getElem!_pos]
    step with label_spec hx d as ⟨u, u1, u2⟩
    rw [e.1, hd] at u2; rw [Sized, e.1] at u1
    step with hash_label_spec hX hc ⟨x.shape.witness_bits, x.shape.pads⟩ (e.2 ▸ hF.few) σ i u.deref (by simp only [Short, deref_val, u1]; omega) as ⟨s, s1, s2⟩
    step as ⟨u', v1, v2⟩
    · simp [u1, hw]
    step with hash_label_spec hX hc ⟨x.shape.witness_bits, x.shape.pads⟩ (e.2 ▸ hF.few) σ i (alloc.vec.Vec.deref ⟨u'⟩) (by simp [Short, v1, u1]; omega) as ⟨t, t1, t2⟩
    step as ⟨t', r1, r2⟩
    · simp [s1, t1]
    step as ⟨f, hf⟩
    have hf : f.val = maskForm i.val := by rw [hf, maskForm, getElem!_pos]
    step with add_form_spec t' f m (by simp [lm, r1, t1, e.2, masks]; omega) as ⟨o, o1, o2⟩
    step as ⟨b', hb⟩; step as ⟨a', ha⟩
    simp only [e.2, deref_val, slice_val] at s1 s2 t1 t2 v2 r1 r2 o1 o2
    have n1 := (fills_at F).numb (f := labelAt row i.val) u2
    have n2 := (fills_at F).numb (f := labelAt row i.val + bit (num w.val)) (x := num u'.val) (by
      rw [v2, bit_of_xor, lowBits_add, ← lw]; exact congrArg (· + _) u2)
    have s3 : fn s = hashed g F σ.val i.val (labelAt row i.val) := by rw [fn, s2, hashed, n1]; rfl
    refine ⟨_, rfl, ha ▸ h1.push s3 s1, hb ▸ h2.push ?_ (o1.trans (r1.trans t1))⟩
    refine o2.trans ?_
    rw [r2, bit_of_xor, t2, ← s3, lm, hashed, n2]
    refine congrArg₂ (· + ·) rfl (funext fun j => ?_)
    simp only [lowBits]; split
    · rw [← gm j ‹_›, formAt, hf, word_fe]
    · rfl
  · rintro it it' ⟨a, b⟩ e h
    simp only [vole.Prover.new_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem cut_elim (v : Bits T) : (shape T z).cut (Sum.elim 0 v) = v := rfl
/-- The model's first message, slopes and intercepts. -/
theorem prove_val {co : ℕ → Word 128} {S n} (hS : Closed g (co 0) S) (h1 : S 1 = some (co 1)) (hn : F.tape ≤ 64 * n) (s v) {tot row}
    (htot : (fun i => ∑ j ∈ range 2048, bit (leafAt g (co 0) S n (22528 + 11 * (j ^^^ hid 0 i) + i)).2) = tot)
    (hrow : (fun p => ∑ j ∈ range 2048, if j.testBit (p % 11) then
      bit (leafAt g (co 0) S n (22528 + 11 * (j ^^^ hid 0 (p / 11)) + p / 11)).2 else 0) = row) :
    let w := bit (numb F.at' v)
    let u := tagsOf F (stack F.ℓ (fun i => algebraMap F2 K (w i)) (maskAt tot co F.ℓ))
    ∃ (top : Word 128 × Word 128) (f : (shape T z).First), (S 2 = some top.1 ∧ S 3 = some top.2) ∧
      (∀ (i : Fin 11) j, (f.1 i j : Word 256).val = (leafAt g (co 0) S n (22528 + 11 * index j + i)).1) ∧
      (∀ i, f.2.1.1 i = fun k => (tot i.1.val + w) (F.at' k)) ∧
      (∀ e, f.2.2 e = fun m => (hashed g F (co 0) (prodNo e) (labelAt row (prodNo e) + w) + hashed g F (co 0) (prodNo e) (labelAt row (prodNo e)) +
        fun i => formAt (prodNo e) (maskAt tot co F.ℓ i)) (maskNo m)) ∧
      ∀ tell, val g ((F.ops co).prove (s, (), tell) (Sum.elim 0 v)) = val g (after (F.ops co) s () (tell fun a => maskAt tot co F.ℓ (8 + padNo a))
        (Sum.elim 0 v ∘ .inl) (co 0) (co 0) top f u
        (tagsOf F (stack F.ℓ (witnessTag row) (maskTag row (fun e => hashed g F (co 0) e (labelAt row e)) F.ℓ)))) := by
  intro w u
  have top := hS 1 _ one_pos (by omega) h1
  obtain ⟨e1, e2⟩ := trees_grow (T := T) (z := z) hS top (Sum.elim 0 v ∘ .inl)
  generalize hs : val g _ = seeds at e1
  have e3 : ∀ i j, S (nodeAt ⟨i, j⟩) = some (seeds i j) := fun i j => by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (e2 ⟨i, j⟩)
    rw [e1, e]; rfl
  have wv : (fun k => w (F.at' k)) = v := bits_numb (fills_at F).inj v
  have ht : ∀ i, ∑ j, share seeds (fun i j => val g ((F.ops co).leaf (co 0) i j (seeds i j))) i j = cutOf F (tot i.val) := fun i =>
    (total_eq F co hn seeds i (e3 i)).trans (by simp only [← htot, hid, Nat.zero_div, Nat.zero_mod, Nat.xor_zero])
  have hr : rows seeds (fun i j => val g ((F.ops co).leaf (co 0) i j (seeds i j))) 0 = rowsOf F row :=
    (congrArg (rows seeds _) ((chal_zero 0).2 rfl).symm).trans (hrow ▸ rows_eq F co hn 0 seeds _ fun i j _ => ⟨e3 i j, rfl⟩)
  have y : ∀ m : (shape T z).Mask, mask (fun p => (cutOf F (tot p.1.1.val) : _ × (_ → Idx (G.n p.1.1))).2 m p.1.2)
      (bits (121 + ·.val) (co (2 + maskNo m)).val) = maskAt tot co F.ℓ (maskNo m) := fun m => by
    rw [mask, maskAt, add_comm, lift_eq, ← sum_spot]
    refine congrArg _ (sum_congr rfl fun p _ => ?_)
    have := pos_lt p.1
    rw [spotNo, show (11 * p.1.1.val + p.1.2.val) / 11 = p.1.1.val by omega, show (11 * p.1.1.val + p.1.2.val) % 11 = p.1.2.val by omega]
    rfl
  obtain ⟨f, f1, f2, f3, f4⟩ := prove_of (O := F.ops co) (g := g) (s := s) (m0 := ()) (w := Sum.elim 0 v) (sent := co 0) (σ := co 0)
    (top := val g (Form.children (co 0) 1 (co 1))) (spare := fun m => bits (121 + ·.val) (co (2 + maskNo m)).val)
    (t := fun i j => val g ((F.ops co).leaf (co 0) i j (seeds i j))) (total := fun i => cutOf F (tot i.val)) (r := rowsOf F row)
    (z := fun e m => hashed g F (co 0) (prodNo e) (labelAt row (prodNo e)) (maskNo m))
    (z' := fun e m => hashed g F (co 0) (prodNo e) (labelAt row (prodNo e) + w) (maskNo m)) (u := u) rfl rfl
    (by exact val_map ..) hs (fun _ _ => rfl) ht y hr
    (fun e => by simp only [val_map, val_H]; rw [label_rowsOf]; rfl)
    (fun e => by simp only [val_map, val_H]; rw [label_rowsOf, cut_elim, ← wv]; rfl)
    (by refine Prod.ext (funext ?_) (funext fun m => by simp [u, tagsOf, stack])
        rintro ((k | k) | a)
        · cases k
        · simp only [u, tagsOf, point, Sum.elim_inl, Sum.elim_inr, up, stack, if_pos ((fills_at F).lt k), congrFun wv k]
        · simp [u, tagsOf, point, stack, up, maskNo, add_assoc])
    (tags_rowsOf F row fun e => hashed g F (co 0) e (labelAt row e))
  refine ⟨_, f, top, fun i j => by rw [f1]; exact (leaf_val F co hn i j (e3 i j)).1, fun i => funext fun k => ?_,
    fun e => funext fun m => ?_, f4⟩
  · rw [f2, add_comm]; exact congrArg (_ + ·) (congrFun wv k).symm
  · rw [f3, f_eq, add_comm (hashed ..)]; rfl
end VrfRefine.Rotatable
